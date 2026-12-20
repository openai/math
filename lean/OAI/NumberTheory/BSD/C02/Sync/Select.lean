module
public import OAI.NumberTheory.BSD.C02.Sync.Scalar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync
open Filter RankCircuits Finset HeckeWeil.G
open scoped Topology BigOperators

namespace Sampling

section
variable {I Q : Type*} [Fintype Q] (E : Mean I)

lemma some_lt {f : I → ℝ} (hf : Mean.Bounded f) {c : ℝ} (h : E.avg f < c) :
    ∃ i, f i < c := by
  by_contra! h'
  exact h.not_ge (E.ge_const hf h')

/-- Elementary finite sampling. Greedy choice keeping the centered sum
of observations at Euclidean norm O(√n). -/
lemma finite_sample (f : Q → I → ℝ) (hf : ∀ q, Mean.Bounded (f q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Slots) (s : J → I), ∀ q, |(𝔼 j, f q (s j)) - E.avg (f q)| < ε := by
  let g q i := f q i - E.avg (f q)
  have bg q : Mean.Bounded (g q) := (hf q).sub (.const _)
  have z q : E.avg (g q) = 0 := by simp [g]
  obtain ⟨C,hC⟩ : Mean.Bounded (fun i => ∑ q, (g q i)^2) := by
    simp only [sq]
    exact Mean.Bounded.sum fun q _ => (bg q).mul (bg q)
  have step (x : Q → ℝ) : ∃ i, ∑ q, (g q i + x q)^2 ≤ C + 1 + ∑ q, x q ^ 2 := by
    obtain ⟨i,hi⟩ : ∃ i, ∑ q, 2 * g q i * x q < 1 :=
      some_lt E (Mean.Bounded.sum fun q _ => ((bg q).const_mul _).mul (.const _)) (by simp [z])
    use i
    simp only [add_sq, sum_add_distrib]
    exact add_le_add_left (add_le_add ((le_abs_self _).trans (hC i)) hi.le) _
  have aux (n : ℕ) : ∃ s : Fin n → I, ∑ q, (∑ j, g q (s j))^2 ≤ (C+1)*n := by
    induction n with
    | zero => exact ⟨Fin.elim0, by simp⟩
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨i,hi⟩ := step (fun q => ∑ j, g q (s j))
      refine ⟨Fin.cons i s, ?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
      exact hi.trans ((add_le_add_right hs _).trans_eq (by ring))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((C+1)/ε^2))
  obtain ⟨n0,hn⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (by positivity)] at hn
  have : NeZero n := ⟨(Nat.cast_pos.mp n0).ne'⟩
  obtain ⟨s,hs⟩ := aux n
  refine ⟨Slots.of (Fin n), s, fun q => ?_⟩
  change |(𝔼 j : Fin n, f q (s j)) - _| < ε

  rw [← expect_const (univ_nonempty (α := Fin n)) (E.avg (f q)), ← expect_sub_distrib,
    expect_eq_sum_div_card, card_univ, Fintype.card_fin, abs_div,
    abs_of_pos n0, div_lt_iff₀ n0]
  apply (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  refine lt_of_le_of_lt ((single_le_sum (fun q _ => sq_nonneg (∑ j, g q (s j))) (mem_univ q)).trans hs) ?_
  exact (mul_lt_mul_of_pos_right hn n0).trans_eq (by ring)
end

/-! ## Simultaneous choices -/

variable {P : Type} {ν : P → ℝ} (M : Mesh ν) (v : P)

lemma aggregate {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ V : View M v M.scale, V.Aggregate u := by
  classical
  let Q := {f : M.Ω → ℝ // Mean.Bounded f}
  let I := ℕ × Finset Q
  let U : Ultrafilter I := .of ((u : Filter ℕ) ×ˢ atTop)
  have le : (U : Filter I) ≤ (u : Filter ℕ) ×ˢ atTop := Ultrafilter.of_le _
  have t : Tendsto Prod.fst U u := (tendsto_fst (α := ℕ) (β := Finset Q)).mono_left le
  have t' : Tendsto Prod.snd U atTop := (tendsto_snd (α := ℕ) (β := Finset Q)).mono_left le
  have large := t.mono_right hu
  choose J s h using (fun (i : I) => finite_sample (M.mean i.1 v)
    (fun (q : i.2) a => q.val.val ⟨i.1,v,a⟩)
    (fun q => q.val.property.comp _) (M.spos i.1))
  let V : View M v M.scale :=
    ⟨I,U,Prod.fst,large,J,s,fun i => M.spos _,M.tendsto_scale.comp large⟩
  refine ⟨V, fun {f} hf {c} hc => ?_⟩
  rw [← u.unique t, tendsto_map'_iff]

  apply hc.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ V.small
  filter_upwards [t'.eventually (eventually_ge_atTop ({⟨f,hf⟩} : Finset Q))] with i hi
  rw [Real.dist_eq]
  exact (h i ⟨⟨f,hf⟩,hi (mem_singleton_self _)⟩).le


/-- Observables tending in mean to zero. -/
def Small (f : M.Ω → ℝ) : Prop :=
  Mean.Bounded f ∧ Tendsto (fun n => (M.mean n v).avg (fun i => |f ⟨n,v,i⟩|)) atTop (𝓝 0)

lemma auxiliary :
    ∃ V : View M v M.root, V.Auxiliary ∧ ∀ i, Subsingleton (V.J i) := by
  classical
  let Q := {f // Small M v f}
  let I := ℕ × Finset Q
  have aux (i : I) :
      ∃ n, ∃ s : M.sample n v, i.1 ≤ n ∧ ∀ q ∈ i.2, |q.val ⟨n,v,s⟩| < M.scale i.1 := by
    have t : Tendsto (fun n => (M.mean n v).avg (fun s => ∑ q ∈ i.2, |q.val ⟨n,v,s⟩|)) atTop (𝓝 0) := by
      simp_rw [Mean.sum]
      simpa using tendsto_finsetSum i.2 (fun q _ => q.property.2)
    obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop i.1).and
      (t.eventually (gt_mem_nhds (M.spos i.1)))).exists
    obtain ⟨s,hs⟩ := some_lt _ (Mean.Bounded.sum fun q _ =>
      b_abs (q.property.1.comp _)) h
    exact ⟨n,s,hn, fun q hq => lt_of_le_of_lt (single_le_sum
      (f := fun q : Q => |q.val ⟨n,v,s⟩|) (fun _ _ => abs_nonneg _) hq) hs⟩
  choose n s h hs using aux
  let U : Ultrafilter I := .of (atTop ×ˢ atTop)
  have le : (U : Filter I) ≤ atTop ×ˢ atTop := Ultrafilter.of_le _
  have t : Tendsto Prod.fst U atTop := (tendsto_fst (α := ℕ) (β := Finset Q)).mono_left le
  have t' : Tendsto Prod.snd U atTop := (tendsto_snd (α := ℕ) (β := Finset Q)).mono_left le
  have large := tendsto_atTop_mono h t
  let V : View M v M.root :=
    ⟨I,U,n,large,fun _ => Slots.of Unit,fun i _ => s i,
      fun i => M.root_pos _, M.tendsto_root.comp large⟩
  refine ⟨V, fun {f} hf {c} hc => ?_, fun _ => inferInstanceAs (Subsingleton Unit)⟩
  let q : Q := ⟨fun i => f i - c, hf.sub (.const _), hc⟩
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (M.tendsto_scale.comp t)
  filter_upwards [t'.eventually (eventually_ge_atTop ({q} : Finset Q))] with i hi
  change dist (𝔼 _ : Unit, f ⟨n i,v,s i⟩) c ≤ _
  rw [Fintype.expect_const, Real.dist_eq]
  exact (hs i q (hi (mem_singleton_self _))).le

end Sampling
end OAI.NumberTheory.BSD.C02.Sync
