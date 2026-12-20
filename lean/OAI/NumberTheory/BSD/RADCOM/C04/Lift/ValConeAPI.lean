module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ValCone
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
import OAI.NumberTheory.HeckeWeil.AR.Gap

/-!
# Limits of valued lattices

The diagonal argument: represented values in the limit are complete. Even pairs
(limit cut, observable limit) form a closed set. Uses countable incompleteness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
variable {L : ι → Type*} {M : Type*}
variable {R : (∀ i, L i) → M → Prop}

section Metric
variable [FreeUl U] [PseudoMetricSpace M]
variable {good : ∀ i, L i → Prop}
variable (hsrc : ∀ ⦃xs x⦄, R xs x → ∀ᶠ i in U, good i (xs i))
variable (hex : ∀ ⦃xs⦄, (∀ᶠ i in U, good i (xs i)) → ∃ x, R xs x)
variable {d : ∀ i, L i → L i → ℝ}
variable (hdist : ∀ ⦃xs x ys y⦄, R xs x → R ys y →
    Tendsto (fun i => d i (xs i) (ys i)) U (𝓝 (dist x y)))
include hsrc hex hdist

/-- Diagonal representatives of a Cauchy sequence, retaining an eventual property per row. -/
lemma cauchy_rep_diagonal {x : ℕ → M} {xs : ℕ → ∀ i, L i} {P : ℕ → ι → Prop}
    (hx : CauchySeq x) (hxs : ∀ n, R (xs n) (x n)) (hP : ∀ n, ∀ᶠ i in U, P n i) :
    ∃ (k : ι → ℕ), Tendsto k U atTop ∧ (∀ᶠ i in U, P (k i) i) ∧
      ∃ y, R (fun i => xs (k i) i) y ∧ Tendsto x atTop (𝓝 y) := by
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h⟩ := FreeUl.diagonal (U := U) (P := fun n i =>
    P n i ∧ good i (xs n i) ∧ ∀ j ∈ Finset.Iic n,
      d i (xs j i) (xs n i) < dist (x j) (x n) + ε n) fun n =>
        (hP n).and <| (hsrc (hxs n)).and <| (Finset.eventually_all _).mpr fun j _ =>
          (hdist (hxs j) (hxs n)).eventually_lt_const (lt_add_of_pos_right _ (hε n))
  obtain ⟨y, hy⟩ := hex (xs := fun i => xs (k i) i) (h.mono fun i hi => hi.2.1)
  refine ⟨k, hk, h.mono (fun _ hi => hi.1), y, hy, Metric.tendsto_nhds.mpr fun e he => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (e / 2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with j hj
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [← sub_zero (dist ..)]
  refine le_of_tendsto ((hdist (hxs j) hy).sub (hε'.comp hk)) ?_
  filter_upwards [hk.eventually (eventually_ge_atTop j), h] with i hi h'
  exact (sub_le_iff_le_add.mpr (h'.2.2 j (Finset.mem_Iic.mpr hi)).le).trans
    (hN _ hj _ (hj.trans hi)).le

lemma isComplete_represented : IsComplete {x | ∃ xs, R xs x} := by
  rw [← completeSpace_coe_iff_isComplete]
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  have hx' : CauchySeq (fun n => (x n).val) := Metric.cauchySeq_iff.mpr
    ((Metric.cauchySeq_iff (u := x)).mp hx)
  choose xs hxs using (show ∀ n, ∃ xs, R xs (x n).val from fun n => (x n).property)
  obtain ⟨_, _, _, y, h, hy⟩ := cauchy_rep_diagonal hsrc hex hdist hx' hxs (fun n => hsrc (hxs n))
  exact ⟨⟨y, _, h⟩, tendsto_subtype_rng.mpr hy⟩

lemma isClosed_graph_represented [T2Space M] {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨x, hx, h⟩ := exists_seq_forall_of_frequently (mem_closure_iff_frequently.mp hp)
  have hfst : Tendsto (fun n => (x n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hx
  have hsnd : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hx
  simp only [Set.mem_ofPred_eq] at h ⊢
  choose xs hxs hok hobs using h
  obtain ⟨ε, -, hε, hε'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨k, hk, h, y, hy, hy'⟩ := cauchy_rep_diagonal hsrc hex hdist hfst.cauchySeq hxs
    (P := fun n i => ok i (xs n i) ∧ dist (obs i (xs n i)) (x n).2 < ε n)
    (fun n => (hok n).and (Metric.tendsto_nhds.mp (hobs n) _ (hε n)))
  rw [tendsto_nhds_unique hfst hy']
  refine ⟨_, hy, h.mono fun _ hi => hi.1, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have h' : Tendsto (fun i => ε (k i) + dist (x (k i)).2 p.2) U (𝓝 0) := by
    simpa using (hε'.comp hk).add (tendsto_iff_dist_tendsto_zero.mp (hsnd.comp hk))
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ h'
  exact h.mono fun i hi => (dist_triangle _ _ _).trans (add_le_add_left hi.2.le _)

end Metric

namespace ValCone
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {s : ∀ i, L i} {t : M} {r : ι → ℝ}

section
variable {l : Filter ι}
variable (h : ValCone l s t R r) {xs ys : ∀ i, L i} {x y : M}
include h

theorem tendsto_gap (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 (gap x y)) := by
  simp_rw [gap, mul_sub]
  exact (h.tendsto_len hx).sub (h.tendsto_len (h.inf hx hy))

theorem tendsto_d1 (hx : R xs x) (hy : R ys y) :
    Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 (d1 x y)) := by
  simp_rw [d1, mul_add]
  exact (h.tendsto_gap hx hy).add (h.tendsto_gap hy hx)

variable [l.NeBot] [Strict M]

theorem le_iff (hx : R xs x) (hy : R ys y) :
    x ≤ y ↔ Tendsto (fun i => r i * gap (xs i) (ys i)) l (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_gap hx hy,
    tendsto_nhds_unique (h.tendsto_gap hx hy)⟩

theorem eq_iff (hx : R xs x) (hy : R ys y) :
    x = y ↔ Tendsto (fun i => r i * d1 (xs i) (ys i)) l (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun he => he ▸ h.tendsto_d1 hx hy,
    tendsto_nhds_unique (h.tendsto_d1 hx hy)⟩

theorem le (hx : R xs x) (hy : R ys y) (hle : ∀ᶠ i in l, xs i ≤ ys i) : x ≤ y := by
  refine (h.le_iff hx hy).mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [hle] with i hi
  rw [gap, inf_eq_left.mpr hi, sub_self, mul_zero]

theorem eq (hx : R xs x) (hy : R ys y) (he : ∀ᶠ i in l, xs i = ys i) : x = y :=
  le_antisymm (h.le hx hy (he.mono fun _ hi => hi.le)) (h.le hy hx (he.mono fun _ hi => hi.ge))

theorem congr (hx : R xs x) (he : ∀ᶠ i in l, xs i = ys i) : R ys x := by
  obtain ⟨y, hy⟩ := h.exists_rep (xs := ys)
    ((he.and (h.src hx)).mono fun _ hi => hi.1 ▸ hi.2)
  rwa [h.eq hx hy he]
end

variable [FreeUl U] [MetricSpace M]
variable (h : ValCone U s t R r) (hd : ∀ x y : M, dist x y = d1 x y)
include h hd

theorem isComplete : IsComplete {x | ∃ xs, R xs x} :=
  isComplete_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy)

theorem isClosed_graph {T : Type*} [PseudoMetricSpace T]
    (ok : ∀ i, L i → Prop) (obs : ∀ i, L i → T) :
    IsClosed {p : M × T | ∃ xs, R xs p.1 ∧ (∀ᶠ i in U, ok i (xs i)) ∧
      Tendsto (fun i => obs i (xs i)) U (𝓝 p.2)} :=
  isClosed_graph_represented (good := fun i x => x ≤ s i)
    (fun {_ _} => h.src) (fun {_} => h.exists_rep)
    (d := fun i x y => r i * d1 x y)
    (fun {_ x _ y} hx hy => (hd x y) ▸ h.tendsto_d1 hx hy) ok obs

end ValCone
end OAI.NumberTheory.BSD.RADCOM
