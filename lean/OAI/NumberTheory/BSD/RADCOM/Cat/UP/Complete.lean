module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

/-!
# Metric completeness of the rank ultraproduct
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

theorem cut_gap (ha : FitsCut U A) (hb : FitsCut U B) :
    Tendsto (fun i => gap (A i) (B i)) U (𝓝 (gap (cut U A) (cut U B))) := by
  unfold gap
  rw [← cut_inf ha hb]
  exact (cut_len ha).sub (cut_len ha.inf_right)

theorem cut_dist (ha : FitsCut U A) (hb : FitsCut U B) :
    Tendsto (fun i => dist (A i) (B i)) U (𝓝 (dist (cut U A) (cut U B))) :=
  (cut_gap ha hb).add (cut_gap hb ha)

theorem cut_le_iff (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U A ≤ cut U B ↔ Tendsto (fun i => gap (A i) (B i)) U (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun e => e ▸ cut_gap ha hb, tendsto_nhds_unique (cut_gap ha hb)⟩

theorem cut_eq_iff (ha : FitsCut U A) (hb : FitsCut U B) :
    cut U A = cut U B ↔ Tendsto (fun i => dist (A i) (B i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun e => e ▸ cut_dist ha hb, tendsto_nhds_unique (cut_dist ha hb)⟩

variable [FreeUl U]

/-- Diagonal choice in a sequence converging in cut distance, with
side conditions. The `P` can encode finitely many side conditions at
each stage (even increasing with the stage). -/
theorem diagonal_cut (ha : FitsCut U A) (B : ℕ → ∀ i, (C i).Cut)
    (hb : ∀ n, ∀ᶠ i in (U : Filter ι), B n i ≤ A i)
    (hc : CauchySeq (fun n => cut U (B n)))
    (P : ℕ → ι → Prop) (hp : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧
      (∀ᶠ i in (U : Filter ι), B (d i) i ≤ A i ∧ P (d i) i) ∧
      Tendsto (fun n => cut U (B n)) atTop (𝓝 (cut U (fun i => B (d i) i))) := by
  obtain ⟨r, -, rpos, rlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let q n := cut U (B n)
  have hs n := ha.mono (hb n)
  have hm n : ∀ᶠ i in (U : Filter ι), (B n i ≤ A i ∧ P n i) ∧
      ∀ k ≤ n, dist (B k i) (B n i) < dist (q k) (q n) + r n := by
    refine ((hb n).and (hp n)).and ?_
    exact (eventually_all_finite (Set.finite_le_nat n)).mpr fun k _ =>
      (cut_dist (hs k) (hs n)).eventually_lt_const
        (lt_add_of_pos_right _ (rpos n))
  obtain ⟨d, hd, h⟩ := FreeUl.diagonal hm
  refine ⟨d, hd, h.mono fun _ => And.left, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hs' : FitsCut U (fun i => B (d i) i) := ha.mono (h.mono fun _ hi => hi.1.1)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε/3) (by positivity)
  refine ⟨N, fun k hk => lt_of_le_of_lt (le_of_tendsto (cut_dist (hs k) hs') ?_)
    (show ε/3 + ε/3 < ε by linarith only [hε])⟩
  filter_upwards [h, hd.eventually (eventually_ge_atTop k),
    hd.eventually (rlim.eventually_lt_const (show 0 < ε/3 by positivity))] with i hi hi' hr
  exact (hi.2 k hi').le.trans (add_le_add (hN _ hk _ (le_trans hk hi')).le hr.le)

instance : (UP U C).Complete where
  complete a := by
    obtain ⟨A, ha, rfl⟩ := cut_lift a
    apply UniformSpace.complete_of_cauchySeq_tendsto
    intro q hq
    choose B hb e using fun n => cut_lift_le ha (q n).property
    have e' : (fun n => cut U (B n)) = fun n => (q n).val := funext e
    have h : CauchySeq (fun n => cut U (B n)) := by
      rw [e']
      exact hq.map uniformContinuous_subtype_val
    obtain ⟨d, _, hd, ht⟩ := diagonal_cut ha B (fun n => .of_forall (hb n)) h
      (fun _ _ => True) (by simp)
    rw [e'] at ht
    exact ⟨⟨_, cut_mono ha (hd.mono fun _ => And.left)⟩, tendsto_subtype_rng.2 ht⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
