module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist

/-!
Gap-as-a-function-of-strike converges uniformly in the tight BT ultrapower.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist
open Filter Topology MeasureTheory BT

variable {I : Type*} {U : Ultrafilter I}
variable {X : Type*} [Zero X] [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X]
variable {x y : I → X} {p q : Mist U X}

lemma gap_uniform_nonneg (hx : (mist U X).Rep x p) (hy : (mist U X).Rep y q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter I), ∀ t ≥ 0,
      |gap (x i) (shift (y i) t) - gap p (shift q t)| < ε := by
  by_contra! h
  obtain ⟨t,ht⟩ := h.choice
  have K (s : ℝ) := hx.tendsto_gap ((mist U X).rep_shift hy s)
  obtain ⟨d,hd⟩ : ∃ d : ℝ, gap p (shift q d) < ε := by
    by_contra! hh
    have : IntegrableOn (fun _ : ℝ => ε) (Set.Ici 0) :=
      (integrable_gap q p).mono' aestronglyMeasurable_const (.of_forall fun s => by
        simpa [Real.norm_eq_abs, abs_of_pos hε] using hh s)
    simp [integrableOn_const_iff, hε.ne'] at this
  obtain ⟨s,_,hs⟩ : ∃ s ∈ Set.Icc 0 d, Tendsto t U (𝓝 s) := by
    refine isCompact_Icc.ultrafilter_le_nhds (U.map t) ?_
    rw [le_principal_iff]
    change ∀ᶠ i in (U : Filter I), t i ∈ Set.Icc 0 d
    filter_upwards [ht, (K d).eventually (gt_mem_nhds hd)] with i hi h'
    refine ⟨hi.1, le_of_not_gt fun h'' => hi.2.not_gt ?_⟩
    have a : gap p (shift q (t i)) < ε := (gap_shift_antitone _ _ h''.le).trans_lt hd
    have b : gap (x i) (shift (y i) (t i)) < ε :=
      (gap_shift_antitone _ _ h''.le).trans_lt h'
    exact abs_sub_lt_iff.mpr
      ⟨(sub_le_self _ (gap_nonneg ..)).trans_lt b, (sub_le_self _ (gap_nonneg ..)).trans_lt a⟩
  have a : Tendsto (fun i => gap (x i) (shift (y i) (t i))) U
      (𝓝 (gap p (shift q s))) := by
    apply (K s).congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun i =>
      (lipschitz_gap_shift (x i) (y i)).dist_le_mul s (t i))
    simpa using ((tendsto_const_nhds (x := s)).dist hs).const_mul (BT.mass X)
  have b := ((continuous_gap_shift p q).tendsto s).comp hs
  have F : Tendsto (fun i => |gap (x i) (shift (y i) (t i)) - gap p (shift q (t i))|)
      U (𝓝 0) := by simpa using (a.sub b).abs
  obtain ⟨i,hi,hi'⟩ := (ht.and (F.eventually (gt_mem_nhds hε))).exists
  exact hi.2.not_gt hi'

lemma gap_uniform (hx : (mist U X).Rep x p) (hy : (mist U X).Rep y q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (U : Filter I), ∀ t,
      |gap (x i) (shift (y i) t) - gap p (shift q t)| < ε := by
  filter_upwards [gap_uniform_nonneg hx hy hε, gap_uniform_nonneg hy hx (half_pos hε),
    Metric.tendsto_nhds.mp (((mist U X).tendsto_rk hx).sub ((mist U X).tendsto_rk hy))
      _ (half_pos hε)] with i a b c t
  rcases le_total 0 t with h|h
  · exact a t h
  specialize b _ (neg_nonneg.mpr h)
  rw [Real.dist_eq] at c
  have l := gap_sub_gap_swap (x i) (shift (y i) t)
  have r := gap_sub_gap_swap p (shift q t)
  rw [rk_shift, gap_shift_left] at l r
  rw [mass] at r
  rw [abs_lt] at b c ⊢
  constructor <;> linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist
