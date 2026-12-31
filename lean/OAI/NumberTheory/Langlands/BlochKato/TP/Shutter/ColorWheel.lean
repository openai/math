module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shutter
import OAI.NumberTheory.Langlands.Proportion
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Color-window calibration

For stabilizer Haar with time normalization at x,
restrict to trivial color for a finite field level. On any
half-open time window of length l, where l belongs to
the corresponding local time grid, the mass is exactly
l divided by (global degree times local weight).
Periodicity gives independence of offset. To identify
the constant, integrate the fiber mass over the orbit:
the support has place measure equal to the local weight.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

namespace Shutter

open MeasureTheory.Langlands

open TimeGroup Set _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

lemma window_periodic (x : PlacePt K) (H : ClosedSubgroup (TimeGroup K))
    {l : ℝ} (hl : 0 ≤ l) (g : x.D) (hg : (g : TimeGroup K) ∈ H)
    (ht : tau x.D g = l) (a b : ℝ) :
    (beta x.D).real (windowSet x H l a) = (beta x.D).real (windowSet x H l b) := by
  let μ := beta x.D
  let S (a b : ℝ) := {z : x.D | (z : TimeGroup K) ∈ H ∧ tau x.D z ∈ Ico a b}
  have ms a b : MeasurableSet (S a b) := (H.isClosed'.measurableSet.preimage
    measurable_subtype_coe).inter (measurableSet_Ico.preimage (continuous_tau _).measurable)
  have fin a b : μ (S a b) ≠ ⊤ := by
    have h := ((proper_tau x.D).isCompact_preimage (isCompact_Icc (a := a) (b := b)))
    exact ((measure_mono (t := tau x.D ⁻¹' Icc a b) (fun _ hz ↦ Ico_subset_Icc_self hz.2)).trans_lt
      h.measure_lt_top).ne
  have add {a b c} (h : a ≤ b) (k : b ≤ c) :
      μ.real (S a c) = μ.real (S a b) + μ.real (S b c) := by
    have e : S a c = S a b ∪ S b c := by
      ext; simp only [S,← Ico_union_Ico_eq_Ico h k,and_or_left,mem_union,mem_ofPred]
    rw [e]
    exact measureReal_union (disjoint_left.mpr (fun _ hi hj ↦ hi.2.2.not_ge hj.2.1))
      (ms _ _) (fin _ _) (fin _ _)
  wlog hab : a ≤ b generalizing a b
  · exact (this b a (not_le.mp hab).le).symm
  have e : (g * ·) ⁻¹' S (a+l) (b+l) = S a b := by
    ext z
    simp [S,tau_mul,ht,mem_Ico,add_comm l]
    exact fun _ _ ↦ H.toSubgroup.mul_mem_cancel_left hg
  have et : μ.real (S a b) = μ.real (S (a+l) (b+l)) := by
    rw [← e, measureReal_def, measure_preimage_mul]
    rfl
  change μ.real (S a (a+l)) = μ.real (S b (b+l))
  linarith [add hab (by linarith : b ≤ b+l),
    add (by linarith : a ≤ a+l) (by linarith : a+l ≤ b+l)]

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable (K) in
/-- Trivial-color subgroup. -/
def clear : ClosedSubgroup (TimeGroup K) :=
  ⟨(KF K ι).toSubgroup.comap (MonoidHom.snd _ _),
    (KF K ι).isClosed.preimage continuous_snd⟩

private lemma placeProb_width (x : PlacePt K) :
    (placeProb K x.rational).real (placeFiber K ι (x.place ι)) = (x.place ι).weight := by
  have sub : placeFiber K ι (x.place ι) ⊆ placeFiber K (.id ℚ) x.rational := by
    intro y hy
    change y.rational = x.rational
    rw [← x.restrict_rational ι, ← y.restrict_rational ι, show y.place ι = x.place ι from hy]
  rw [measureReal_def, ← restrict_placeMeasure, Measure.restrict_apply (measurableSet_placeFiber ..),
    inter_eq_left.mpr sub, placeMeasure_weight, ENNReal.toReal_ofReal]
  exact (Place.weight_pos _).le

omit [Stabilizers K] [SecondCountableTopology K] in
private lemma clear_window {l : ℝ} (hl : 0 ≤ l) :
    ∃ A : Profile K, (Module.finrank ℚ F : ℝ) * A.mass = l ∧
      (A : TimeGroup K → ℝ) = {z : TimeGroup K | z ∈ clear K ι ∧ z.1.toAdd ∈ Ico 0 l}.indicator
        (fun _ ↦ 1) := by
  let r := Multiplicative.toAdd ⁻¹' Ico 0 l
  have cr : IsCompact (closure r) := show IsCompact (closure (Ico 0 l)) from
    isCompact_Icc.closure_of_subset Ico_subset_Icc_self
  have mr : MeasurableSet r := show MeasurableSet (Ico 0 l) from measurableSet_Ico
  let s := r ×ˢ (KF K ι : Set K)
  have hc : IsCompact (closure s) := by
    rw [closure_prod_eq]
    exact cr.prod (isClosed_closure.isCompact)
  refine ⟨Profile.strip (mr.prod (KF K ι).isOpen.measurableSet) hc 1, ?_, ?_⟩
  · have : (KF K ι).toSubgroup.FiniteIndex := _root_.Subgroup.finiteIndex_of_finite_quotient
    have hm := Subgroup.index_mul_measure (KF K ι).toSubgroup (KF K ι).isOpen.measurableSet (haarProb K)
    rw [KF.index, measure_univ] at hm
    have vol : volume r = ENNReal.ofReal l := by
      change volume (Ico 0 l) = _
      simp
    change _ * haarProb K (KF K ι) = _ at hm
    rw [Profile.mass_strip, NNReal.coe_one, mul_one, measureReal_def, kappa, Measure.prod_prod,
      ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul, mul_left_comm, hm,
      mul_one, vol, ENNReal.toReal_ofReal hl]
  · rw [Profile.coe_strip, NNReal.coe_one]
    congr 1
    ext; exact and_comm

lemma clear_mass (x : PlacePt K) {l : ℝ} (hl : 0 ≤ l)
    (ht : l ∈ grid (x.place ι).period) (b : ℝ) :
    (beta x.D).real (windowSet x (clear K ι) l b) =
      l / ((x.place ι).weight * Module.finrank ℚ F) := by
  obtain ⟨A,hm,hA⟩ := clear_window (K := K) ι hl
  let s := {z : TimeGroup K | z ∈ clear K ι ∧ z.1.toAdd ∈ Ico 0 l}
  have ev (z : TimeGroup K) := congrFun hA z
  let c := (beta x.D).real (windowSet x (clear K ι) l b)
  let Y := placeFiber K ι (x.place ι)
  have off y (hy : y ∉ Y) : A.fiber x y = 0 := by
    by_contra hn
    obtain ⟨z,hz,rfl⟩ := A.fiber_support x hn
    have h : z ∈ s := by
      by_contra h
      exact hz ((ev _).trans (indicator_of_notMem h _))
    exact hy (x.place_smul ι (z.1,⟨_,h.1⟩))
  have val (y) (hy : y ∈ Y) : A.fiber x y = c := by
    obtain ⟨z,rfl⟩ := (x.place_eq_place ι y).mp (Eq.symm hy)
    let g := ZF.subtype K ι z
    have hg : g ∈ clear K ι := z.2.2
    let b' := -g.1.toAdd
    have ef : (fun d : x.D ↦ A (g*d)) =
        (windowSet x (clear K ι) l b').indicator (fun _ ↦ 1) := by
      funext d
      have hd : g*d ∈ s ↔ d ∈ windowSet x (clear K ι) l b' := by
        exact and_congr ((clear K ι).toSubgroup.mul_mem_cancel_left hg) (by
          simp only [tau,b',mem_Ico,Prod.fst_mul,toAdd_mul]
          exact and_congr (by constructor <;> intro h <;> linarith)
            (by constructor <;> intro h <;> linarith))
      rw [ev]
      by_cases h : d ∈ windowSet x (clear K ι) l b'
      · rw [indicator_of_mem (hd.mpr h), indicator_of_mem h]
      · rw [indicator_of_notMem (hd.not.mpr h), indicator_of_notMem h]
    rw [Profile.fiber_smul]
    change (∫ d : x.D, A (g*d) ∂beta x.D) = c
    rw [ef, integral_indicator (window_meas _), setIntegral_const, smul_eq_mul, mul_one]
    obtain ⟨w, hw⟩ := (x.hasPeriod_place ι).range_tau.symm ▸ ht
    let d : x.D := ⟨ZF.subtype K ι w,w.2⟩
    exact window_periodic x (clear K ι) hl d (w : ZF K ι).2.2 hw b' b
  have e : A.fiber x = Y.indicator (fun _ ↦ c) := by
    funext y
    by_cases hy : y ∈ Y
    · rw [val y hy, indicator_of_mem hy]
    · rw [off y hy, indicator_of_notMem hy]
  have eq : (x.place ι).weight * c = A.mass := by
    rw [← A.fiber_integral x x.hasPeriod ((placeProb_ae K x.rational).mono
      (fun y hy ↦ (x.rational_eq y).mp hy.symm)), e,
      integral_indicator (measurableSet_placeFiber ..), setIntegral_const, smul_eq_mul,
      placeProb_width]
  rw [← eq, ← mul_assoc, mul_comm _ (x.place ι).weight] at hm
  have dpos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  exact (eq_div_iff (mul_pos (Place.weight_pos _) dpos).ne').mpr
    ((mul_comm ..).trans hm)

end Shutter
end OAI.NumberTheory.Langlands.BlochKato.TP
