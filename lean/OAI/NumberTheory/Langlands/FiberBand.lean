module

public import OAI.NumberTheory.Langlands.ProfileFiber

/-! Fiber masses on time bands. Every nonnegative bounded measurable
function on the orbit occurs as a fiber mass. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal

namespace TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {D : ClosedSubgroup (TimeGroup G)} {p : ℝ}

/-- Possible lengths consisting of finitely many standard tiles. -/
def UnitBand (D : ClosedSubgroup (TimeGroup G)) (l : ℝ) :=
  ∃ n : ℕ, l = n * span D

private lemma HasPeriod.beta_Ico_one (hp : HasPeriod D p) (u : ℝ) :
    beta D (tau D ⁻¹' Ico u (u + span D)) = ENNReal.ofReal (span D) := by
  let z : TimeGroup G := (Multiplicative.ofAdd (-u),1)
  let S := tau D ⁻¹' Ico u (u + span D)
  have hs : MeasurableSet S := measurableSet_Ico.preimage (continuous_tau D).measurable
  have he : {d | -u + tau D d ∈ Ico 0 (span D)} = S := by
    ext d
    simp only [mem_ofPred, S, mem_preimage, mem_Ico]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have h := hp.fiber_tile z
  change ∫⁻ d, ({d | -u + tau D d ∈ Ico 0 (span D)}).indicator
    (fun _ => (ENNReal.ofReal (span D))⁻¹) d ∂beta D = 1 at h
  rw [he, lintegral_indicator hs, setLIntegral_const] at h
  conv_rhs => rw [← mul_one (ENNReal.ofReal _), ← h, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (TimeGroup.span_pos D)).ne'
      ENNReal.ofReal_ne_top, one_mul]

lemma HasPeriod.beta_Ico (hp : HasPeriod D p) {l : ℝ} (hl : UnitBand D l) (u : ℝ) :
    beta D (tau D ⁻¹' Ico u (u + l)) = ENNReal.ofReal l := by
  obtain ⟨n,rfl⟩ := hl
  have h := TimeGroup.span_pos D
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
      ← Ico_union_Ico_eq_Ico (b := u + n * span D) (le_add_of_nonneg_right (by positivity)) (by linarith),
      preimage_union, measure_union
        ?dis (measurableSet_Ico.preimage (continuous_tau D).measurable),
      ih, hp.beta_Ico_one, ENNReal.ofReal_add (by positivity) h.le]
    case dis => exact disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] in
lemma UnitBand.nonneg {l} (hl : UnitBand D l) : 0 ≤ l := by
  obtain ⟨n,rfl⟩ := hl
  exact mul_nonneg (by positivity) (TimeGroup.span_pos D).le

end TimeGroup

namespace Profile

open Analysis.Langlands Langlands

open Langlands.TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]
  {x : X} {p l : ℝ}

lemma fiber_onBand {A : Profile G} (hp : HasPeriod (stab G x) p) (u : ℝ)
    (hl : UnitBand (stab G x) l)
    (h : X → ℝ) (hA : ∀ z, A z = (Ico u (u + l)).indicator (fun _ => h (z • x)) z.1.toAdd) :
    A.fiber x = (MulAction.orbit (TimeGroup G) x).indicator (fun y => l * h y) := by
  funext y
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) x
  · rw [indicator_of_mem hy]
    obtain ⟨z,rfl⟩ := hy
    rw [fiber_smul]
    simp_rw [hA,mul_smul,smul_stab]
    let a := u - z.1.toAdd
    have he : {d | z.1.toAdd + tau (stab G x) d ∈ Ico u (u+l)} =
        tau (stab G x) ⁻¹' Ico a (a+l) := by
      ext
      simp only [a,mem_preimage,mem_ofPred,mem_Ico]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    change ∫ d, ({d | z.1.toAdd + tau (stab G x) d ∈ Ico u (u+l)}).indicator
      (fun _ => h (z • x)) d ∂beta _ = _
    rw [he, integral_indicator (measurableSet_Ico.preimage (continuous_tau _).measurable),
      setIntegral_const, measureReal_def, hp.beta_Ico hl,
      ENNReal.toReal_ofReal hl.nonneg, smul_eq_mul]
  · rw [indicator_of_notMem hy, fiber_off _ _ _ hy]

variable [MeasurableSpace X] [BorelSpace X]

omit [IsTopologicalGroup G] [T2Space X] in
lemma exists_onBand (x : X) (u l : ℝ)
    {h : X → ℝ} (hm : Measurable h) (hn : 0 ≤ h) {C : ℝ} (hb : ∀ y, h y ≤ C) :
    ∃ A : Profile G, ∀ z, A z = (Ico u (u + l)).indicator (fun _ => h (z • x)) z.1.toAdd := by
  let S : Set (TimeGroup G) := {z | z.1.toAdd ∈ Ico u (u+l)}
  have hs : MeasurableSet S := measurableSet_Ico.preimage continuous_fst.toAdd.measurable
  have hc : IsCompact (closure S) := by
    let f (z : TimeGroup G) := z.1.toAdd
    have hf : IsProperMap f := isProperMap_fst_of_compactSpace
    exact (hf.isCompact_preimage (isCompact_Icc (a := u) (b := u+l))).of_isClosed_subset
      isClosed_closure (closure_minimal (preimage_mono Ico_subset_Icc_self)
        (isClosed_Icc.preimage hf.continuous))
  refine ⟨⟨S.indicator (fun z => h (z • x)), ?_, indicator_nonneg (fun _ _ => hn _)⟩, fun _ => rfl⟩
  refine (IsSignal.indicator_const C hs hc).of_norm_le_norm ((hm.comp (by fun_prop)).indicator hs) ?_
  intro z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, indicator_of_mem hz, Real.norm_of_nonneg (hn _)]
    exact (hb _).trans (Real.le_norm_self _)
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

lemma exists_fiber (hp : HasPeriod (stab G x) p) {h : X → ℝ} (hm : Measurable h) (hn : 0 ≤ h)
    {C : ℝ} (hb : ∀ y, h y ≤ C) :
    ∃ A : Profile G, A.fiber x = (MulAction.orbit (TimeGroup G) x).indicator h := by
  let l := span (stab G x)
  have hl : 0 < l := span_pos _
  obtain ⟨A,hA⟩ := exists_onBand (G := G) x 0 l (hm.div_const l)
    (fun _ => div_nonneg (hn _) hl.le)
    (fun _ => div_le_div_of_nonneg_right (hb _) hl.le)
  refine ⟨A,?_⟩
  rw [fiber_onBand hp 0 (show UnitBand _ l from ⟨1,by simp [l]⟩) (fun y => h y/l) hA]
  simp [mul_div_cancel₀ _ hl.ne']

end OAI.NumberTheory.Langlands.Profile
