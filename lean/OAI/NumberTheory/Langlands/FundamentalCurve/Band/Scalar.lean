module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact
public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.Profile.Interaction

/-! Scalar profiles, and interface to local density calculation. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band

open _root_.MeasureTheory Filter Set Topology TimeGroup

def time : TimeGroup Unit ≃ₜ ℝ where
  toFun z := z.1.toAdd
  invFun := atTime
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by unfold atTime; fun_prop

lemma atTime_mul (a b) : atTime a * atTime b = atTime (a+b) := rfl
lemma atTime_inv (a) : (atTime a)⁻¹ = atTime (-a) := rfl
lemma atTime_onto : Function.Surjective atTime := time.symm.surjective

lemma mp_time : MeasurePreserving time (kappa Unit) volume :=
  preserving_toAdd.comp measurePreserving_fst

lemma mp_atTime : MeasurePreserving atTime volume (kappa Unit) :=
  mp_time.symm time.toMeasurableEquiv

lemma integral_real (f : TimeGroup Unit → ℝ) :
    ∫ z, f z ∂kappa Unit = ∫ a, f (atTime a) :=
  (mp_atTime.integral_comp time.symm.toMeasurableEquiv.measurableEmbedding _).symm

variable (P Q : Scalar)

lemma τ_nn (x) : 0 ≤ τ P x := P.nonneg_apply _
lemma τ_meas : Measurable (τ P) := P.measurable.comp mp_atTime.measurable
lemma τ_cpt : HasCompactSupport (τ P) := P.hasCompactSupport.comp_homeomorph time.symm
lemma τ_int : Integrable (τ P) := mp_atTime.integrable_comp_of_integrable P.integrable

lemma τ_right (x a) : τ (P.right (atTime x)) a = τ P (a-x) := rfl

lemma mass_real : P.mass = ∫ a, τ P a := integral_real _
lemma dist_real : dist P Q = ∫ a, ‖τ P a - τ Q a‖ :=
  (Profile.dist_eq P Q).trans (integral_real _)

lemma interact (x) : Q.interaction P (atTime x) =
    ∫ a, Real.exp a * τ Q a * τ P (a+x) := by
  unfold Profile.interaction
  rw [integral_real]
  simp_rw [mul_comm (Real.exp _) (τ Q _)]
  rfl

lemma interact_one : Q.interaction P 1 = ∫ a, Real.exp a * τ Q a * τ P a := by
  rw [show (1 : TimeGroup Unit) = atTime 0 from rfl]
  simpa only [add_zero] using interact P Q 0

variable {P Q}

lemma τ_ext (h : ∀ a, τ P a = τ Q a) : P = Q := Profile.ext (fun z => h (time z))

def mask (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :=
  P.restrict (hs.preimage time.measurable)


lemma τ_mask (P : Scalar) {s : Set ℝ} (hs : MeasurableSet s) :
    τ (mask P hs) = s.indicator (τ P) := by
  ext a
  simp only [τ, mask, Profile.coe_restrict]
  by_cases h : a ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (show atTime a ∈ time ⁻¹' s from h)]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem (show atTime a ∉ time ⁻¹' s from h)]

lemma mass_mask {s : Set ℝ} (hs : MeasurableSet s) :
    (mask P hs).mass = ∫ a in s, τ P a := by
  rw [mass_real, τ_mask, integral_indicator hs]

def bar (r b : ℝ) : Scalar :=
  Profile.strip ((measurableSet_Ioc (a := 0) (b := r)).preimage time.measurable)
    ((time.isCompact_preimage.mpr isCompact_Icc).closure_of_subset
      (preimage_mono Ioc_subset_Icc_self))
    b.toNNReal

lemma τ_bar (r b) :
    τ (bar r b) = (Ioc 0 r).indicator (fun _ => max b 0) := by
  ext a
  simp only [τ, bar, Profile.coe_strip, Real.coe_toNNReal']
  by_cases h : a ∈ Ioc 0 r
  · rw [indicator_of_mem h, indicator_of_mem
      (show atTime a ∈ time ⁻¹' Ioc 0 r from h)]
  · rw [indicator_of_notMem h, indicator_of_notMem
      (show atTime a ∉ time ⁻¹' Ioc 0 r from h)]

lemma mass_bar {r : ℝ} (hr : 0 ≤ r) (b) : (bar r b).mass = max b 0 * r := by
  rw [mass_real, τ_bar, integral_indicator measurableSet_Ioc, setIntegral_const]
  simp [Real.volume_real_Ioc, hr, mul_comm]

lemma dist_bar {r : ℝ} (hr : 0 ≤ r) (b b') :
    dist (bar r b) (bar r b') ≤ |b - b'| * r := by
  rw [dist_real, τ_bar, τ_bar]
  have e : (fun a => ‖(Ioc 0 r).indicator (fun _ => max b 0) a -
      (Ioc 0 r).indicator (fun _ => max b' 0) a‖) =
      (Ioc 0 r).indicator (fun _ => |max b 0 - max b' 0|) := by
    ext a
    by_cases ha : a ∈ Ioc 0 r <;> simp [ha]
  rw [e, integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc, sub_zero, max_eq_left hr, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_max_sub_max_le_abs _ _ _) hr

/-- Interface: identity-address scalar cost. -/
structure Tariff (L : Scalar → Scalar → ℝ → ℝ) : Prop where
  concave (P Q : Scalar) : ConcaveOn ℝ (Ici 0) (L P Q)
  nn (P Q : Scalar) {d} : 0 ≤ d → 0 ≤ L P Q d
  ub (P Q : Scalar) {d} : 0 ≤ d → L P Q d ≤ d * min P.mass Q.mass
  lip (P Q P' Q' : Scalar) {d} : 0 ≤ d →
    |L P Q d - L P' Q' d| ≤ d * (dist P P' + dist Q Q')
  split (P Q : Scalar) {s : Set ℝ} (hs : MeasurableSet s) {d} : 0 ≤ d →
    L P Q d = L (mask P hs) (mask Q hs) d + L (mask P hs.compl) (mask Q hs.compl) d
  shift (P Q : Scalar) (x) {d} : 0 ≤ d →
    L (P.right (atTime x)) (Q.right (atTime x)) d =
      Real.exp x * L P Q (d * Real.exp (-x))
  short {b c r d : ℝ} : 0 ≤ b → 0 ≤ c → 0 ≤ r → 0 ≤ d → d ≤ |b-c| →
    L (bar r b) (bar r c) d = d * min b c * r
  long (P Q : Scalar) {d} : 0 ≤ d →
    (∀ a x, 0 < τ Q a → 0 < τ P x → Real.exp a * (τ Q a + τ P x) ≤ d) →
    L P Q d = Q.interaction P 1
  mono (P Q : Scalar) : MonotoneOn (L P Q) (Ici 0)

end OAI.NumberTheory.Langlands.FundamentalCurve.Band
