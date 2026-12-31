module

public import OAI.Analysis.Fourier.WeightedSobolev.PhysicalSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Translations, dilations and cosine modulations

First calculate on L² by the integral formula and density. Then
construct on Sobolev spaces by their action on weighted coefficients.
For dilations and modulations this needs bounds on weight ratios.

* `Shift` constructs `translate`. Hartley transform gives a cosine term
  and a sine term with reflection—not a complex exponential multiplier!
  This action commutes with weights by evenness (`Shift.lift_hartleyTransform`).
* `Modulation` constructs `modCos` by applying the same translation
  formula with space and frequency interchanged, averaging opposite shifts
  to cancel the reflected term.
* `Scale` constructs `dilate` for polynomial weights.

For each we get actions on representatives (both physical and `HasHartleyTransform`).
For translation and dilation we also prove joint continuity in parameters
and input, working directly on weighted coefficients.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Weight} {ι : Type} {l : Filter ι}

/-! ## Translation -/

theorem aeShift (a : R3) {p : R3 → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (x + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

/-- Translation in L². -/
def shift (a : R3) : SpatialL2 E →L[ℝ] SpatialL2 E :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume a)).toContinuousLinearMap

theorem shift_ae (a : R3) (f : SpatialL2 E) :
    (shift a f : R3 → E) =ᵐ[volume] fun x => f (x + a) :=
  Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right volume a)

/-- Hartley-side translation. -/
def hartTranslate (a : R3) (h : R3 → E) (ξ : R3) :=
  Real.cos (2 * π * ⟪ξ, a⟫) • h ξ - Real.sin (2 * π * ⟪ξ, a⟫) • h (-ξ)

namespace Shift

variable (a : R3)

def c (ξ : R3) := Real.cos (2 * π * ⟪ξ, a⟫)
def s (ξ : R3) := Real.sin (2 * π * ⟪ξ, a⟫)

theorem cb : CBound (c a) 1 := ⟨by unfold c; fun_prop, fun _ => Real.abs_cos_le_one _⟩
theorem sb : CBound (s a) 1 := ⟨by unfold s; fun_prop, fun _ => Real.abs_sin_le_one _⟩

theorem kernel (ξ x : R3) :
    cas ξ (x - a) = c a ξ * cas ξ x - s a ξ * cas (-ξ) x := by
  unfold cas c s
  rw [inner_sub_right, inner_neg_left, mul_sub, Real.cos_sub, Real.sin_sub, mul_neg,
    Real.cos_neg, Real.sin_neg]
  ring

/-- L² operator of `hartTranslate`. -/
def T : SpatialL2 E →L[ℝ] SpatialL2 E :=
  scalarL2 (c a) - scalarL2 (s a) ∘L reflectL2.toContinuousLinearMap

theorem T_apply (f : SpatialL2 E) :
    T a f = scalarL2 (c a) f - scalarL2 (s a) (reflectL2 f) := rfl

theorem T_ae {f : SpatialL2 E} {φ} (hf : (f : R3 → E) =ᵐ[volume] φ) :
    (T a f : R3 → E) =ᵐ[volume] hartTranslate a φ := by
  rw [T_apply]
  refine (Lp.coeFn_sub ..).trans ((((cb a).ae f).sub ((sb a).ae _)).trans ?_)
  filter_upwards [hf, (reflectL2_ae f).trans (aeNeg hf)] with ξ h h'
  rw [Pi.sub_apply, h, h']
  rfl

theorem T_tendsto [l.IsCountablyGenerated] {b : ι → R3} (hb : Tendsto b l (𝓝 a))
    {f : ι → SpatialL2 E} {g} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => T (b i) (f i)) l (𝓝 (T a g)) := by
  have hp (ξ : R3) :
      Tendsto (fun i => 2 * π * ⟪ξ, b i⟫) l (𝓝 (2 * π * ⟪ξ, a⟫)) :=
    (tendsto_const_nhds.inner hb).const_mul _
  simp only [T_apply]
  exact ((cb a).tendsto (Eventually.of_forall fun _ => cb _)
    (fun ξ => (Real.continuous_cos.tendsto _).comp (hp ξ)) hf).sub
    ((sb a).tendsto (Eventually.of_forall fun _ => sb _)
      (fun ξ => (Real.continuous_sin.tendsto _).comp (hp ξ))
      ((reflectL2.continuous.tendsto _).comp hf))

theorem integral_shift {f : R3 → E} (hf : Integrable f) (ξ : R3) :
    hartleyIntegral (fun x => f (x + a)) ξ =
      c a ξ • hartleyIntegral f ξ - s a ξ • hartleyIntegral f (-ξ) := by
  unfold hartleyIntegral
  rw [← integral_smul, ← integral_smul, ← integral_sub]
  case hf => exact (integrable_cas hf _).smul _
  case hg => exact (integrable_cas hf _).smul _
  trans ∫ x, cas ξ (x - a) • f x
  · rw [← integral_add_right_eq_self (fun x => cas ξ (x - a) • f x) a]
    simp only [add_sub_cancel_right]
  · simp only [kernel, sub_smul, mul_smul]

variable [FiniteDimensional ℝ E]

theorem intertwine (f : SpatialL2 E) : hartley (shift a f) = T a (hartley f) := by
  induction f using L2_induction with
  | hc =>
    exact isClosed_eq (hartley.continuous.comp (shift a).continuous)
      ((T a).continuous.comp hartley.continuous)
  | h f hf =>
    have hi : Integrable (shift a f) :=
      (hf.comp_add_right a).congr (shift_ae _ _).symm
    refine Lp.ext ((hartley_ae hi).trans (EventuallyEq.trans ?_ (T_ae a (hartley_ae hf)).symm))
    rw [hartleyIntegral_congr (shift_ae ..)]
    exact Eventually.of_forall (integral_shift a hf)

omit [FiniteDimensional ℝ E] in
theorem lift_hartleyTransform (f : HartleySpace w E) :
    (liftCoeff w w (T a) f).hartleyTransform = T a f.hartleyTransform := by
  refine Lp.ext (EventuallyEq.trans ?_ (T_ae a EventuallyEq.rfl).symm)
  apply hart_iff_coeff.mpr
  rw [liftCoeff_coeff]
  refine (T_ae a f.coeff_ae).trans (Eventually.of_forall ?_)
  intro ξ
  dsimp only [hartTranslate]
  rw [w.neg, smul_sub, smul_comm _ (w ξ), smul_comm (Real.sin _) (w ξ)]

theorem lift_phys (f : HartleySpace w E) :
    HasRepresentative (liftCoeff w w (T a) f) (fun x => f (x + a)) := by
  refine HasRepresentative.of_hartleyTransform (shift a f.toL2) ?_
    ((shift_ae ..).trans (aeShift _ f.toL2_ae))
  rw [intertwine, hartley_toL2, lift_hartleyTransform]

theorem translate_eq : translate (E := E) (w := w) a = liftCoeff w w (T a) :=
  realizing_physical _ (lift_phys a)

end Shift

section
open Shift
variable [FiniteDimensional ℝ E]

theorem translate_ae (a : R3) (f : HartleySpace w E) :
    (translate a f : R3 → E) =ᵐ[volume] fun x => f (x + a) := by
  rw [translate_eq]
  exact lift_phys a f

theorem HasHartleyTransform.translate {f : HartleySpace w E}
    {φ} (hf : HasHartleyTransform f φ) (a : R3) :
    HasHartleyTransform (translate a f) (hartTranslate a φ) := by
  rw [HasHartleyTransform, translate_eq, lift_hartleyTransform]
  exact T_ae a hf.ae

theorem continuous_translate : Continuous fun p : R3 × HartleySpace w E => translate p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => tendsto_coeff_iff.mp ?_
  simp only [translate_eq, liftCoeff_coeff]
  exact T_tendsto _ continuous_fst.continuousAt
    (tendsto_coeff_iff.mpr continuous_snd.continuousAt)

theorem translate_apply (hw : 2 ≤ w.order) (a) (f : HartleySpace w E) (x) :
    translate a f x = f (x + a) :=
  congrFun (coe_eq ((f.continuous hw).comp (continuous_id.add continuous_const))
    (translate_ae a f)) x

end

theorem HasRepresentative.translate [FiniteDimensional ℝ E] {f : HartleySpace w E} {φ}
    (hf : HasRepresentative f φ) (a : R3) : HasRepresentative (translate a f) (fun x => φ (x + a)) :=
  (translate_ae a f).trans (aeShift a hf.ae)

/-! ## Weight ratios -/

/-- Angular frequency radius. -/
def angularFrequency (x : R3) : ℝ := 2 * π * ‖x‖

@[fun_prop] theorem continuous_angularFrequency :
    Continuous angularFrequency := by unfold angularFrequency; fun_prop

theorem angularFrequency_nn (x : R3) :
    0 ≤ angularFrequency x := by unfold angularFrequency; positivity

@[simp] theorem angularFrequency_neg (x : R3) : angularFrequency (-x) =
    angularFrequency x := by unfold angularFrequency; rw [norm_neg]

theorem angularFrequency_smul {s : ℝ} (hs : 0 ≤ s) (x : R3) :
    angularFrequency (s • x) = s * angularFrequency x := by
  unfold angularFrequency
  rw [norm_smul, Real.norm_of_nonneg hs, mul_left_comm]

theorem angularFrequency_add (x y : R3) : angularFrequency
    (x + y) ≤ angularFrequency x + angularFrequency y := by
  rw [angularFrequency, angularFrequency, angularFrequency, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)

/-- Exponential part, dropping all polynomial order. -/
def expPart (w : Weight) : Weight := { w with order := 0 }

theorem expPart_apply (w : Weight) (x : R3) :
    expPart w x = Real.exp (w.rho * (angularFrequency x) ^ w.sigma) := by
  simp [expPart, Weight.val, angularFrequency]

theorem weight_eq (w : Weight) (x : R3) :
    w x = Weight.polynomial w.order x * expPart w x := by
  rw [Weight.polynomial_apply, expPart_apply]
  rfl

theorem expPart_up (w : Weight) : (expPart w).up w.order = w := by
  simp [Weight.up, expPart]

theorem expPart_le (w : Weight) : expPart w ≤ w := by
  simpa only [expPart_up] using (expPart w).le_up w.order

theorem expPart_add (w : Weight) (x y : R3) :
    expPart w (x + y) ≤ expPart w x * expPart w y := by
  rw [expPart_apply, expPart_apply, expPart_apply, ← Real.exp_add,
    Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (angularFrequency_nn _) (angularFrequency_add x y) w.sigma_pos.le).trans
    (Real.rpow_add_le_add_rpow (angularFrequency_nn _)
      (angularFrequency_nn _) w.sigma_pos.le w.sigma_le_one)) w.rho_nonneg

theorem polynomial_eq (k : ℕ) (x : R3) :
    Weight.polynomial k x = Real.sqrt (1 + angularFrequency x ^ 2) ^ k := Weight.polynomial_apply ..

theorem polynomial_ratio {x y : R3} {C : ℝ} (hC : 1 ≤ C)
    (h : angularFrequency x ≤ C * angularFrequency y) (k : ℕ) :
    Weight.polynomial k x ≤ C ^ k * Weight.polynomial k y := by
  rw [polynomial_eq, polynomial_eq, ← mul_pow]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (zero_le_one.trans hC) (Real.sqrt_nonneg _), ?_⟩) _
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one, ← mul_pow]
  exact add_le_add (one_le_pow₀ hC) (pow_le_pow_left₀ (angularFrequency_nn _) h _)

/-- Charge all polynomial cost to the higher frequency (used for tame products). -/
theorem weight_add_tame (w : Weight) {x y : R3} (h : angularFrequency y ≤ angularFrequency x) :
    w (x + y) ≤ 2 ^ w.order * (w x * expPart w y) := by
  have hr : angularFrequency (x + y) ≤ 2 * angularFrequency x :=
    (angularFrequency_add ..).trans <| by rw [two_mul]; exact add_le_add le_rfl h
  rw [weight_eq w (x + y), weight_eq w x, mul_assoc _ (expPart w x), ← mul_assoc]
  exact mul_le_mul (polynomial_ratio (by norm_num) hr _) (expPart_add ..) (Weight.pos ..).le
    (mul_nonneg (by positivity) (Weight.pos ..).le)

theorem weight_add_le (w : Weight) (x y : R3) {C : ℝ}
    (h : w x * expPart w y ≤ C) (h' : expPart w x * w y ≤ C) :
    w (x + y) ≤ 2 ^ w.order * C := by
  rcases le_total (angularFrequency y) (angularFrequency x) with e | e
  · exact (weight_add_tame w e).trans (mul_le_mul_of_nonneg_left h (by positivity))
  · rw [add_comm]
    rw [mul_comm] at h'
    exact (weight_add_tame w e).trans (mul_le_mul_of_nonneg_left h' (by positivity))

theorem weight_add (w : Weight) (x y : R3) :
    w (x + y) ≤ 2 ^ w.order * (w x * w y) :=
  weight_add_le w x y
    (mul_le_mul_of_nonneg_left (Weight.le_def.mp (expPart_le w) y) (w.pos x).le)
    (mul_le_mul_of_nonneg_right (Weight.le_def.mp (expPart_le w) x) (w.pos y).le)

/-- Pullback on the frequency side, given L² pullback by the same map. -/
def pull (w : Weight) (g : R3 → R3) (P : SpatialL2 E →L[ℝ] SpatialL2 E) :
    HartleySpace w E →L[ℝ] HartleySpace w E :=
  liftCoeff w w (scalarL2 (fun x => w x / w (g x)) ∘L P)

theorem ratio_bound {g : R3 → R3} (hg : Continuous g) {C : ℝ}
    (h : ∀ x, w x ≤ C * w (g x)) : CBound (fun x => w x / w (g x)) C := by
  refine ⟨w.continuous.div (w.continuous.comp hg) (fun x => (w.pos _).ne'), fun x => ?_⟩
  rw [abs_of_pos (div_pos (w.pos _) (w.pos _)), div_le_iff₀ (w.pos _)]
  exact h x

theorem hartleyTransform_pull {g : R3 → R3} {P : SpatialL2 E →L[ℝ] SpatialL2 E} {C : ℝ}
    (hg : Measure.QuasiMeasurePreserving g volume volume)
    (hb : CBound (fun x => w x / w (g x)) C)
    (hP : ∀ u, (P u : R3 → E) =ᵐ[volume] fun x => u (g x)) (f : HartleySpace w E) :
    (pull w g P f).hartleyTransform = P f.hartleyTransform := by
  refine Lp.ext (EventuallyEq.trans ?_ (hP _).symm)
  apply hart_iff_coeff.mpr
  rw [pull, liftCoeff_coeff, ContinuousLinearMap.comp_apply]
  refine (hb.ae _).trans ?_
  filter_upwards [hP f.coeff, hg.ae (coeff_ae f)] with x e e'
  rw [e, e', smul_smul, div_mul_cancel₀ _ (w.pos _).ne']

/-! ## Cosine modulation -/

namespace Modulation

variable (a : R3)

theorem ratio :
    CBound (fun x => w x / w (x + a)) (2 ^ w.order * w a) := by
  refine ratio_bound (continuous_id.add continuous_const) (fun x => ?_)
  have := weight_add w (-a) (x + a)
  rwa [add_comm x a, neg_add_cancel_left, w.neg, ← mul_assoc, add_comm a x] at this

/-- Translate on the frequency side. -/
def T : HartleySpace w E →L[ℝ] HartleySpace w E :=
  pull w (· + a) (shift a)

theorem hartleyTransform_T (f : HartleySpace w E) :
    (T a f).hartleyTransform = shift a f.hartleyTransform :=
  hartleyTransform_pull (measurePreserving_add_right volume a).quasiMeasurePreserving
    (ratio a) (shift_ae a) _

variable [FiniteDimensional ℝ E]

theorem phys_T (f : HartleySpace w E) : HasRepresentative (T a f) (hartTranslate a f) := by
  have h : (T a f).toL2 = Shift.T a f.toL2 :=
    (congrArg hartley (hartleyTransform_T ..)).trans (Shift.intertwine ..)
  apply HasRepresentative.of_toL2
  rw [h]
  exact Shift.T_ae a f.toL2_ae

theorem phys (f : HartleySpace w E) :
    HasRepresentative ((2 : ℝ)⁻¹ • (T a f + T (-a) f))
      (fun x => Real.cos (2 * π * ⟪a, x⟫) • f x) := by
  refine (((phys_T a f).add (phys_T (-a) f)).smul _).congr fun x => ?_
  rw [hartTranslate, hartTranslate, inner_neg_right, mul_neg, Real.cos_neg, Real.sin_neg,
    neg_smul, sub_neg_eq_add, sub_add_add_cancel, real_inner_comm, ← two_smul ℝ,
    inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem mod_eq (f : HartleySpace w E) : modCos a f = (2 : ℝ)⁻¹ • (T a f + T (-a) f) := by
  have h : modCos a = (2 : ℝ)⁻¹ • (T (E := E) (w := w) a + T (-a)) :=
    realizing_physical _ (fun f => phys a f)
  rw [h]
  rfl

omit [FiniteDimensional ℝ E] in
theorem has_T (f : HartleySpace w E) : HasHartleyTransform (T a f)
    (fun x => f.hartleyTransform (x + a)) := by
  rw [HasHartleyTransform, hartleyTransform_T]
  exact shift_ae ..

end Modulation

section
open Modulation
variable [FiniteDimensional ℝ E]

theorem modCos_ae (a : R3) (f : HartleySpace w E) :
    (modCos a f : R3 → E) =ᵐ[volume] fun x => Real.cos (2 * π * ⟪a, x⟫) • f x := by
  rw [mod_eq]
  exact phys a f

theorem HasHartleyTransform.modCos {f : HartleySpace w E}
    {φ} (hf : HasHartleyTransform f φ) (a : R3) :
    HasHartleyTransform (modCos a f) (fun ξ => (2 : ℝ)⁻¹ • (φ (ξ + a) + φ (ξ - a))) := by
  rw [mod_eq]
  have h (b : R3) : HasHartleyTransform (T b f) (fun ξ => φ (ξ + b)) :=
    (has_T b f).congr_ae (aeShift b hf.ae)
  simp only [sub_eq_add_neg]
  exact ((h a).add (h (-a))).smul _

theorem modCos_apply (hw : 2 ≤ w.order) (a) (f : HartleySpace w E) (x) :
    modCos a f x = Real.cos (2 * π * ⟪a, x⟫) • f x := by
  refine congrFun (coe_eq ?_ (modCos_ae a f)) x
  exact Continuous.smul (by fun_prop) (f.continuous hw)

end

/-! ## Dilation -/

namespace Scale

variable {s : ℝ}

theorem qmp (hs : 0 < s) :
    Measure.QuasiMeasurePreserving (fun x : R3 => s • x) volume volume :=
  Measure.quasiMeasurePreserving_smul volume hs.ne'

theorem integral_scale (hs : 0 < s) (f : R3 → E) :
    ∫ x, f (s • x) = (s ^ 3)⁻¹ • ∫ x, f x := by
  rw [Measure.integral_comp_smul_of_nonneg _ f s (hR := hs.le), finrank_R3]

omit [NormedSpace ℝ E] in
theorem norm_scale (hs : 0 < s) {f g : SpatialL2 E}
    (h : (g : R3 → E) =ᵐ[volume] fun x => f (s • x)) :
    ‖g‖ = (Real.sqrt (s ^ 3))⁻¹ * ‖f‖ := by
  have e : ∫ x, ‖g x‖ ^ 2 = (s ^ 3)⁻¹ * ∫ x, ‖f x‖ ^ 2 :=
    Eq.trans (integral_congr_ae (h.mono fun _ h => congrArg (fun z => ‖z‖ ^ 2) h))
      (integral_scale hs (fun x => ‖f x‖ ^ 2))
  rw [norm_L2, e, Real.sqrt_mul (by positivity), Real.sqrt_inv, norm_L2]

/-- L² dilation for `s > 0`. -/
def D (s : ℝ) : SpatialL2 E →L[ℝ] SpatialL2 E :=
  realizing fun L => ∀ f, (L f : R3 → E) =ᵐ[volume] fun x => f (s • x)

theorem D_ae (hs : 0 < s) : ∀ f : SpatialL2 E,
    (D s f : R3 → E) =ᵐ[volume] fun x => f (s • x) := by
  have hm (f : SpatialL2 E) : MemLp (fun x => f (s • x)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.memLp f).aestronglyMeasurable.comp_quasiMeasurePreserving (qmp hs))).mpr
      ((Lp.memLp f).norm.integrable_sq.comp_smul hs.ne')
  let L : SpatialL2 E →ₗ[ℝ] SpatialL2 E :=
    { toFun f := (hm f).toLp _
      map_add' f g := Eq.trans
        (MemLp.toLp_congr _ _ ((qmp hs).ae (Lp.coeFn_add f g)))
        ((hm f).toLp_add (hm g))
      map_smul' c f := Eq.trans
        (MemLp.toLp_congr _ _ ((qmp hs).ae (Lp.coeFn_smul c f)))
        ((hm f).toLp_const_smul c) }
  exact realizeFrom (D s) rfl
    (L.mkContinuous _ fun f => (norm_scale hs (hm f).coeFn_toLp).le)
    (fun f => (hm f).coeFn_toLp)

theorem D_norm (hs : 0 < s) (f : SpatialL2 E) :
    ‖D s f‖ = (Real.sqrt (s ^ 3))⁻¹ * ‖f‖ :=
  norm_scale hs (D_ae hs f)

variable {t : ι → ℝ}

/-- Prove continuity on test functions by dominated convergence:
nearby dilations are all supported in a common compact `K`. -/
theorem D_compact [l.IsCountablyGenerated] (hs : 0 < s) (ht : Tendsto t l (𝓝 s))
    {f : SpatialL2 E} {g : R3 → E} (hc : Continuous g) (hk : HasCompactSupport g)
    (he : (f : R3 → E) =ᵐ[volume] g) :
    Tendsto (fun i => D (t i) f) l (𝓝 (D s f)) := by
  have hp := ht.eventually (lt_mem_nhds hs)
  have ha (r : ℝ) (hr : 0 < r) : (D r f : R3 → E) =ᵐ[volume] fun x => g (r • x) :=
    (D_ae hr _).trans ((qmp hr).ae he)
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous hc
  obtain ⟨I, hI, hi⟩ := exists_compact_mem_nhds s⁻¹
  let K := (fun p => p.1 • p.2) '' (I ×ˢ tsupport g)
  have hK : IsCompact K := (hI.prod hk.isCompact).image (continuous_fst.smul continuous_snd)
  refine tendsto_L2 (fun i x => g (t i • x)) _ (hp.mono fun i => ha (t i))
    (memLp_indicator_const 2 hK.measurableSet C (.inr hK.measure_lt_top.ne)) ?_ ?_
  · filter_upwards [hp, (ht.inv₀ hs.ne') hi] with i hp hi
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      exact hC _
    have : g (t i • x) = 0 := by
      by_contra hn
      exact hx ⟨(_, _), ⟨hi, subset_tsupport _ hn⟩, inv_smul_smul₀ hp.ne' x⟩
    rw [Set.indicator_of_notMem hx, this, norm_zero]
  · filter_upwards [ha s hs] with x e
    rw [e]
    exact (hc.tendsto _).comp (ht.smul tendsto_const_nhds)

theorem D_tendsto [l.IsCountablyGenerated] (hs : 0 < s) (ht : Tendsto t l (𝓝 s))
    {f : ι → SpatialL2 E} {g} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => D (t i) (f i)) l (𝓝 (D s g)) := by
  obtain ⟨C, hb⟩ := (((ht.pow 3).sqrt.inv₀ (by positivity)).isBoundedUnder_le).eventually_le
  refine tendsto_clm_dense C ?_ (Lp.dense_hasCompactSupport_contDiff (by simp)) ?_ hf
  · filter_upwards [ht.eventually (lt_mem_nhds hs), hb] with i hp hi
    intro u
    rw [D_norm hp]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  · rintro u ⟨_, he, hk, hc⟩
    exact D_compact hs ht hc.continuous hk he

theorem integral_D (hs : 0 < s) (f : SpatialL2 E) (ξ : R3) :
    hartleyIntegral (D s f) ξ = (s ^ 3)⁻¹ • hartleyIntegral f (s⁻¹ • ξ) := by
  rw [hartleyIntegral, hartleyIntegral, ← integral_scale hs]
  refine integral_congr_ae ?_
  filter_upwards [D_ae hs f] with x e
  rw [e, cas, cas, real_inner_smul_left, real_inner_smul_right,
    inv_mul_cancel_left₀ hs.ne']

theorem intertwine [FiniteDimensional ℝ E] (hs : 0 < s) (f : SpatialL2 E) :
    hartley (D s f) = (s ^ 3)⁻¹ • D s⁻¹ (hartley f) := by
  induction f using L2_induction with
  | hc =>
    exact isClosed_eq (hartley.continuous.comp (D s).continuous)
      (((D s⁻¹).continuous.comp hartley.continuous).const_smul (s ^ 3)⁻¹)
  | h f hf =>
    have hi : Integrable (D s f) :=
      (hf.comp_smul hs.ne').congr (D_ae hs f).symm
    have hs' := inv_pos.mpr hs
    refine Lp.ext ((hartley_ae hi).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul ..).symm))
    filter_upwards [D_ae hs' (hartley f), (qmp hs').ae (hartley_ae hf)] with ξ e e'
    rw [Pi.smul_apply, e, e', integral_D hs]

variable {k : ℕ}

def ratio (k : ℕ) (s : ℝ) (ξ : R3) :=
  Weight.polynomial k ξ / Weight.polynomial k (s⁻¹ • ξ)

theorem ratio_cb (hs : 0 < s) (k : ℕ) : CBound (ratio k s) ((max 1 s) ^ k) := by
  unfold ratio
  refine ratio_bound (g := fun x => s⁻¹ • x) (continuous_id'.const_smul s⁻¹) (fun x => ?_)
  refine polynomial_ratio (le_max_left _ _) ?_ _
  have e : s * angularFrequency (s⁻¹ • x) =
    angularFrequency x := by rw [← angularFrequency_smul hs.le, smul_inv_smul₀ hs.ne']
  exact e.symm.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (angularFrequency_nn _))

/-- Dilation constructed by its frequency-side action. -/
def T (s : ℝ) : Sobolev k E →L[ℝ] Sobolev k E :=
  (s ^ 3)⁻¹ • pull _ (fun ξ => s⁻¹ • ξ) (D s⁻¹)

theorem T_coeff (s : ℝ) (f : Sobolev k E) :
    (T s f).coeff = (s ^ 3)⁻¹ • scalarL2 (ratio k s) (D s⁻¹ f.coeff) :=
  coeff_smul _ (pull (Weight.polynomial k) (fun ξ => s⁻¹ • ξ) (D s⁻¹) f)

theorem T_hartleyTransform (hs : 0 < s) (f : Sobolev k E) :
    (T s f).hartleyTransform = (s ^ 3)⁻¹ • D s⁻¹ f.hartleyTransform := by
  have hp := inv_pos.mpr hs
  rw [T, _root_.smul_apply, map_smul,
    hartleyTransform_pull (qmp hp) (ratio_cb hs k) (D_ae hp)]

theorem T_norm (hs : 0 < s) (f : Sobolev k E) :
    ‖T s f‖ ≤ ((max 1 s) ^ k * (Real.sqrt (s ^ 3))⁻¹) * ‖f‖ := by
  rw [← norm_coeff, T_coeff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((ratio_cb hs k).norm _) (by positivity)).trans ?_
  rw [D_norm (inv_pos.mpr hs), norm_coeff, inv_pow, Real.sqrt_inv, inv_inv,
    mul_left_comm, ← mul_assoc (s ^ 3)⁻¹, ← mul_assoc]
  have e : (s ^ 3)⁻¹ * Real.sqrt (s ^ 3) = (Real.sqrt (s ^ 3))⁻¹ := by
    field_simp
    exact Real.sq_sqrt (by positivity)
  rw [e]

theorem T_tendsto [l.IsCountablyGenerated] (hs : 0 < s) (ht : Tendsto t l (𝓝 s))
    {f : ι → Sobolev k E} {g} (hf : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => T (t i) (f i)) l (𝓝 (T s g)) := by
  obtain ⟨C, hC⟩ := exists_gt ((max 1 s) ^ k)
  have hb : ∀ᶠ i in l, CBound (ratio k (t i)) C := by
    filter_upwards [ht.eventually (lt_mem_nhds hs),
      ((tendsto_const_nhds.max ht).pow k).eventually (gt_mem_nhds hC)] with i hi hb
    exact (ratio_cb hi k).mono hb.le
  have hinv := ht.inv₀ hs.ne'
  apply tendsto_coeff_iff.mp
  simp only [T_coeff]
  refine ((ht.pow 3).inv₀ (by positivity)).smul
    (((ratio_cb hs k).mono hC.le).tendsto hb ?_
      (D_tendsto (inv_pos.mpr hs) hinv (tendsto_coeff_iff.mpr hf)))
  intro ξ
  exact tendsto_const_nhds.div
    (((Weight.polynomial k).continuous.tendsto _).comp (hinv.smul tendsto_const_nhds))
    (Weight.pos _ _).ne'

variable [FiniteDimensional ℝ E]

theorem T_phys (hs : 0 < s) (f : Sobolev k E) :
    HasRepresentative (T s f) (fun x => f (s • x)) := by
  refine HasRepresentative.of_hartleyTransform (D s f.toL2) ?_
    ((D_ae hs _).trans ((qmp hs).ae f.toL2_ae))
  rw [intertwine hs, hartley_toL2, T_hartleyTransform hs]

theorem dilate_eq (hs : 0 < s) : dilate (k := k) (E := E) s = T s :=
  realizing_physical _ (T_phys hs)

end Scale

section
open Scale
variable [FiniteDimensional ℝ E]

variable {k : ℕ} {s : ℝ}

theorem dilate_ae (hs : 0 < s) (f : Sobolev k E) :
    (dilate s f : R3 → E) =ᵐ[volume] fun x => f (s • x) := by
  rw [dilate_eq hs]
  exact T_phys hs f

theorem HasHartleyTransform.dilate {f : Sobolev k E} {φ} (hf : HasHartleyTransform f φ) (hs : 0 < s) :
    HasHartleyTransform (dilate s f) (fun ξ => (s ^ 3)⁻¹ • φ (s⁻¹ • ξ)) := by
  have hs' := inv_pos.mpr hs
  rw [HasHartleyTransform, dilate_eq hs, T_hartleyTransform hs]
  exact (Lp.coeFn_smul ..).trans (((D_ae hs' _).trans ((qmp hs').ae hf.ae)).const_smul _)

theorem norm_dilate_le (hs : 0 < s) (f : Sobolev k E) :
    ‖dilate s f‖ ≤ ((max 1 s) ^ k * (Real.sqrt (s ^ 3))⁻¹) * ‖f‖ := by
  rw [dilate_eq hs]
  exact T_norm hs f

theorem continuousOn_dilate :
    ContinuousOn (fun p : ℝ × Sobolev k E => dilate p.1 p.2) {p | 0 < p.1} := by
  have h : ContinuousOn (fun p : ℝ × Sobolev k E => T p.1 p.2) {p | 0 < p.1} :=
    fun _ hp => T_tendsto hp continuous_fst.continuousWithinAt continuous_snd.continuousWithinAt
  exact h.congr (fun p hp => by rw [dilate_eq hp])

theorem dilate_apply {k : ℕ} (hk : 2 ≤ k) {s} (hs : 0 < s)
    (f : Sobolev k E) (x) : dilate s f x = f (s • x) := by
  refine congrFun (coe_eq ?_ (dilate_ae hs f)) x
  exact (f.continuous hk).comp (show Continuous (fun x : R3 => s • x) by fun_prop)

end

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
