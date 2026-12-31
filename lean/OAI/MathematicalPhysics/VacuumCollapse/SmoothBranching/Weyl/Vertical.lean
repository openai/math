module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Algebra
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Topology

/-!
# Vertical Fourier transform and band-limited profiles

Partial transform `vertHat` in the longitudinal variable, as a continuous
linear map from the profile space (Schwartz). We work with real profiles and
Hermitian transforms. For continuity, differentiate once under the integral
and check the intertwining of the six Weyl generators; all seminorm estimates
then follow inductively. Invert by ordinary one-dimensional Fourier inversion.

`mom_of_band` and `WOp.tsupport_vertHat_act` support the band-limited playback
construction: all moments are available when the transform is compactly
supported away from vertical frequency zero; localized Weyl words preserve
this property and don't enlarge transform support.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
public section
noncomputable section

open SchwartzMap Filter Topology MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed NNReal Fast

variable {E : Type} [NormedAddCommGroup E]

/-!
### An estimate by intertwining

A family of functions with output weights and derivatives realizable by
transformations of the input.
-/

section

variable [NormedSpace ℝ E]
variable {A : Type} [TopologicalSpace A] [Zero A]

private def injectDir (i : Fin 3) : E →L[ℝ] V 3 →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ (V 3) E (ContinuousLinearMap.proj i)

private theorem sum_dirs (D : V 3 →L[ℝ] E) :
    D = ∑ i, injectDir i (D (Pi.single i 1)) := by
  apply ContinuousLinearMap.ext
  intro v
  have eqv : ∑ i, v i • (Pi.single i 1 : V 3) = v := by
    ext
    simp [Pi.single_apply]
  conv_lhs => rw [← eqv, map_sum]
  simp [injectDir]

private theorem intertwine (q : A → V 3 → E)
    (h0 : ∃ c : A → ℝ, Tendsto c (𝓝 0) (𝓝 0) ∧ ∀ a x, ‖q a x‖ ≤ c a)
    (hw : ∀ i : Fin 3, ∃ b : A → A, Tendsto b (𝓝 0) (𝓝 0) ∧
      ∀ a x, x i • q a x = q (b a) x)
    (hd : ∀ a, Differentiable ℝ (q a))
    (hf : ∀ i : Fin 3, ∃ b : A → A, Tendsto b (𝓝 0) (𝓝 0) ∧
      ∀ a x, fderiv ℝ (q a) x (Pi.single i 1) = q (b a) x) :
    (∀ a, ContDiff ℝ ∞ (q a)) ∧
    ∀ k n : ℕ, ∃ c : A → ℝ, Tendsto c (𝓝 0) (𝓝 0) ∧
      ∀ a x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (q a) x‖ ≤ c a := by
  choose d hd0 he using hf
  have hq (a : A) : fderiv ℝ (q a) = fun x => ∑ i, (injectDir i ∘ q (d i a)) x := by
    funext x
    exact (sum_dirs _).trans (by simp only [he, Function.comp_apply])
  have hc (n : ℕ) (a : A) : ContDiff ℝ n (q a) := by
    induction n generalizing a with
    | zero => simpa [contDiff_zero] using (hd a).continuous
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, hq]
      exact ⟨hd _, by simp, ContDiff.sum fun i _ => (injectDir i).contDiff.comp (ih _)⟩
  refine ⟨fun a => contDiff_infty.mpr fun n => hc n a, fun k n => ?_⟩
  induction n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      choose b hb he using hw
      obtain ⟨c,hc,h⟩ := ih
      refine ⟨fun a => ∑ i, c (b i a), ?_, fun a x => ?_⟩
      · simpa [Function.comp_def] using tendsto_finsetSum Finset.univ (fun i _ => hc.comp (hb i))
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (fun i => ‖x i‖₊)
      have hx : ‖x‖ = ‖x i‖ := congrArg ((↑) : NNReal → ℝ) hi
      rw [pow_succ, mul_assoc]
      conv_lhs => rhs; rw [hx, ← norm_smul, he]
      exact (h _ _).trans (Finset.single_le_sum (f := fun j => c (b j a))
        (fun j _ => le_trans (by positivity) (h (b j a) x)) (Finset.mem_univ i))
  | succ n ih =>
    obtain ⟨c,hc0,h⟩ := ih
    refine ⟨fun a => ∑ i, ‖injectDir (E := E) i‖ * c (d i a), ?_, fun a x => ?_⟩
    · simpa [Function.comp_def] using tendsto_finsetSum Finset.univ
        (fun i _ => (hc0.comp (hd0 i)).const_mul ‖injectDir (E := E) i‖)
    rw [← norm_iteratedFDeriv_fderiv, hq,
      iteratedFDeriv_fun_sum_apply (fun i _ => ((injectDir i).contDiff.comp (hc n _)).contDiffAt)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left
      ((injectDir i).norm_iteratedFDeriv_comp_left (hc n _).contDiffAt le_rfl) (by positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)

end

private theorem lift_diff [NormedSpace ℝ E]
    (F : V 3 → ℝ → E) (D : Fin 3 → V 3 → ℝ → E)
    (hd : ∀ t, Differentiable ℝ (F · t))
    (hi : ∀ x, Integrable (F x))
    (hD : ∀ i x, Integrable (D i x))
    (hb : ∀ i, ∃ b : ℝ → ℝ, Integrable b ∧ ∀ x t, ‖D i x t‖ ≤ b t)
    (he : ∀ i x t, fderiv ℝ (F · t) x (Pi.single i 1) = D i x t)
    (x : V 3) :
    DifferentiableAt ℝ (fun y => ∫ t, F y t) x ∧
    ∀ i, fderiv ℝ (fun y => ∫ t, F y t) x (Pi.single i 1) = ∫ t, D i x t := by
  let F' y t := fderiv ℝ (F · t) y
  have e (y : V 3) : F' y = fun t => ∑ i, injectDir i (D i y t) :=
    funext fun t => (sum_dirs _).trans (by simp only [F', he])
  have hi' : Integrable (F' x) := by
    rw [e]
    exact integrable_finsetSum (f := fun i t => injectDir i (D i x t)) _ (fun i _ => (injectDir i).integrable_comp (hD i x))
  choose b hb h using hb
  have ht : HasFDerivAt (fun y => ∫ t, F y t) (∫ t, F' x t) x := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
      (.of_forall fun y => (hi y).aestronglyMeasurable) (hi x) hi'.aestronglyMeasurable
      _ (integrable_finsetSum (f := fun i t => ‖injectDir (E := E) i‖ * b i t) Finset.univ
        (fun i _ => (hb i).const_mul ‖injectDir (E := E) i‖))
      (.of_forall fun t y _ => (hd t y).hasFDerivAt)
    apply Eventually.of_forall
    intro t y _
    rw [e]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
      ((injectDir i).le_opNorm _).trans (mul_le_mul_of_nonneg_left (h i y t) (norm_nonneg _)))
  refine ⟨ht.differentiableAt, fun i => ?_⟩
  rw [ht.fderiv, ContinuousLinearMap.integral_apply hi']
  simp only [F', he]

/-- Replace longitudinal (zeroth) coordinate. -/
@[expose] def putV (x : V 3) (t : ℝ) : V 3 :=
  x + (t - x 0) • Pi.single 0 1

@[simp] theorem putV_zero (x t) : putV x t 0 = t := by simp [putV]

@[simp] theorem putV_ne (x t) {i : Fin 3} (hi : i ≠ 0) : putV x t i = x i := by
  simp [putV, hi]

@[simp] theorem putV_self (x) : putV x (x 0) = x := by simp [putV]

@[simp] theorem putV_putV (x t u) : putV (putV x t) u = putV x u := by
  ext i
  by_cases h : i = 0 <;> simp [h]

theorem putV_hasDerivAt (x t) :
    HasDerivAt (putV x) (Pi.single 0 1) t := by
  simpa only [one_smul] using! (((hasDerivAt_id' t).sub_const (x 0)).smul_const
    (Pi.single 0 1 : V 3)).const_add x

local notation "I" => Complex.I
local notation "π" => Real.pi
local notation "sNorm" => SchwartzMap.seminorm ℝ

section
variable [NormedSpace ℝ E] (f : 𝓢(V 3,E)) (x : V 3)
private theorem putV_bound (t : ℝ) :
    ‖f (putV x t)‖ ≤ (sNorm 0 0 f + sNorm 2 0 f) * (1 + t^2)⁻¹ := by
  have hv : |t| ≤ ‖putV x t‖ := by
    simpa using norm_le_pi_norm (putV x t) 0
  have hsq : t^2 ≤ ‖putV x t‖^2 :=
    sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [← div_eq_mul_inv, le_div_iff₀' (by positivity), add_mul, one_mul]
  apply add_le_add (norm_le_seminorm ℝ f _)
  apply (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans
  simpa using le_seminorm ℝ 2 0 f (putV x t)

theorem putV_integrable : Integrable (fun t => f (putV x t)) :=
  (integrable_inv_one_add_sq.const_mul _).mono'
    ((f.continuous.comp (continuous_iff_continuousAt.mpr
      fun t => (putV_hasDerivAt x t).continuousAt)).aestronglyMeasurable)
    (.of_forall (putV_bound f x))

end

section

variable [NormedSpace ℂ E]

/-- Fourier integrand, with arbitrary phase coefficient `a`. -/
private def K (a : ℝ) (f : 𝓢(V 3,E)) (x : V 3) (t : ℝ) : E :=
  Complex.exp (↑(a * t * x 0) * I) • f (putV x t)

private def Q (a : ℝ) (f : 𝓢(V 3,E)) (x : V 3) : E :=
  ∫ t, K a f x t

variable (a : ℝ) (f : 𝓢(V 3,E)) (x : V 3)

private theorem K_norm (t) : ‖K a f x t‖ = ‖f (putV x t)‖ := by
  rw [K, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem K_bound (t) :
    ‖K a f x t‖ ≤ (sNorm 0 0 f + sNorm 2 0 f) * (1 + t^2)⁻¹ := by
  rw [K_norm]
  exact putV_bound f x t

private theorem K_int : Integrable (K a f x) := by
  have hc : Continuous (K a f x) := by
    have hf := f.continuous
    unfold K putV
    fun_prop
  exact (integrable_inv_one_add_sq.const_mul _).mono'
    hc.aestronglyMeasurable (.of_forall (K_bound a f x))

private theorem Q_eq_fourier :
    Q a f x = FourierTransform.fourier (fun t => f (putV x t)) (-(a*x 0)/(2*π)) := by
  rw [Q, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun t => ?_)
  have he : -2 * π * inner ℝ t (-(a*x 0)/(2*π)) = a*t*x 0 := by
    rw [Real.inner_apply]
    field_simp
  simp only [K, he]

private theorem K_diff (t : ℝ) : Differentiable ℝ (fun x => K a f x t) := by
  have hf := f.differentiable
  unfold K putV
  fun_prop

private theorem K_direction (i : Fin 3) (t) :
    fderiv ℝ (fun x => K a f x t) x (Pi.single i 1) =
      Complex.exp (↑(a * t * x 0) * I) •
        (if i = 0 then ((a:ℂ)*I) • (t • f (putV x t))
         else fderiv ℝ f (putV x t) (Pi.single i 1)) := by
  let r (s : ℝ) := x + s • (Pi.single i 1 : V 3)
  have hr : HasDerivAt r (Pi.single i 1) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const
      (Pi.single i 1 : V 3)).const_add x
  have h := ((K_diff a f t (r 0)).hasFDerivAt.comp_hasDerivAt 0 hr)
  rw [show r 0 = x by simp [r]] at h
  apply h.unique
  simp only [Function.comp_def, K]
  split
  next hi =>
    subst i
    have e (s : ℝ) : putV (r s) t = putV x t := by
      ext j
      by_cases hj : j = 0 <;> simp [hj, r]
    simp_rw [e, show ∀ s, r s 0 = x 0 + s by simp [r]]
    have h0 := ((((hasDerivAt_id' (0:ℝ)).const_add (x 0)).const_mul
      (a*t)).ofReal_comp.mul_const I).cexp.smul_const (f (putV x t))
    rw [← Complex.coe_smul (E := E) t]
    simpa [-Complex.coe_smul, smul_smul, mul_assoc, mul_comm, mul_left_comm] using h0
  next hi =>
    have e (s : ℝ) : putV (r s) t = putV x t + s • (Pi.single i 1 : V 3) := by
      ext j
      by_cases hj : j = 0
      · simp [hj, Ne.symm hi]
      · simp [hj, r]
    simp_rw [e, show ∀ s, r s 0 = x 0 by simp [r, Ne.symm hi]]
    apply HasDerivAt.const_smul
    simpa [Function.comp_def] using (f.hasFDerivAt _).comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const (Pi.single i 1 : V 3)).const_add (putV x t))

private def dualD (a : ℝ) (i : Fin 3) : 𝓢(V 3,E) →L[ℝ] 𝓢(V 3,E) :=
  if i = 0 then ((a:ℂ)*I) • X1 0 else D1 i

private theorem Q_diff :
    DifferentiableAt ℝ (Q a f) x ∧
    ∀ i : Fin 3, fderiv ℝ (Q a f) x (Pi.single i 1) = Q a (dualD a i f) x := by
  refine lift_diff (K a f) (fun i => K a (dualD a i f)) (K_diff a f)
    (K_int a _) (fun i => K_int a _) (fun i => ⟨_,
      integrable_inv_one_add_sq.const_mul _, K_bound a _⟩) ?_ x
  intro i y t
  rw [K_direction, K, dualD]
  by_cases h : i = 0 <;> simp [h, D1_apply]

private theorem Q_smul (c : ℂ) :
    Q a (c • f) x = c • Q a f x := by
  unfold Q
  rw [← integral_smul]
  exact integral_congr_ae (.of_forall fun _ => smul_comm ..)

private theorem Q_X {i} (hi : i ≠ 0) :
    Q a (X1 i f) x = x i • Q a f x := by
  unfold Q
  rw [← integral_smul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [K, X1_apply, putV_ne _ _ hi]
  exact smul_comm ..

private theorem Q_D :
    Q a (D1 0 f) x = (-(a:ℂ)*I) • (x 0 • Q a f x) := by
  have h (t) : HasDerivAt (fun t => f (putV x t)) (D1 0 f (putV x t)) t := by
    rw [D1_apply]
    exact (f.hasFDerivAt _).comp_hasDerivAt t (putV_hasDerivAt x t)
  have he := funext fun t => (h t).deriv
  rw [Q_eq_fourier, Q_eq_fourier, ← he,
      Real.fourier_deriv (putV_integrable f x) (fun t => (h t).differentiableAt)
        (by rw [he]; exact putV_integrable ..)]
  rw [← Complex.coe_smul (x 0), smul_smul]
  push_cast
  field_simp

private theorem Q_exists (ha : a ≠ 0) :
    ∃ T : 𝓢(V 3,E) →L[ℝ] 𝓢(V 3,E), ∀ f, ⇑(T f) = Q a f := by
  obtain ⟨hs,hb⟩ := intertwine (E := E) (Q a) (by
      refine ⟨fun f => (sNorm 0 0 f + sNorm 2 0 f) * ∫ t : ℝ, (1+t^2)⁻¹, ?_, ?_⟩
      · have hn := paper_zero_iff.mp (tendsto_id.mono_right
          (nhds_le_paper 2 (0:𝓢(V 3,E))))
        simpa only [id_eq, add_zero, zero_mul] using ((hn 0 (by decide) 0).add (hn 2 le_rfl 0)).mul_const
          (∫ t : ℝ, (1+t^2)⁻¹)
      · intro f x
        dsimp only
        rw [← integral_const_mul]
        exact norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
          (.of_forall (K_bound a f x))) (by
      intro i
      by_cases hi : i = 0
      · let c := -(a:ℂ)*I
        have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ha))
          Complex.I_ne_zero
        subst i
        refine ⟨fun f => c⁻¹ • D1 0 f, ?_, ?_⟩
        · simpa using (D1 (E:=E) 0).continuous.tendsto 0 |>.const_smul c⁻¹
        · intro f x
          rw [Q_smul, Q_D, inv_smul_smul₀ hc]
      · refine ⟨X1 i, ?_, fun f x => (Q_X a f x hi).symm⟩
        simpa using (X1 (E:=E) i).continuous.tendsto 0)
    (fun f x => (Q_diff a f x).1)
    (fun i => ⟨dualD a i, by simpa using (dualD (E:=E) a i).continuous.tendsto 0,
      fun f x => (Q_diff a f x).2 i⟩)
  let T : 𝓢(V 3,E) →ₗ[ℝ] 𝓢(V 3,E) := {
    toFun := fun f => ⟨Q a f, hs f, fun k n =>
      let ⟨c,_,h⟩ := hb k n
      ⟨c f,h f⟩⟩
    map_add' := by
      intro f g
      apply SchwartzMap.ext
      intro x
      change Q a (f+g) x = Q a f x + Q a g x
      unfold Q
      rw [← integral_add (K_int a f x) (K_int a g x)]
      simp [K, smul_add]
    map_smul' := fun c f => SchwartzMap.ext (fun x => by
      change Q a (c • f) x = c • Q a f x
      simpa using Q_smul a f x c) }
  refine ⟨⟨T, continuous_of_continuousAt_zero T ?_⟩, fun _ => rfl⟩
  rw [ContinuousAt, map_zero, tendsto_schwartz_iff]
  simp only [sub_zero]
  intro k n
  obtain ⟨c,hc,h⟩ := hb k n
  refine squeeze_zero (fun _ => apply_nonneg ..) (fun f => ?_) hc
  exact seminorm_le_bound ℝ k n (T f) (le_trans (by positivity) (h f 0)) (h f)

private def T (a : ℝ) (h : a ≠ 0) : 𝓢(V 3,E) →L[ℝ] 𝓢(V 3,E) :=
  (Q_exists a h).choose

private theorem T_apply (a : ℝ) (h : a ≠ 0) (f : 𝓢(V 3,E)) :
    ⇑(T a h f) = Q a f := (Q_exists a h).choose_spec _

open FourierTransform in
private theorem T_sq [CompleteSpace E] (h : a ≠ 0) :
    |( -(2*π)/a )⁻¹| • T (-a) (neg_ne_zero.mpr h) (T a h f) = f := by
  let c := -(2*π)/a
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) h
  apply SchwartzMap.ext
  intro x
  let g (t : ℝ) := f (putV x t)
  have cont : Continuous g :=
    f.continuous.comp (continuous_iff_continuousAt.mpr fun t => (putV_hasDerivAt x t).continuousAt)
  have hat : 𝓕 g = fun t => T a h f (putV x (c*t)) := by
    funext t
    rw [T_apply, Q_eq_fourier]
    simp only [putV_putV, putV_zero]
    rw [show -(a*(c*t))/(2*π) = t by unfold c; field_simp]
  have i : Integrable (𝓕 g) := hat ▸ (putV_integrable (T a h f) x).comp_mul_left' hc
  have inv := congrFun (cont.fourierInv_fourier_eq (putV_integrable f x) i) (x 0)
  rw [Real.fourierInv_eq', hat, show g (x 0) = f x by simp [g]] at inv

  rw [smul_apply, T_apply, Q, ← Measure.integral_comp_mul_left _ c, ← inv]
  apply integral_congr_ae
  filter_upwards with t
  rw [K, show -a * (c*t) * x 0 = 2*π * inner ℝ t (x 0) by
    rw [Real.inner_apply]; unfold c; field_simp]

private def fstT : 𝓢(V 3,E) →L[ℝ] 𝓢(V 3,E) :=
  T (-1) (by simp)

private def sndT : 𝓢(V 3,E) →L[ℝ] 𝓢(V 3,E) :=
  (1/(2*π)) • T 1 one_ne_zero

private theorem sndT_fstT [CompleteSpace E] : sndT (fstT f) = f := by
  simpa [fstT, sndT, abs_of_pos Real.pi_pos] using T_sq (-1) f (by simp)

private theorem fstT_sndT [CompleteSpace E] : fstT (sndT f) = f := by
  simpa [fstT, sndT, abs_of_pos Real.pi_pos] using T_sq 1 f one_ne_zero

end

/-! ### Real-space transforms -/

variable {n : Type} [Fintype n]

open scoped ComplexConjugate

/-- Complex frequency profiles. -/
abbrev FProfile (n : Type) [Fintype n] := 𝓢(V 3,n → ℂ)

private def incL : (n → ℝ) →L[ℝ] (n → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (.proj i)

private def prL : (n → ℂ) →L[ℝ] (n → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (.proj i)

/-- Fourier transform in coordinate zero, phase $e^{-itξ}$. -/
def vertHat : Profile n →L[ℝ] FProfile n :=
  fstT.comp (postcompCLM incL)

/-- Inverse Fourier synthesis (real part). -/
def vertSyn : FProfile n →L[ℝ] Profile n :=
  (postcompCLM prL).comp sndT

/-- Hermitian symmetry, the reality condition for synthesis. -/
@[expose] def Hermitian (f : FProfile n) : Prop :=
  ∀ x i, f (putV x (-x 0)) i = conj (f x i)

variable (f : Profile n) (g : FProfile n) (x : V 3)

@[simp] theorem vertSyn_vertHat : vertSyn (vertHat f) = f := by
  change postcompCLM _ (sndT (fstT _)) = _
  rw [sndT_fstT]
  rfl

theorem vertHat_injective : Function.Injective (vertHat (n := n)) :=
  Function.LeftInverse.injective vertSyn_vertHat

private theorem vertHat_eq :
    vertHat f x = Q (-1) (postcompCLM incL f) x :=
  congrFun (T_apply ..) x

private theorem Q_apply (a : ℝ) (g : FProfile n) (x i) :
    Q a g x i = ∫ t, Complex.exp (↑(a*t*x 0) * I) * g (putV x t) i :=
  ((ContinuousLinearMap.proj i : (n → ℂ) →L[ℝ] ℂ).integral_comp_comm (K_int a g x)).symm

theorem vertHat_apply :
    vertHat f x = ∫ t : ℝ, Complex.exp (-(x 0 : ℂ)*t*I) •
      (fun i => (f (putV x t) i : ℂ)) := by
  rw [vertHat_eq, Q]
  have e (t : ℝ) : (↑(-1*t*x 0) : ℂ) = -(x 0 : ℂ)*t := by push_cast; ring
  simp_rw [K, e]
  rfl

theorem vertHat_apply_apply (i) :
    vertHat f x i = ∫ t : ℝ, Complex.exp (-(x 0 : ℂ)*t*I) * (f (putV x t) i : ℂ) := by
  rw [vertHat_eq, Q_apply]
  have e (t : ℝ) : (↑(-1*t*x 0) : ℂ) = -(x 0 : ℂ)*t := by push_cast; ring
  simp_rw [e]
  rfl

theorem hermitian_vertHat : Hermitian (vertHat f) := by
  intro x i
  rw [vertHat_apply_apply, vertHat_apply_apply, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [← Complex.exp_conj]

private theorem sndT_apply :
    sndT g x = (1/(2*π)) • Q 1 g x :=
  congrArg ((1/(2*π)) • ·) (congrFun (T_apply 1 one_ne_zero g) x)

theorem vertSyn_apply :
    vertSyn g x = fun i => (1/(2*π)) *
      (∫ t : ℝ, Complex.exp ((x 0 : ℂ)*t*I) * g (putV x t) i).re := by
  funext i
  change (sndT g x i).re = _
  rw [sndT_apply, Pi.smul_apply, Q_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  simp [mul_comm]

theorem vertHat_vertSyn {g : FProfile n} (hg : Hermitian g) :
    vertHat (vertSyn g) = g := by
  have hr : postcompCLM incL (vertSyn g) = sndT g := by
    ext x i : 2
    change ((sndT g x i).re : ℂ) = sndT g x i
    apply Complex.conj_eq_iff_re.mp
    have e (t : ℝ) : g (putV x (-t)) i = conj (g (putV x t) i) := by
      simpa using hg (putV x t) i
    rw [sndT_apply, Pi.smul_apply, Q_apply, Complex.real_smul,
        map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1
    conv_rhs => rw [← integral_neg_eq_self]
    apply integral_congr_ae
    filter_upwards with t
    simp [e, ← Complex.exp_conj]
  change fstT (postcompCLM _ _) = _
  rw [hr, fstT_sndT]

/-! ### Weyl dictionary -/

theorem vertHat_D1_zero :
    vertHat (D1 0 f) = I • X1 0 (vertHat f) := by
  ext y : 1
  rw [smul_apply, X1_apply, vertHat_eq, vertHat_eq, ← D1_post, Q_D]
  simp

theorem vertHat_X1 {i} (hi : i ≠ 0) (f : Profile n) :
    vertHat (X1 i f) = X1 i (vertHat f) := by
  ext y : 1
  rw [X1_apply, vertHat_eq, vertHat_eq, ← X1_post, Q_X _ _ _ hi]

private theorem vertHat_D1_apply (i) :
    D1 i (vertHat f) x = Q (-1) (dualD (-1) i (postcompCLM incL f)) x := by
  rw [D1_apply, funext (vertHat_eq f)]
  exact (Q_diff ..).2 i

theorem vertHat_D1 {i} (hi : i ≠ 0) (f : Profile n) :
    vertHat (D1 i f) = D1 i (vertHat f) := by
  ext y : 1
  rw [vertHat_D1_apply, vertHat_eq, ← D1_post, dualD, ite_eq_right hi]

theorem vertHat_X1_zero :
    vertHat (X1 0 f) = I • D1 0 (vertHat f) := by
  ext y : 1
  rw [smul_apply, vertHat_D1_apply, vertHat_eq, ← X1_post,
    dualD, ite_eq_left rfl, _root_.smul_apply, Q_smul, smul_smul]
  simp

theorem vertHat_Dv_apply (N : ℕ) (f : Profile n) (x) :
    vertHat (Dv N f) x = (I * (x 0 : ℂ))^N • vertHat f x := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.add_comm, Dv_add, Dv_one, vertHat_D1_zero, smul_apply, X1_apply, ih]
      rw [pow_add, pow_one, mul_smul, mul_smul, Complex.coe_smul]

private theorem Q_map {m : Type} [Fintype m]
    (C : (n → ℂ) →L[ℂ] (m → ℂ)) (g : FProfile n) (h : FProfile m)
    (he : ∀ x, h x = C (g x)) :
    Q (-1) h x = C (Q (-1) g x) := by
  rw [Q, Q, ← C.integral_comp_comm (K_int ..)]
  apply integral_congr_ae
  filter_upwards with t
  rw [K, K, map_smul, he]

theorem vertHat_mat_apply {m : Type} [Fintype m] (A : Matrix m n ℝ) (f : Profile n) (x) :
    vertHat (mat A f) x = (A.map Complex.ofReal).mulVec (vertHat f x) := by
  classical
  let C : (n → ℂ) →L[ℂ] (m → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (A.map Complex.ofReal))
  rw [vertHat_eq, vertHat_eq]
  apply Q_map _ C
  intro y
  funext i
  change (↑(∑ j, A i j * f y j) : ℂ) = ∑ j, (A i j : ℂ) * (f y j : ℂ)
  simp

theorem vertInversion (i) :
    (f x i : ℂ) = (1/(2*(π:ℂ))) *
      (∫ t : ℝ, Complex.exp ((x 0 : ℂ)*t*I) * vertHat f (putV x t) i) := by
  calc
    _ = sndT (vertHat f) x i := by
      rw [show sndT (vertHat f) = postcompCLM incL f from sndT_fstT _]
      rfl
    _ = _ := by rw [sndT_apply, Pi.smul_apply, Q_apply, Complex.real_smul]; simp [mul_comm]

theorem vertHat_dilate (a : V 3) (f : Profile n) :
    vertHat (dilate a f) = Real.exp (-a 0) • dilate (putV a (-a 0)) (vertHat f) := by
  ext y : 1
  rw [smul_apply, dilate_apply, vertHat_apply, vertHat_apply,
    show Real.exp (-a 0) = |(Real.exp (a 0))⁻¹| by rw [Real.exp_neg, abs_of_pos (by positivity)],
    ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with t
  have h : putV (dilation (putV a (-a 0)) y) (Real.exp (a 0) * t) =
      dilation a (putV y t) := by
    ext i
    obtain rfl | hi := eq_or_ne i 0
    · simp
    · simp [hi]
  rw [h, dilate_apply, dilation_apply, putV_zero, Real.exp_neg]
  congr 2
  push_cast
  field_simp

/-! ### Moments and band support -/

variable {f x} {N : ℕ}

private lemma pole_ne {x : V 3} (hx : x 0 ≠ 0) (N : ℕ) :
    (I * (x 0 : ℂ)) ^ N ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hx))

theorem mom_of_band (hc : HasCompactSupport (vertHat f))
    (hn : ∀ x ∈ tsupport (vertHat f), x 0 ≠ 0) (N : ℕ) :
    Mom N f := by
  let u := vertHat f
  let b (x : V 3) := ((I * (x 0 : ℂ)) ^ N)⁻¹
  have zero (x : V 3) (hx : x 0 = 0) : (u : V 3 → _) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hn x h hx

  have sm : ContDiff ℝ ∞ (b • ⇑u) := contDiff_iff_contDiffAt.mpr (by
    intro x
    by_cases hx : x 0 = 0
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [zero x hx] with y hy
      rw [Pi.smul_apply', hy, Pi.zero_apply, smul_zero]
    · exact ((show ContDiffAt ℝ ∞ (fun y : V 3 => (I * Complex.ofRealCLM (y 0)) ^ N) x by fun_prop).inv
        (pole_ne hx N)).smul (u.contDiffAt _))
  let v : FProfile n := hc.smul_left.toSchwartzMap sm
  have hv : Hermitian v := by
    intro x i
    change b _ * vertHat f _ i = conj (b x * vertHat f x i)
    rw [hermitian_vertHat]
    simp [b]
  refine ⟨vertSyn v, vertHat_injective ?_⟩
  ext x : 1
  rw [vertHat_Dv_apply, vertHat_vertSyn hv]
  change _ • b x • u x = u x
  unfold b
  by_cases hx : x 0 = 0
  · rw [(zero x hx).eq_of_nhds, Pi.zero_apply, smul_zero, smul_zero]
  · rw [smul_inv_smul₀ (pole_ne hx N)]

theorem Mom.vertHat_primitive (h : Mom N f) (hx : x 0 ≠ 0) :
    vertHat (primitive N f) x = ((I * (x 0 : ℂ)) ^ N)⁻¹ • vertHat f x := by
  conv_rhs => rw [← h.dv_primitive, vertHat_Dv_apply]
  rw [inv_smul_smul₀ (pole_ne hx N)]

theorem Mom.vertHat_zero (h : Mom 1 f) (hx : x 0 = 0) :
    vertHat f x = 0 := by
  rw [← h.dv_primitive, vertHat_Dv_apply]
  simp [hx]

theorem Mom.vertHat_primitive_all (h : Mom (N+1) f) (x) :
    vertHat (primitive N f) x = ((I * (x 0 : ℂ)) ^ N)⁻¹ • vertHat f x := by
  by_cases hx : x 0 = 0
  · rw [h.prim.vertHat_zero hx, (h.mono (by omega)).vertHat_zero hx, smul_zero]
  · exact (h.mono (Nat.le_succ N)).vertHat_primitive hx

theorem Mom.tsupport_vertHat_primitive (h : Mom (N+1) f) :
    tsupport (vertHat (primitive N f)) ⊆ tsupport (vertHat f) := by
  rw [funext h.vertHat_primitive_all]
  exact tsupport_smul_subset_right _ _

section
variable [NormedSpace ℝ E]

private theorem t_D (i) (f : 𝓢(V 3,E)) :
    tsupport (D1 i f) ⊆ tsupport f := by
  apply Set.compl_subset_compl.mp
  intro x h
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp h).fderiv (𝕜 := ℝ)] with y hy
  rw [D1_apply, hy]
  simp

private theorem t_X (i) (f : 𝓢(V 3,E)) :
    tsupport (X1 i f) ⊆ tsupport f := by
  rw [funext (X1_apply i f)]
  exact tsupport_smul_subset_right _ _
end

private theorem t_I (g : FProfile n) :
    tsupport (I • g) ⊆ tsupport g :=
  tsupport_smul_subset_right (fun _ => I) _

theorem tsupport_vertHat_D1 (i) (f : Profile n) :
    tsupport (vertHat (D1 i f)) ⊆ tsupport (vertHat f) := by
  obtain rfl | hi := eq_or_ne i 0
  · rw [vertHat_D1_zero]
    exact (t_I _).trans (t_X ..)
  · rw [vertHat_D1 hi]
    exact t_D ..

theorem tsupport_vertHat_X1 (i) (f : Profile n) :
    tsupport (vertHat (X1 i f)) ⊆ tsupport (vertHat f) := by
  obtain rfl | hi := eq_or_ne i 0
  · rw [vertHat_X1_zero]
    exact (t_I _).trans (t_D ..)
  · rw [vertHat_X1 hi]
    exact t_X ..

theorem tsupport_vertHat_Dp (u) (f : Profile n) :
    tsupport (vertHat (Dp u f)) ⊆ tsupport (vertHat f) := by
  induction u using Multi.induction with
  | zero => simp
  | step u i ih =>
    rw [add_comm, Dp_add, Dp_unit]
    exact (tsupport_vertHat_D1 ..).trans ih

theorem tsupport_vertHat_Xp (u) (f : Profile n) :
    tsupport (vertHat (Xp u f)) ⊆ tsupport (vertHat f) := by
  induction u using Multi.induction with
  | zero => simp
  | step u i ih =>
    rw [add_comm, Xp_add, Xp_unit]
    exact (tsupport_vertHat_X1 ..).trans ih

theorem Mono.tsupport_vertHat_act (r : Mono) (h : Mom (r.need+1) f) :
    tsupport (vertHat (r.act f)) ⊆ tsupport (vertHat f) := by
  rw [act_def, diff_def]
  exact (tsupport_vertHat_Xp ..).trans
    ((tsupport_vertHat_Dp ..).trans h.tsupport_vertHat_primitive)

theorem WOp.tsupport_vertHat_act {m : Type} [Fintype m] (W : WOp m n)
    (h : Mom (W.depth+1) f) :
    tsupport (vertHat (W.act f)) ⊆ tsupport (vertHat f) := by
  rw [act_eq_sum, map_sum]
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
  contrapose! hx
  rw [Function.notMem_support, sum_apply]
  apply Finset.sum_eq_zero
  intro r hr
  have hm : Mom (r.need+1) f :=
    h.mono (Nat.add_le_add_right (r.need_depth.trans (le_depth (mem_support.mp hr))) 1)
  have hx' : x ∉ tsupport (vertHat (r.act f)) :=
    fun hx' => hx (r.tsupport_vertHat_act hm hx')
  rw [vertHat_mat_apply, image_eq_zero_of_notMem_tsupport hx', Matrix.mulVec_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
