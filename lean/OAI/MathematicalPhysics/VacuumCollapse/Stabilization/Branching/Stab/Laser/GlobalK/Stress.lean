module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Game
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK

/-!
# Radiation stresses

A leading pure circular mode interacting with itself produces a
nonoscillatory quadratic term. Moreover, in the zero mode of the cross
interaction with a second wave, only the first harmonic of the latter
matters. With both first harmonics Lorenz, the mean forcing is precisely
minus the cross intensity times the emission profile, in acceleration
units. (No Lorenz condition needed on higher harmonics here.)

These are algebraic mechanisms behind the laser construction; cf.
Hl and K in [V]. We state both in terms of the deleted residual's fast
quadratic part; they control respectively the second step and the
feedback mediated by the controller in the pinned steps.
-/

@[expose] public section

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.GlobalK

open Filter
open scoped Topology ContDiff

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Matrix SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped Real Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "Z" => Ten ℂ

/-! ## Circle calculus -/

section

variable {ι : Type*}

lemma carrier_re (k : ℤ) (A : ι → ℂ) (θ : ℝ) :
    carrier k A θ = (2 : ℝ) • reVec (oscK k θ • A) := rfl

variable [Fintype ι] {w : ℝ → ι → ℝ}

/-- A component of the Fourier coefficient via real averaging. -/
lemma harmon_part (k : ℤ) (hw : Continuous w) (L : ℂ →L[ℝ] ℝ) :
    circleMean (fun θ => L (oscK (-k) θ) • w θ) = fun i => L (harmon k w i) := by
  have h := continuous_oscK (-k)
  funext i
  let f (θ : ℝ) := oscK (-k) θ * (w θ i : ℂ)
  let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hw' : Continuous (fun θ => L (oscK (-k) θ) • w θ) := (L.continuous.comp h).smul hw
  have hf : Continuous f := h.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp hw))
  refine (circleMean_clm pr hw').symm.trans (Eq.trans ?_ (circleMean_clm L hf))
  apply congrArg circleMean
  funext θ
  change L _ * _ = L (_ * (w θ i : ℂ))
  rw [mul_comm, mul_comm _ (w θ i : ℂ), ← Complex.real_smul, map_smul, smul_eq_mul]

/-- Average a bilinear interaction with one pure input; this only sees
the same harmonic in the other input. -/
lemma mean_carrier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] E)
    (k : ℤ) (A : ι → ℂ) (hw : Continuous w) :
    circleMean (fun θ => B (carrier k A θ) (w θ)) =
      (2 : ℝ) • (B (reVec A) (reVec (harmon k w)) + B (imVec A) (imVec (harmon k w))) := by
  have he : (fun θ => B (carrier k A θ) (w θ)) =
      (fun θ => (2 : ℝ) • (B (reVec A) (Complex.reCLM (oscK (-k) θ) • w θ) +
                            B (imVec A) (Complex.imCLM (oscK (-k) θ) • w θ))) := by
    funext θ
    rw [carrier_re, reVec_smul, ← conj_oscK]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.conj_re, Complex.conj_im,
      map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, map_neg,
      neg_smul, ← sub_eq_add_neg]
  have hr : Continuous (fun θ => Complex.reCLM (oscK (-k) θ) • w θ) :=
    (Complex.reCLM.continuous.comp (continuous_oscK (-k))).smul hw
  have hi : Continuous (fun θ => Complex.imCLM (oscK (-k) θ) • w θ) :=
    (Complex.imCLM.continuous.comp (continuous_oscK (-k))).smul hw
  rw [he, circleMean_smul, circleMean_add,
    circleMean_clm _ hr, circleMean_clm _ hi, harmon_part k hw, harmon_part k hw]
  · rfl
  · exact (B _).continuous.comp hr
  · exact (B _).continuous.comp hi

end

/-! ## Quadratic decomposition -/

section

variable {u : G} {ζ : V 4} {A : Z}

lemma lor_carrier (h : lorOK u ζ A) (θ : ℝ) :
    sC u ζ *ᵥ carrier 1 A θ = 0 := by
  rw [carrier_re, mulVec_smul, (lorOK_parts_iff.mp (h.smul _)).1, smul_zero]

private def Q (u : G) (ζ : V 4) : G →L[ℝ] G →L[ℝ] G :=
  (quad u).bilinearComp (modGradL _ ζ) (modGradL _ ζ)

private def S (u : G) (ζ : V 4) : G →L[ℝ] G →L[ℝ] G :=
  ContinuousLinearMap.smulRightL ℝ G G ((symbL ζ).comp (fderiv ℝ psym u))

private lemma S_lor (hu : Good u) (hp : quadChar (body u) ζ = 0)
    {v : G} (hv : sC u ζ *ᵥ v = 0) (w : G) :
    S u ζ w v = 0 := by
  change symb (fderiv ℝ psym u v) ζ • w = 0
  rw [symb_eq, ← bil, fderiv_psym_lorenz hu hp hv, zero_smul]

private lemma expand (hu : Good u) (p : Param) (ζ : V 4) (v w : Fast G) :
    qform.fastBil (p,u) ζ v w = Q u ζ v.2.1.1 w.2.1.1 - S u ζ w.2.2 v.1.1.1 := by
  have he := ((psym_diff hu).hasFDerivAt.comp (f := Prod.snd) (p,u) hasFDerivAt_snd).fderiv
  rw [QForm.fastBil_apply, show qform.a = psym ∘ Prod.snd from rfl, he]
  rfl

end

/-! ## Circular wave and mean cross term -/

variable {u : G} {ζ : V 4} {A : Z}

private lemma circular_carrier (h : circular u ζ A) (θ : ℝ) :
    carrier 1 (Complex.I • A) θ ⬝ᵥ (tt u *ᵥ carrier 1 (Complex.I • A) θ) =
      intensity u A A := by
  let z := oscK 1 θ * Complex.I
  let v := z • A
  have he : intensity u v v = intensity u A A := by
    simpa [z] using intensity_scale u z A A
  have hp : pairTT u v v = 0 := (h.smul z).2
  rw [carrier_re, smul_smul (oscK ..), mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← he, intensity_eq]
  have hzero := congrArg Complex.re hp
  rw [pairTT_re, Complex.zero_re] at hzero
  change 2 * (2 * (reVec v ⬝ᵥ tt u *ᵥ reVec v)) = _
  linarith only [hzero]

private lemma carrier_deriv (A : Z) :
    deriv (carrier 1 A) = carrier 1 (Complex.I • A) := by
  simpa using deriv_carrier 1 A

variable [ReducedAPI]

private lemma Q_lor (hu : Good u) (hp : quadChar (body u) ζ = 0)
    {v w : G} (hv : sC u ζ *ᵥ v = 0) (hw : sC u ζ *ᵥ w = 0) :
    Q u ζ v w = (-(v ⬝ᵥ tt u *ᵥ w) / 2) • emit u ζ := quad_null hu hp hv hw

variable (hu : Good u) (hp : quadChar (body u) ζ = 0)

include hu hp

/-- Fast quadratic part on a circular wave, raw fast jet version. -/
lemma fastQuad_circular (p : Param) (v : Fast G) (h : circular u ζ A) (θ : ℝ)
    (hv : v.1.1.1 = carrier 1 A θ)
    (hd : v.2.1.1 = deriv (carrier 1 A) θ) :
    qform.fastQuad (p,u) ζ v = (-intensity u A A / 2) • emit u ζ := by
  have hl := lor_carrier (h.1.smul Complex.I) θ
  rw [QForm.fastQuad_eq, expand hu, hv, S_lor hu hp (lor_carrier h.1 _), sub_zero,
    hd, carrier_deriv, Q_lor hu hp hl hl, circular_carrier h]

private lemma Q_mean {w : ℝ → G} (hw : Continuous w)
    (ha : lorOK u ζ A) (hb : lorOK u ζ (harmon 1 w)) :
    circleMean (fun θ => Q u ζ (carrier 1 A θ) (w θ)) =
      (-intensity u A (harmon 1 w) / 2) • emit u ζ := by
  obtain ⟨ha,ha'⟩ := lorOK_parts_iff.mp ha
  obtain ⟨hb,hb'⟩ := lorOK_parts_iff.mp hb
  rw [mean_carrier _ _ _ hw, Q_lor hu hp ha hb, Q_lor hu hp ha' hb',
    ← add_smul, smul_smul, intensity_eq]
  congr 1
  ring

omit hu hp in
private lemma Q_symm (u : G) (ζ : V 4) (v w : G) : Q u ζ v w = Q u ζ w v :=
  quad_sym ..

/-- Mean fast cross term. Only the incoming value and first two angular
derivative slots of the fast jets can contribute; here we leave all other
jet slots abstract. -/
lemma cross_mean (p : Param) (v w : ℝ → Fast G) (f : ℝ → G)
    (ha : lorOK u ζ A) (hb : lorOK u ζ (harmon 1 f))
    (hf : ContDiff ℝ 1 f) (hper : Function.Periodic f (2 * π))
    (hv : ∀ θ, (v θ).1.1.1 = carrier 1 A θ)
    (hv' : ∀ θ, (v θ).2.1.1 = deriv (carrier 1 A) θ)
    (hv'' : ∀ θ, (v θ).2.2 = deriv (deriv (carrier 1 A)) θ)
    (hw : ∀ θ, (w θ).1.1.1 = f θ)
    (hw' : ∀ θ, (w θ).2.1.1 = deriv f θ) :
    circleMean (fun θ => qform.cross (p,u) ζ (v θ) (w θ)) =
      (-intensity u A (harmon 1 f)) • emit u ζ := by
  have he : (fun θ => qform.cross (p,u) ζ (v θ) (w θ)) =
      fun θ => (2 : ℝ) • Q u ζ (carrier 1 (Complex.I • A) θ) (deriv f θ)
        - S u ζ (carrier 1 (Complex.I • Complex.I • A) θ) (f θ) := by
    funext θ
    rw [QForm.cross_eq, expand hu, expand hu, hv, S_lor hu hp (lor_carrier ha _), sub_zero,
      hw, hw', hv', hv'', Q_symm u ζ (deriv f θ),
      carrier_deriv, carrier_deriv, two_smul ℝ, add_sub_assoc]
  have hc := hf.continuous
  have hd := hf.continuous_deriv le_rfl
  have hd' : harmon 1 (deriv f) = Complex.I • harmon 1 f := by
    simpa using harmon_deriv hper hf 1
  have hl : lorOK u ζ (harmon 1 (deriv f)) := hd'.symm ▸ hb.smul _
  obtain ⟨hb,hb'⟩ := lorOK_parts_iff.mp hb
  rw [he, circleMean_sub, circleMean_smul,
    mean_carrier (S u ζ) _ _ hc, S_lor hu hp hb, S_lor hu hp hb', add_zero, smul_zero, sub_zero,
    Q_mean hu hp hd (ha.smul _) hl, hd', intensity_scale, Complex.norm_I, one_pow, one_mul,
    smul_smul, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · exact (((Q u ζ).continuous.comp (trig_carrier _ _).continuous).clm_apply hd).const_smul (2 : ℝ)
  · exact ((S u ζ).continuous.comp (trig_carrier _ _).continuous).clm_apply hc

variable {x : V 4} {v w : WaveFn}

/-- Pure circular mode at x ⇒ fast quadratic part has no nonconstant
harmonics. -/
lemma wave_fastQuad (p : Param) (h : circular u ζ A)
    (he : ∀ θ, v (x, θ) = carrier 1 A θ)
    (θ : ℝ) (hv : DifferentiableAt ℝ v (x, θ)) :
    qform.fastQuad (p,u) ζ (jFast v (x, θ)) =
      (-intensity u A A / 2) • emit u ζ := by
  refine fastQuad_circular hu hp p _ h θ (he θ) ?_
  rw [← funext he]
  exact (dTheta_slice hv).deriv.symm

/-- Cross stress against a leading pure mode, assuming Lorenz condition
on both first harmonics. -/
lemma wave_cross (p : Param) (ha : lorOK u ζ A)
    (he : ∀ θ, v (x, θ) = carrier 1 A θ)
    (hb : lorOK u ζ (firstHarmonic w x))
    (hv : ∀ θ, ContDiffAt ℝ 2 v (x, θ))
    (hw : ∀ θ, ContDiffAt ℝ 1 w (x, θ))
    (hper : Function.Periodic (fun θ => w (x, θ)) (2 * π)) :
    circleMean (fun θ => qform.cross (p,u) ζ (jFast v (x,θ)) (jFast w (x,θ))) =
      (-intensity u A (firstHarmonic w x)) • emit u ζ := by
  have hv' : (fun θ => dTheta v (x, θ)) = deriv (carrier 1 A) := by
    rw [← funext he]
    exact funext fun θ => (dTheta_slice ((hv θ).differentiableAt (by decide))).deriv.symm
  have hf : ContDiff ℝ 1 (fun θ => w (x, θ)) := contDiff_iff_contDiffAt.mpr fun θ =>
    (hw θ).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine cross_mean hu hp p (fun θ => jFast v (x, θ)) (fun θ => jFast w (x, θ))
    _ ha hb hf hper he (congrFun hv') ?_ (fun _ => rfl) ?_
  · rw [← hv']
    intro θ
    exact (dTheta_slice
      ((cd_dTheta (hv θ) (m := 1) (by decide)).differentiableAt (by decide))).deriv.symm
  · exact fun θ => (dTheta_slice ((hw θ).differentiableAt (by decide))).deriv.symm

omit hu hp [ReducedAPI]

lemma eik_zero_iff (hu : Good u) :
    eik (u,ζ) = 0 ↔ quadChar (body u) ζ = 0 := by
  rw [eik, symb_eq]
  exact bil_psym_zero hu

lemma Key.Core.lane_eik {K : Key} (c : K.Core) (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) :
    eik (K.base x,K.fleet.k x) = 0 := by
  change symb (psym _) _ = 0
  rw [symb_eq, psym_decode, ← c.metric hx, smul_mulVec, dotProduct_smul, ← bil,
    (c.geometry.wav hl).null, smul_zero]

lemma Key.Core.lane_null {K : Key} (c : K.Core) (hx : x ∈ K.zone) (hl : x ∈ K.fleet.lanes) :
    quadChar (body (K.base x)) (K.fleet.k x) = 0 :=
  (eik_zero_iff (c.base_good hx)).mp (c.lane_eik hx hl)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK
