module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Basic calculus of constraint and emission operators

With the radius-normalized Cartesian conventions of `Render.GravityFacts`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ _root_.Matrix
open Render _root_.Filter
open scoped Topology
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

/-! ## Fiber maps: smoothness -/

section
open scoped SmoothAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

private theorem df_cd {A B H : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : E → A} {b : E → B}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (f : A → B → H)
    (hf : ContDiffAt ℝ (n+1) (Function.uncurry f) (a x, b x)) :
    ContDiffAt ℝ n (fun y => fderiv ℝ (f (a y)) (b y)) x := by
  have hc : ContDiffAt ℝ n (fun z : A × B => fderiv ℝ (f z.1) z.2) (a x, b x) :=
    (ContDiffAt.comp (f := fun z : (A × B) × B => (z.1.1, z.2))
      ((a x, b x), b x) hf (contDiffAt_fst.fst.prodMk contDiffAt_snd)).fderiv
      (f := fun z : A × B => f z.1) contDiffAt_snd le_rfl
  exact hc.comp x (ha.prodMk hb)

theorem gaugeFiber_cd {d : E → X4} {g : E → Jet1 G} (hd : ContDiffAt ℝ n d x)
    (hg : ContDiffAt ℝ n g x) (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => gaugeFiber (d y) (g y)) x := by
  unfold gaugeFiber
  smooth_at [PDE.Ein.gauge_cd]
  exact h

theorem fderiv_gaugeFiber_cd {d : E → X4} {g : E → Jet1 G} (hd : ContDiffAt ℝ n d x)
    (hg : ContDiffAt ℝ n g x) (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => fderiv ℝ (gaugeFiber (d y)) (g y)) x :=
  df_cd hd hg gaugeFiber (gaugeFiber_cd contDiffAt_fst contDiffAt_snd h)

theorem cutFiber_cd {ξ : E → X4} {d : E → X4} {g : E → G} {c : E → Jet1 X4}
    (hξ : ContDiffAt ℝ n ξ x) (hd : ContDiffAt ℝ n d x) (hg : ContDiffAt ℝ n g x)
    (hc : ContDiffAt ℝ n c x) (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => cutFiber (ξ y) (d y) (g y) (c y)) x := by
  unfold cutFiber
  smooth_at [Bfun_cd]
  exact h

theorem codeFiber_cd {J : E → M} {g : E → G} (hJ : ContDiffAt ℝ n J x) (hg : ContDiffAt ℝ n g x)
    (h : Sliced (pull (mat (g x)) (J x))) :
    ContDiffAt ℝ n (fun y => codeFiber (J y) (g y)) x := by
  unfold codeFiber pull
  smooth_at [encode_cd]
  exact (sliced_entry h).ne'

theorem coatMat_cd {J : E → M} {g : E → G} (hJ : ContDiffAt ℝ n J x) (hg : ContDiffAt ℝ n g x)
    (h : Sliced (pull (mat (g x)) (J x))) :
    ContDiffAt ℝ n (fun y => coatMat (J y) (g y)) x :=
  samples_cd fun _ =>
    (df_cd hJ hg codeFiber (codeFiber_cd contDiffAt_fst contDiffAt_snd h)).clm_apply
      contDiffAt_const

theorem stressMat_cd {X : E → M} (hX : ContDiffAt ℝ n X x) (h : (X x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => stressMat (X y)) x := by
  unfold stressMat
  smooth_at [pullMat_cd]
  · rw [show abs = fun x : ℝ => Real.sqrt (x^2) from
      funext fun _ => (Real.sqrt_sq_eq_abs _).symm]
    exact (contDiffAt_id.pow 2).sqrt (pow_ne_zero _ h)
  · exact h

theorem feedMat_cd {X : E → M} {u : E → G} (hX : ContDiffAt ℝ n X x) (hu : ContDiffAt ℝ n u x)
    (h : (X x).det ≠ 0) (hgood : Reduced.Good (u x)) :
    ContDiffAt ℝ n (fun y => feedMat (X y) (u y)) x :=
  ((normE_cd hu hgood).matrix_inv hgood.normE_det).matrix_mul (stressMat_cd hX h)

end

/-! ## Linearities -/

section

open PDE.Ein (gaugePrincipal gaugePrincipal_linear)

theorem gaugeFiber_eq (d g) :
    gaugeFiber d g = gaugePrincipal (mat g.1) (fun i => mat (g.2 i)) -
      mat g.1 *ᵥ ((Real.sqrt (Real.sqrt |(mat g.1).det|))⁻¹ • d) := by
  have hz (m : M) : PDE.Ein.contractGamma m 0 = 0 := by
    funext k
    simp [PDE.Ein.contractGamma]
  rw [gaugeFiber, PDE.Ein.gauge, PDE.Ein.gaugeBase,
    show PDE.Ein.background (0,d,0) = 0 from PDE.Ein.background_target 0,
    hz, zero_add, zero_sub, sub_eq_add_neg]
  rfl

theorem gaugeFiber_linear (g) :
    IsLinearMap ℝ (fun v : X4 × (Ix → G) => gaugeFiber v.1 (g,v.2)) := by
  let L (d : Ix → G) (i : Ix) := mat (d i)
  have h : IsLinearMap ℝ L :=
    ⟨fun _ _ => funext fun _ => map_add mat .., fun _ _ => funext fun _ => map_smul mat ..⟩
  simp only [gaugeFiber_eq]
  change IsLinearMap ℝ (fun v : X4 × (Ix → G) => gaugePrincipal (mat g) (L v.2) -
    mat g *ᵥ ((Real.sqrt (Real.sqrt |(mat g).det|))⁻¹ • v.1))
  constructor
  · intro u v
    rw [Prod.fst_add, Prod.snd_add, h.map_add, (gaugePrincipal_linear _).map_add, smul_add,
      mulVec_add, add_sub_add_comm]
  · intro r u
    rw [Prod.smul_fst, Prod.smul_snd, h.map_smul, (gaugePrincipal_linear _).map_smul,
      smul_comm _ r, mulVec_smul, smul_sub]

theorem fderiv_gaugeFiber (d) {g : Jet1 G} (h : (mat g.1).det ≠ 0) (v) :
    fderiv ℝ (gaugeFiber d) g (0,v) = gaugeFiber 0 (g.1, v) := by
  have hf : DifferentiableAt ℝ (gaugeFiber d) g :=
    (gaugeFiber_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt one_ne_zero
  have he (r : ℝ) : gaugeFiber d (g + r • (0,v)) =
      gaugeFiber d g + r • gaugeFiber 0 (g.1,v) := by
    change gaugeFiber d ((g.1,g.2) + r • (0,v)) = _
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero] using
      (((gaugeFiber_linear g.1).map_add (d,g.2) (r • (0,v))).trans
        (congrArg _ ((gaugeFiber_linear g.1).map_smul r (0,v))))
  have hd : HasDerivAt (fun r : ℝ => g + r • (0,v)) (0,v) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const ((0,v) : Jet1 G)).const_add g
  have hh : HasFDerivAt (gaugeFiber d) (fderiv ℝ (gaugeFiber d) g) (g + (0:ℝ) • (0,v)) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  have ha := hh.comp_hasDerivAt 0 hd
  rw [Function.comp_def, funext he] at ha
  simpa only [one_smul] using
    ha.unique (((hasDerivAt_id' (0:ℝ)).smul_const (gaugeFiber 0 (g.1,v))).const_add _)

theorem cutFiber_linear (ξ d g) : IsLinearMap ℝ (cutFiber ξ d g) where
  map_add u v := by
    rw [cutFiber, cutFiber, cutFiber, ← (Bfun_linear _ _).map_add]
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, smul_add, add_sub_add_comm]
  map_smul r u := by
    rw [cutFiber, cutFiber, ← (Bfun_linear _ _).map_smul]
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [Prod.smul_snd, Pi.smul_apply, Prod.smul_fst, smul_sub, smul_comm _ r]

theorem cutFiber_top (ξ d g h) :
    cutFiber ξ d g (0,h) = cutFiber 0 0 g (0,h) := by
  simp only [cutFiber, Bfun, smul_zero, (PDE.Ein.feed_linear _ _).map_zero]

end

/-! ## Invertibility -/

theorem coatMat_mulVec (J g h) :
    coatMat J g *ᵥ h = fderiv ℝ (codeFiber J) g h :=
  samples_mulVec _ (map_add _) (map_smul _) _

/-- The two changes of unknown composing the chamber code undo one
another at the linear level too. -/
theorem decode_coatMat {J : M} {g : G} (h : Sliced (pull (mat g) J)) (v) :
    fderiv ℝ decode (codeFiber J g) (coatMat J g *ᵥ v) = pull (mat v) J := by
  let L : G →L[ℝ] M := mat.comp (pullMat J).mulVecLin.toContinuousLinearMap
  have he : decode ∘ codeFiber J =ᶠ[𝓝 g] L := by
    filter_upwards [((mat.continuous.tendsto _).pull tendsto_const_nhds).eventually_sliced h
      (Eventually.of_forall fun _ => (isSymm_mat _).pull _)] with u hu
    exact (decode_encode_sliced hu).trans (mat_pullMat J u).symm
  have ha : DifferentiableAt ℝ (codeFiber J) g :=
    (codeFiber_cd (n := 1) contDiffAt_const contDiffAt_id h).differentiableAt one_ne_zero
  have hb : DifferentiableAt ℝ decode (codeFiber J g) :=
    (decode_cd (n := 1) contDiffAt_id).differentiableAt one_ne_zero
  rw [coatMat_mulVec, ← ContinuousLinearMap.comp_apply, ← fderiv_comp g hb ha,
    he.fderiv_eq, L.fderiv]
  exact mat_pullMat J v

theorem coatMat_det {J : M} {g : G} (h : Sliced (pull (mat g) J)) :
    (coatMat J g).det ≠ 0 := by
  refine det_ne fun v hv => mv_inj (pullMat_det (pull_det_ne_iff.mp h.det_ne).2) ?_
  have he := decode_coatMat h v
  rw [hv, map_zero] at he
  rw [pullMat_mulVec, mulVec_zero, ← pull, ← he, map_zero]

theorem stressMat_det {X : M} (h : X.det ≠ 0) : (stressMat X).det ≠ 0 := by
  rw [stressMat, det_smul, det_transpose]
  exact mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr h))
    (pullMat_det (det_inv_ne_iff.mpr h))

theorem feedMat_det {X : M} {u} (h : X.det ≠ 0) (hu : Reduced.Good u) :
    (feedMat X u).det ≠ 0 := by
  rw [feedMat, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero hu.normE_det) (stressMat_det h)

section

variable {φ : VField} {ℓ : X4 → ℝ} {g : Fabric} {y : X4}

theorem lensX_det (hx : φ y ≠ 0) (h : (jacmat φ y).det ≠ 0) :
    (lensX φ y).det ≠ 0 := by
  rw [lensX, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (rad_pos_iff.mpr hx).ne')) h

theorem unscale_pull_lensJ (φ : VField) (ℓ : X4 → ℝ) (y : X4) (m) :
    Real.exp (2 * ℓ y) • pull m (lensJ φ ℓ y) = pull m (jacmat φ y) := by
  rw [lensJ, pull, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    two_mul, Real.exp_add, mul_smul, Real.exp_neg, smul_inv_smul₀ (Real.exp_pos _).ne',
    smul_inv_smul₀ (Real.exp_pos _).ne']
  rfl

theorem mat_phys_lensU (h : Sliced (pull (mat (g (φ y))) (lensJ φ ℓ y))) :
    mat (phys (2 * ℓ y) (lensU φ ℓ g y)) = pull (mat (g (φ y))) (jacmat φ y) := by
  rw [mat_phys, lensU, codeFiber, decode_encode_sliced h, unscale_pull_lensJ]

end

/-! ## Cartesian operators: origin and locality -/

@[simp] theorem gau_at_zero (d g) : gau d g 0 = 0 := by
  rw [gau, puncture_at_zero]

@[simp] theorem cut_at_zero (d g c) : cut d g c 0 = 0 := by
  rw [cut, puncture_at_zero]

@[simp] theorem lin_at_zero (d g h) : lin d g h 0 = 0 := by
  rw [lin, puncture_at_zero]

@[simp] theorem res_at_zero (d a g) : res d a g 0 = 0 := by
  rw [res, Pi.add_apply, grav_at_zero, zero_add, cut_at_zero]

@[simp] theorem band_at_zero (d g h) : band d g h 0 = 0 := by
  rw [band, Pi.add_apply, gravLin_at_zero, zero_add, cut_at_zero]

variable {d d' a a' c c' : VField} {g g' h h' : Fabric}

section

variable {x : X4}

private theorem puncture_congr {E : Type} [Zero E] {f g : X4 → E} (h : f x = g x) :
    puncture f x = puncture g x :=
  if hx : x = 0 then by rw [hx, puncture_at_zero, puncture_at_zero]
  else by rw [puncture_eq _ hx, puncture_eq _ hx, h]

theorem gau_congr (hd : d =ᶠ[𝓝 x] d') (hg : g =ᶠ[𝓝 x] g') :
    gau d g x = gau d' g' x := by
  unfold gau
  exact puncture_congr (by rw [hd.self_of_nhds, rj1_congr hg])

theorem cut_congr (hd : d =ᶠ[𝓝 x] d') (hg : g =ᶠ[𝓝 x] g') (hc : c =ᶠ[𝓝 x] c') :
    cut d g c x = cut d' g' c' x := by
  unfold cut
  exact puncture_congr (by rw [hd.self_of_nhds, hg.self_of_nhds, rj1_congr hc])

theorem lin_congr (hd : d =ᶠ[𝓝 x] d') (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    lin d g h x = lin d' g' h' x := by
  unfold lin
  exact puncture_congr (by rw [hd.self_of_nhds, rj1_congr hg, rj1_congr hh])

theorem res_congr (hd : d =ᶠ[𝓝 x] d') (ha : a =ᶠ[𝓝 x] a') (hg : g =ᶠ[𝓝 x] g') :
    res d a g x = res d' a' g' x := by
  have h : gau d g =ᶠ[𝓝 x] gau d' g' :=
    hd.eventually_nhds.mp (hg.eventually_nhds.mono fun _ t u => gau_congr u t)
  exact congrArg₂ (·+·) (grav_congr hg) (cut_congr hd hg (h.add ha))

theorem band_congr (hd : d =ᶠ[𝓝 x] d') (hg : g =ᶠ[𝓝 x] g') (hh : h =ᶠ[𝓝 x] h') :
    band d g h x = band d' g' h' x := by
  have e : lin d g h =ᶠ[𝓝 x] lin d' g' h' := by
    filter_upwards [hd.eventually_nhds, hg.eventually_nhds, hh.eventually_nhds]
    exact fun _ u v w => lin_congr u v w
  exact congrArg₂ (·+·) (gravLin_congr hg hh) (cut_congr hd hg e)

end

/-! ## Dilation -/

section

variable {r : ℝ} (hr : 0 < r)
include hr

private theorem dilate_puncture {E : Type} [AddCommGroup E] [Module ℝ E] (f : X4 → E) :
    dilate r (puncture f) = puncture fun x => f (r • x) := by
  funext x
  rw [dilate_apply]
  by_cases hx : x = 0
  · rw [hx, smul_zero, puncture_at_zero, puncture_at_zero]
  · rw [puncture_eq _ (smul_ne_zero hr.ne' hx), puncture_eq _ hx]

theorem gau_dilate (d : VField) (g : Fabric) :
    gau (dilate r d) (dilate r g) = dilate r (gau d g) := by
  simp only [gau, dilate_puncture hr, rj1_dilate hr.le, dilate_apply]

theorem cut_dilate (d : VField) (g : Fabric) (c : VField) :
    cut (dilate r d) (dilate r g) (dilate r c) = dilate r (cut d g c) := by
  simp only [cut, dilate_puncture hr, rj1_dilate hr.le, dilate_apply, dir_smul hr]

theorem lin_dilate (d : VField) (g : Fabric) (h : Fabric) :
    lin (dilate r d) (dilate r g) (dilate r h) = dilate r (lin d g h) := by
  simp only [lin, dilate_puncture hr, rj1_dilate hr.le, dilate_apply]

theorem res_dilate (d : VField) (a : VField) (g : Fabric) :
    res (dilate r d) (dilate r a) (dilate r g) = dilate r (res d a g) := by
  rw [res, res, gau_dilate hr, ← map_add, cut_dilate hr, grav_dilate hr, map_add]

theorem band_dilate (d : VField) (g : Fabric) (h : Fabric) :
    band (dilate r d) (dilate r g) (dilate r h) = dilate r (band d g h) := by
  rw [band, band, lin_dilate hr, cut_dilate hr, gravLin_dilate hr, map_add]

end

section

variable {p : ℕ}

private theorem echo_dilate {E : Type} [AddCommGroup E] [Module ℝ E] {f : X4 → E} :
    Echo p f ↔ dilate (2 ^ (p : ℤ)) f = f :=
  funext_iff.symm

theorem gau_echo (hd : Echo p d) (hg : Echo p g) :
    Echo p (gau d g) := by
  rw [echo_dilate] at *
  rw [← gau_dilate (by positivity), hd, hg]

theorem cut_echo (hd : Echo p d) (hg : Echo p g) (hc : Echo p c) :
    Echo p (cut d g c) := by
  rw [echo_dilate] at *
  rw [← cut_dilate (by positivity), hd, hg, hc]

theorem lin_echo (hd : Echo p d) (hg : Echo p g) (hh : Echo p h) :
    Echo p (lin d g h) := by
  rw [echo_dilate] at *
  rw [← lin_dilate (by positivity), hd, hg, hh]

theorem res_echo (hd : Echo p d) (ha : Echo p a) (hg : Echo p g) :
    Echo p (res d a g) := by
  rw [echo_dilate] at *
  rw [← res_dilate (by positivity), hd, ha, hg]

theorem band_echo (hd : Echo p d) (hg : Echo p g) (hh : Echo p h) :
    Echo p (band d g h) := by
  rw [echo_dilate] at *
  rw [← band_dilate (by positivity), hd, hg, hh]

end

/-! ## Convergence and regularity -/

variable {k : ℕ∞ω} {x : X4}

private theorem one_two (k : ℕ∞ω) : k + 1 ≤ k + 2 :=
  add_le_add le_rfl (by decide)

section

variable {ι : Type*} {l : Filter ι}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → X4 → E} {u : X4 → E}

private theorem tends_pd (hf : TendsCAt (k+1) l f u x) (i : Ix) :
    TendsCAt k l (fun n => pd i (f n)) (pd i u) x :=
  (hf.fderiv_right le_rfl).clm_apply (tendsCAt_fixed (c := Pi.single i 1))

theorem tendsCAt_j1 (hf : TendsCAt (k+1) l f u x) :
    TendsCAt k l (fun n => j1 (f n)) (j1 u) x := by
  have hg : TendsCAt k l (fun n => grad (f n)) (grad u) x :=
    TendsCAt.pi (tends_pd hf)
  exact (hf.of_le le_self_add).prodMk hg

theorem tendsCAt_j2 (hf : TendsCAt (k+2) l f u x) :
    TendsCAt k l (fun n => j2 (f n)) (j2 u) x := by
  have hg : TendsCAt k l (fun n => hess (f n)) (hess u) x := by
    have h : TendsCAt (k+1+1) l f u x := by rw [add_assoc]; exact hf
    exact TendsCAt.pi fun i => TendsCAt.pi fun j => tends_pd (tends_pd h j) i
  exact (tendsCAt_j1 (hf.of_le (one_two k))).prodMk hg

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ι → X4 → E} {u : X4 → E}

theorem tendsCAt_rj1 (hx : x ≠ 0) (hf : TendsCAt (k+1) l f u x) :
    TendsCAt k l (fun n => rj1 (f n)) (rj1 u) x :=
  let hj := tendsCAt_j1 hf
  hj.fst.prodMk ((contDiffAt_rad hx).tendsCAt.smul hj.snd)

theorem tendsCAt_rj2 (hx : x ≠ 0) (hf : TendsCAt (k+2) l f u x) :
    TendsCAt k l (fun n => rj2 (f n)) (rj2 u) x :=
  (tendsCAt_rj1 hx (hf.of_le (one_two k))).prodMk
    (((contDiffAt_rad hx).tendsCAt.pow 2).smul (tendsCAt_j2 hf).snd)

theorem tendsCAt_puncture (hx : x ≠ 0) (hf : TendsCAt k l f u x) :
    TendsCAt k l (fun n => puncture (f n)) (puncture u) x :=
  hf.congr ((tendsto_snd.eventually (eventually_ne_nhds hx)).mono
    fun _ h => (puncture_eq _ h).symm)
    ((eventually_ne_nhds hx).mono fun _ h => (puncture_eq _ h).symm)

variable {dn an cn : ι → VField} {gn hn : ι → Fabric}

theorem tendsCAt_gau (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : TendsCAt k l dn d x)
    (hg : TendsCAt (k+1) l gn g x) :
    TendsCAt k l (fun n => gau (dn n) (gn n)) (gau d g) x :=
  tendsCAt_puncture hx ((hd.prodMk (tendsCAt_rj1 hx hg)).post
    (gaugeFiber_cd contDiffAt_fst contDiffAt_snd hs))

theorem tendsCAt_cut (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : TendsCAt k l dn d x)
    (hg : TendsCAt k l gn g x) (hc : TendsCAt (k+1) l cn c x) :
    TendsCAt k l (fun n => cut (dn n) (gn n) (cn n)) (cut d g c) x :=
  tendsCAt_puncture hx
    (((contDiffAt_dir hx).tendsCAt.prodMk (hd.prodMk (hg.prodMk (tendsCAt_rj1 hx hc)))).post
      (cutFiber_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
        contDiffAt_snd.snd.snd hs))

theorem tendsCAt_lin (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : TendsCAt k l dn d x)
    (hg : TendsCAt (k+1) l gn g x) (hh : TendsCAt (k+1) l hn h x) :
    TendsCAt k l (fun n => lin (dn n) (gn n) (hn n)) (lin d g h) x :=
  tendsCAt_puncture hx
    (((hd.prodMk (tendsCAt_rj1 hx hg)).post
      (fderiv_gaugeFiber_cd contDiffAt_fst contDiffAt_snd hs)).clm_apply (tendsCAt_rj1 hx hh))

theorem tendsCAt_grav (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : TendsCAt (k+2) l gn g x) :
    TendsCAt k l (fun n => grav (gn n)) (grav g) x := by
  unfold grav
  exact tendsCAt_puncture hx ((tendsCAt_rj2 hx hg).post
    (ein_cd (contDiffAt_const (c := 0)) contDiffAt_id hs))

theorem tendsCAt_gravLin (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : TendsCAt (k+2) l gn g x)
    (hh : TendsCAt (k+2) l hn h x) :
    TendsCAt k l (fun n => gravLin (gn n) (hn n)) (gravLin g h) x := by
  unfold gravLin
  exact tendsCAt_puncture hx
    (((tendsCAt_rj2 hx hg).post (Gravity.ein_fderiv_cd contDiffAt_id hs)).clm_apply
      (tendsCAt_rj2 hx hh))

theorem tendsCAt_divert (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : TendsCAt (k+1) l gn g x)
    (hh : TendsCAt (k+1) l hn h x) :
    TendsCAt k l (fun n => divert (gn n) (hn n)) (divert g h) x := by
  unfold divert
  exact tendsCAt_puncture hx
    (((contDiffAt_dir hx).tendsCAt.prodMk ((tendsCAt_rj1 hx hg).prodMk
      (tendsCAt_rj1 hx hh))).post
      (Gravity.dJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hs))

theorem tendsCAt_res (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : TendsCAt (k+1) l dn d x)
    (ha : TendsCAt (k+1) l an a x) (hg : TendsCAt (k+2) l gn g x) :
    TendsCAt k l (fun n => res (dn n) (an n) (gn n)) (res d a g) x := by
  have e : k+1+1 ≤ k+2 := by rw [add_assoc]; exact le_rfl
  exact (tendsCAt_grav hx hs hg).add
    (tendsCAt_cut hx hs (hd.of_le le_self_add) (hg.of_le le_self_add)
      ((tendsCAt_gau hx hs hd (hg.of_le e)).add ha))

theorem tendsCAt_band (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : TendsCAt (k+1) l dn d x)
    (hg : TendsCAt (k+2) l gn g x) (hh : TendsCAt (k+2) l hn h x) :
    TendsCAt k l (fun n => band (dn n) (gn n) (hn n)) (band d g h) x := by
  have e : k+1+1 ≤ k+2 := by rw [add_assoc]; exact le_rfl
  exact (tendsCAt_gravLin hx hs hg hh).add
    (tendsCAt_cut hx hs (hd.of_le le_self_add) (hg.of_le le_self_add)
      (tendsCAt_lin hx hs hd (hg.of_le e) (hh.of_le e)))

end

theorem contDiffAt_gau (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : ContDiffAt ℝ k d x)
    (hg : ContDiffAt ℝ (k+1) g x) :
    ContDiffAt ℝ k (gau d g) x :=
  (tendsCAt_gau (l := (⊤ : Filter Unit)) hx hs
    hd.tendsCAt hg.tendsCAt).contDiffAt

theorem contDiffAt_cut (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : ContDiffAt ℝ k d x)
    (hg : ContDiffAt ℝ k g x) (hc : ContDiffAt ℝ (k+1) c x) :
    ContDiffAt ℝ k (cut d g c) x :=
  (tendsCAt_cut (l := (⊤ : Filter Unit)) hx hs
    hd.tendsCAt hg.tendsCAt hc.tendsCAt).contDiffAt

theorem contDiffAt_lin (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : ContDiffAt ℝ k d x)
    (hg : ContDiffAt ℝ (k+1) g x) (hh : ContDiffAt ℝ (k+1) h x) :
    ContDiffAt ℝ k (lin d g h) x :=
  (tendsCAt_lin (l := (⊤ : Filter Unit)) hx hs
    hd.tendsCAt hg.tendsCAt hh.tendsCAt).contDiffAt

theorem contDiffAt_res (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : ContDiffAt ℝ (k+1) d x)
    (ha : ContDiffAt ℝ (k+1) a x) (hg : ContDiffAt ℝ (k+2) g x) :
    ContDiffAt ℝ k (res d a g) x :=
  (tendsCAt_res (l := (⊤ : Filter Unit)) hx hs
    hd.tendsCAt ha.tendsCAt hg.tendsCAt).contDiffAt

theorem contDiffAt_band (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hd : ContDiffAt ℝ (k+1) d x)
    (hg : ContDiffAt ℝ (k+2) g x) (hh : ContDiffAt ℝ (k+2) h x) :
    ContDiffAt ℝ k (band d g h) x :=
  (tendsCAt_band (l := (⊤ : Filter Unit)) hx hs
    hd.tendsCAt hg.tendsCAt hh.tendsCAt).contDiffAt

theorem contDiffAt_grav (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : ContDiffAt ℝ (k+2) g x) :
    ContDiffAt ℝ k (grav g) x :=
  (tendsCAt_grav (l := (⊤ : Filter Unit)) hx hs
    hg.tendsCAt).contDiffAt

theorem contDiffAt_gravLin (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : ContDiffAt ℝ (k+2) g x)
    (hh : ContDiffAt ℝ (k+2) h x) :
    ContDiffAt ℝ k (gravLin g h) x :=
  (tendsCAt_gravLin (l := (⊤ : Filter Unit)) hx hs
    hg.tendsCAt hh.tendsCAt).contDiffAt

theorem contDiffAt_divert (hx : x ≠ 0) (hs : (mat (g x)).det ≠ 0) (hg : ContDiffAt ℝ (k+1) g x)
    (hh : ContDiffAt ℝ (k+1) h x) :
    ContDiffAt ℝ k (divert g h) x :=
  (tendsCAt_divert (l := (⊤ : Filter Unit)) hx hs
    hg.tendsCAt hh.tendsCAt).contDiffAt

theorem gau_isCd (hs : Cyl.Good g) (hd : IsCd k d) (hg : IsCd (k+1) g) :
    IsCd k (gau d g) :=
  ⟨gau_at_zero .., fun hx => contDiffAt_gau hx (det_ne_of_good hs hx)
    (hd.contDiffAt hx) (hg.contDiffAt hx)⟩

theorem cut_isCd (hs : Cyl.Good g) (hd : IsCd k d) (hg : IsCd k g) (hc : IsCd (k+1) c) :
    IsCd k (cut d g c) :=
  ⟨cut_at_zero .., fun hx => contDiffAt_cut hx (det_ne_of_good hs hx)
    (hd.contDiffAt hx) (hg.contDiffAt hx) (hc.contDiffAt hx)⟩

theorem lin_isCd (hs : Cyl.Good g) (hd : IsCd k d) (hg : IsCd (k+1) g) (hh : IsCd (k+1) h) :
    IsCd k (lin d g h) :=
  ⟨lin_at_zero .., fun hx => contDiffAt_lin hx (det_ne_of_good hs hx)
    (hd.contDiffAt hx) (hg.contDiffAt hx) (hh.contDiffAt hx)⟩

theorem res_isCd (hs : Cyl.Good g) (hd : IsCd (k+1) d) (ha : IsCd (k+1) a) (hg : IsCd (k+2) g) :
    IsCd k (res d a g) :=
  ⟨res_at_zero .., fun hx => contDiffAt_res hx (det_ne_of_good hs hx)
    (hd.contDiffAt hx) (ha.contDiffAt hx) (hg.contDiffAt hx)⟩

theorem band_isCd (hs : Cyl.Good g) (hd : IsCd (k+1) d) (hg : IsCd (k+2) g) (hh : IsCd (k+2) h) :
    IsCd k (band d g h) :=
  ⟨band_at_zero .., fun hx => contDiffAt_band hx (det_ne_of_good hs hx)
    (hd.contDiffAt hx) (hg.contDiffAt hx) (hh.contDiffAt hx)⟩

/-! ## Linearity -/

theorem cut_linear (d g) : Gravity.Linear 1 (cut d g) :=
  rj1_linear.post (fun x => cutFiber (dir x) (d x) (g x)) fun _ => cutFiber_linear ..

theorem lin_linear (d g) : Gravity.Linear 1 (lin d g) :=
  rj1_linear.post (fun x => fderiv ℝ (gaugeFiber (d x)) (rj1 g x)) fun _ =>
    ⟨map_add _, map_smul _⟩

theorem band_linear (hs : Cyl.Good g) (hd : IsCd 1 d) (hg : IsCd 2 g) :
    Gravity.Linear 2 (band d g) where
  add hu hv := by
    have e : (1 : ℕ∞ω) ≤ 2 := by decide
    unfold band
    rw [(lin_linear _ _).add (hu.of_le e) (hv.of_le e),
      (cut_linear _ _).add (lin_isCd hs hd hg hu) (lin_isCd hs hd hg hv),
      (gravLin_linear _).add hu hv, add_add_add_comm]
  smul _ _ := by
    unfold band
    rw [(lin_linear _ _).smul, (cut_linear _ _).smul, (gravLin_linear _).smul, smul_add]

theorem norm_rj1_le_cnorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X4 → E)
    (x : X4) : ‖rj1 f x‖ ≤ cnorm 1 f x := by
  have : ‖rad x • fderiv ℝ f x‖ ≤ cnorm 1 f x := by
    unfold cnorm
    refine le_trans ?_ ((norm_le_jnorm 0 _ _).trans jnorm_fderiv_le)
    rw [fderiv_comp_smul, rad_smul_dir]
  rw [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans this)]
  refine ⟨norm_le_cnorm .., fun i => le_trans ?_ this⟩
  simpa only [Pi.norm_single, norm_one, mul_one] using! (rad x • fderiv ℝ f x).le_opNorm (Pi.single i 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
