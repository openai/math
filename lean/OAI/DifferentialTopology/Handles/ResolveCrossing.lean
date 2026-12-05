module

public import OAI.DifferentialTopology.Handles.PuncturedSphere

namespace OAI

@[expose] public section

/-! A smooth local two-sheet resolution. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

structure RadiusProfile (t : ℝ) (ρ : ℝ → ℝ) : Prop where
 parameter_pos : t>0
 smoothAt :∀ x, SmoothAt ρ x
 pos :∀ x, 0<ρ x
 valueAtZero : ρ 0 = t
 agreesOutside :∀ x, t ≤|x|→ ρ x = |x|
 upperBound : ∀ x, ρ x ≤|x|+t

variable {t : ℝ}

lemma exists_radiusProfile (h : 0<t) :∃ ρ, RadiusProfile t ρ := by
 obtain ⟨b, f, m, n⟩ := exists_smooth_cutoff (K := {(0 : ℝ)}) isCompact_singleton (p := fun x => |x|<t)
   (by
     simpa using continuous_norm.continuousAt (x := (0 : ℝ)) |>.eventually
       (eventually_lt_nhds (by simpa using h :‖(0 : ℝ)‖<t)))
 have b0:∀ᶠx in 𝓝 0,b x=1:=by simpa using m
 refine ⟨fun x =>‖x‖+ b x * (t-‖x‖), h, fun x =>?_, fun x =>?_,?_, fun x p =>?_, fun x =>?_⟩
 · by_cases e : x = 0
   · cases e
     exact (SmoothAt.const _ t).congrOfEqOnNhd (b0.mono fun _ j => by simp [j])
   have g := f.smoothAt
   fun_prop (disch := assumption)

 · rcases (f.values x).1.eq_or_lt with e|v
   · have g : x ≠ 0 := by intro r; rw [r, b0.self_of_nhds] at e; norm_num at e
     rw [←e]; simpa using norm_pos_iff.mpr g
   nlinarith [mul_pos v h, (f.values x).2, norm_nonneg x]
 · simp [b0.self_of_nhds]
 · rw [image_eq_zero_of_notMem_tsupport (fun e => p.not_gt (n _ e))]
   simp
 rw [←Real.norm_eq_abs]
 nlinarith [(f.values x).1, (f.values x).2, norm_nonneg x]

open Classical in
def smoothedAbs (t : ℝ) : ℝ → ℝ := if h : 0<t then (exists_radiusProfile h).choose else abs
lemma smoothedAbs_radiusProfile {t} (h : 0<t) : RadiusProfile t (smoothedAbs t) :=
 (show smoothedAbs t = (exists_radiusProfile h).choose from dite_eq_left h).symm ▸ (exists_radiusProfile h).choose_spec

def resolutionCylinder (t : ℝ) (x : openCylinder) : complexTwoSpace :=
    (smoothedAbs t x.2 • x.1.val, x.2 • x.1.val)
def thickenedResolution (t : ℝ) (y : openCylinder× ℂ) : complexTwoSpace :=
   ((smoothedAbs t y.1.2 * (1-y.2.re)) • y.1.1.val,
     toComplex y.1.2 y.2.im * y.1.1.val)

def capParam (t : ℝ) (z : ℂ) : complexTwoSpace :=
   (t • z, 0)

def rotatingCoordinate (z : complexTwoSpace) : ℂ := z.2 * ((radialDirection z.1).val)⁻¹
def resolutionCoordinates (t : ℝ) (z : complexTwoSpace) : openCylinder × ℂ :=
 ((radialDirection z.1, (rotatingCoordinate z).re),
   toComplex (1-‖z.1‖ * (smoothedAbs t (rotatingCoordinate z).re)⁻¹) (rotatingCoordinate z).im)

@[simp] lemma thickenedResolution_on_zeroSection {y : openCylinder} : thickenedResolution t (y, 0) = resolutionCylinder t y := by simp[resolutionCylinder, thickenedResolution]
@[simp] lemma thickenedResolution_eq_capParam (h : 0<t) (z : ℂ) :
    thickenedResolution t ((radialDirection z, 0), (1-(‖z‖: ℂ))) = capParam t z := by
  simp only [thickenedResolution, capParam]
  rw [Complex.sub_re, Complex.one_re, Complex.ofReal_re, sub_sub_cancel, mul_smul, scale_radialDirection,
     (smoothedAbs_radiusProfile h).valueAtZero]
  simp

lemma resolutionCoordinates_left (h : 0<t) {y : openCylinder× ℂ} (u : y.2.re<1) :
    resolutionCoordinates t (thickenedResolution t y) = y := by
 rcases y with ⟨⟨x, d⟩, z⟩
 let m := smoothedAbs t d*(1-z.re)
 have n : 0<m := mul_pos ((smoothedAbs_radiusProfile h).pos _) (sub_pos.mpr u)
 have e : radialDirection (thickenedResolution t ((x, d), z)).1 = x := radialDirection_fromPolar (q := (x, m)) n
 have r :‖(thickenedResolution t ((x, d), z)).1‖= m := norm_fromPolar (q := (x, m)) n.le
 have j : rotatingCoordinate (thickenedResolution t ((x, d), z)) = toComplex d z.im := by
    simp only [rotatingCoordinate]
    rw [e]; exact mul_inv_cancel_right₀ (unitSphere.ne x) _
 unfold resolutionCoordinates
 rw[e, r, j, toComplex_re, toComplex_im, show m = smoothedAbs t d*(1-z.re) from rfl, mul_comm (smoothedAbs t d) (1-z.re),
    mul_inv_cancel_right₀ ((smoothedAbs_radiusProfile h).pos _).ne', sub_sub_cancel, toComplex_pair]

lemma smoothAt_resolutionCoordinates (h : 0<t) {z : complexTwoSpace} (n : z.1 ≠ 0) : SmoothAt
    (resolutionCoordinates t) z := by
 have q := smoothedAbs_radiusProfile h
 have g : SmoothAt rotatingCoordinate z := by
   have e := unitSphere.ne (radialDirection z.1)
   unfold rotatingCoordinate; fun_prop (disch := assumption)
 have r := q.smoothAt
 have m : (smoothedAbs t (rotatingCoordinate z).re) ≠ 0 := (q.pos _).ne'
 suffices ∀ f : complexTwoSpace → ℂ, SmoothAt f z → SmoothAt (fun u => ((radialDirection u.1, (f u).re),
      toComplex (1-‖u.1‖*(smoothedAbs t (f u).re)⁻¹) (f u).im)) z from this _ g
 intro f w
 have v : smoothedAbs t (f z).re ≠ 0 := (q.pos _).ne'
 fun_prop (disch := assumption)

lemma thickenedResolution_thickening (h : 0<t) (x) :
    ThickeningAt (thickenedResolution t) (resolutionCylinder t) x := by
 have v : (LeftInverseGerm (thickenedResolution t) (resolutionCoordinates t) (x, 0)) := by
   constructor
   · have a := (smoothedAbs_radiusProfile h).smoothAt
     unfold thickenedResolution; fun_prop
   · rw [thickenedResolution_on_zeroSection]
     exact smoothAt_resolutionCoordinates h (smul_ne_zero ((smoothedAbs_radiusProfile h).pos _).ne' (unitSphere.ne _))
   exact ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually
     (eventually_lt_nhds (by simp)) |>.mono fun y n => resolutionCoordinates_left h n)
 exact ⟨v.immersionAt.localDiffeoAt_of_dim_eq (by simp [localDim_split, size_unitCircle, localDim_eq_finrank, Complex.finrank_real_complex]),
    Eventually.of_forall fun _ => thickenedResolution_on_zeroSection⟩

lemma resolutionCylinder_embeddingOn (h : 0<t) : EmbeddingOn (resolutionCylinder t) univ := by
 have r : Function.LeftInverse (fun z => (resolutionCoordinates t z).1) (resolutionCylinder t) := by
   intro x
   conv => lhs; dsimp; rw[←thickenedResolution_on_zeroSection, resolutionCoordinates_left h (by simp)]
 exact ⟨fun x _ => (thickenedResolution_thickening h x).immersionAt, r.injective.injOn⟩

@[fun_prop] lemma smoothAt_capParam (s x) : SmoothAt (capParam s) x := by unfold capParam; fun_prop

lemma capParam_embeddingOn (h : 0<t) : EmbeddingOn (capParam t) univ := by
 have u (x) : LeftInverseGerm (capParam t) (fun z => t⁻¹ • z.1) x :=
   ⟨smoothAt_capParam .., by fun_prop, Eventually.of_forall fun _ => inv_smul_smul₀ h.ne' _⟩
 exact ⟨fun x _ => (u x).immersionAt, (show LeftInverse (fun z : complexTwoSpace => t⁻¹ • z.1) (capParam t) from fun x => (u x).leftInverse_apply).injective.injOn⟩

lemma on_circle_of_resolutionCylinder_eq_capParam (h : 0<t) {x z}
    (e : resolutionCylinder t x = capParam t z) :
    x.2 = 0 ∧ z = x.1.val := by
 rcases x with ⟨u, d⟩
 rw[←thickenedResolution_on_zeroSection] at e
 have m := congrArg Prod.snd e
 have n : d = 0 := by exact (smul_eq_zero.mp
     (show d • u.val = 0 by simpa [capParam, thickenedResolution] using m)).resolve_right (unitSphere.ne u)
 subst d
 exact ⟨rfl, by simpa [thickenedResolution, (smoothedAbs_radiusProfile h).valueAtZero, capParam, h.ne'] using
                      congrArg Prod.fst e.symm⟩

lemma norm_resolutionCylinder_le (h : 0<t) (x) :‖resolutionCylinder t x‖ ≤ |x.2|+t := by
 simp only [resolutionCylinder, Prod.norm_def, norm_smul, Real.norm_eq_abs, unitSphere.unit, mul_one]
 rw [abs_of_pos ((smoothedAbs_radiusProfile h).pos _)]
 exact max_le ((smoothedAbs_radiusProfile h).upperBound _) (le_add_of_nonneg_right h.le)
lemma norm_capParam_le (h : 0<t) {z} (u : z ∈ closedUnitDisk) : ‖capParam t z‖ ≤ t := by
 simp only [capParam, Prod.norm_def, norm_smul, Real.norm_eq_abs, norm_zero]
 rw[abs_of_pos h]
 exact max_le (by nlinarith [mem_closedUnitDisk_iff.mp u]) h.le

lemma resolutionCylinder_tendsto (u : unitCircle) :
   Tendsto (fun z : ℝ× openCylinder => resolutionCylinder z.1 z.2) (𝓝[>] 0 ×ˢ 𝓝 (u, 0)) (𝓝 0) := by
 have h : Tendsto (fun z : ℝ× openCylinder => |z.2.2|+z.1) (𝓝[>] 0 ×ˢ 𝓝 (u, 0)) (𝓝 0) := by
   have w : Tendsto (abs ∘ (Prod.snd : openCylinder → ℝ)) (𝓝 (u, 0)) (𝓝 0) := by simpa using ((continuous_abs.comp continuous_snd).tendsto ((u, 0) : openCylinder))
   conv => rhs; rw [←zero_add (0 : ℝ)]
   exact (w.comp tendsto_snd).add
      (tendsto_fst.mono_right nhdsWithin_le_nhds)
 apply squeeze_zero_norm' _ h
 exact (tendsto_fst.eventually self_mem_nhdsWithin).mono fun z e => norm_resolutionCylinder_le e z.2

lemma smoothedAbs_zero : smoothedAbs 0 = abs := by rw [smoothedAbs, dite_eq_right (not_lt.mpr le_rfl)]
@[simp] lemma resolutionCylinder_zero (u) : resolutionCylinder 0 (u, 0) = 0 := by simp[resolutionCylinder, smoothedAbs_zero]
lemma resolutionCylinder_of_cone {z : openCylinder} (h : 0<t) (v : t ≤|z.2|) :
    resolutionCylinder t z = resolutionCylinder 0 z := by
  simp [resolutionCylinder, (smoothedAbs_radiusProfile h).agreesOutside _ v, smoothedAbs_zero]

def diagonalCoordinates (z : complexTwoSpace) : complexTwoSpace := ((z.1+z.2)/2, (z.1-z.2)/2)
lemma diagonalCoordinates_localDiffeoAt (x : complexTwoSpace) :
    LocalDiffeoAt diagonalCoordinates x := by
   exact (show LeftInverseGerm diagonalCoordinates (fun z => (z.1+z.2, z.1-z.2)) x from
     ⟨by unfold diagonalCoordinates; fun_prop (disch := norm_num),
       by fun_prop, Eventually.of_forall fun z => by
         simp only [Function.comp_apply, diagonalCoordinates]
         apply Prod.ext<;> simp only [id_eq] <;>ring⟩).immersionAt.localDiffeoAt_of_dim_eq (by simp)
@[simp] lemma diagonalCoordinates_zero : diagonalCoordinates 0 = 0 := by simp[diagonalCoordinates]
lemma diagonalCoordinates_right {d : ℝ} (u) (h : 0 ≤ d) : diagonalCoordinates
    (resolutionCylinder 0 (u, d)) = (d • u.val, 0) := by
  simp [resolutionCylinder, diagonalCoordinates, smoothedAbs_zero, abs_of_nonneg h]
lemma diagonalCoordinates_left {d : ℝ} (u) (h : d ≤ 0) : diagonalCoordinates
    (resolutionCylinder 0 (u, d)) = (0,-d • u.val) := by
  simp [resolutionCylinder, diagonalCoordinates, smoothedAbs_zero, abs_of_nonpos h]; ring

end DifferentialTopology.Handles

end

end

end OAI
