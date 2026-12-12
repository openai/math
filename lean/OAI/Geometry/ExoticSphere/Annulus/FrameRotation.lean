import OAI.Geometry.Skein.ColoredLinks

/-!
Rotation interpolates between a frame and its negative and relates their charges.
-/

/-! Half-turn isotope on a compact sheet. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Annulus.BandDuality.NegatedFrame
open Set Function Filter _root_.Topology
open Manifold.Gluing Skein.TangleCategory Skein.FramedFamily Skein Skein.FramedCurve
open Skein.SeparatingCut.Phases
open scoped ContDiff

variable {n : ℕ} {M : OpenManifold n}

def half (t : ℝ) := Complex.exp (↑t * (Real.pi * Complex.I))

def rotation (t : ℝ) : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2 :=
  inPlane.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ (half t)).comp
      inPlane.toContinuousLinearEquiv.toContinuousLinearMap)

lemma rotation_apply (t : ℝ) (v) : rotation t v = inPlane.symm (half t * inPlane v) := rfl

lemma rotation_zero (v) : rotation 0 v = v := by rw [rotation_apply,half,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    one_mul, inPlane.symm_apply_apply]

lemma rotation_one (v) : rotation 1 v = -v := by
  rw [rotation_apply, half, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I, neg_one_mul, map_neg,
    inPlane.symm_apply_apply]

lemma rotation_bij (t : ℝ) : Bijective (rotation t) :=
  inPlane.symm.bijective.comp ((show Bijective (half t * ·) from
    ⟨fun _ _ => mul_left_cancel₀ (Complex.exp_ne_zero _),
      fun y => ⟨(half t)⁻¹ * y, mul_inv_cancel_left₀ (Complex.exp_ne_zero _) _⟩⟩).comp
    inPlane.bijective)

lemma rotation_cont : ContDiff ℝ ∞ (fun z : ℝ × Skein.Euclidean 2 => rotation z.1 z.2) := by
  simp_rw [rotation_apply]
  exact inPlane.symm.contDiff.comp
    ((show ContDiff ℝ ∞ (fun z : ℝ × Skein.Euclidean 2 => half z.1) from
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp).mul (inPlane.contDiff.comp contDiff_snd))

def rotateFrame (w : Frame M) (t : ℝ) : Frame M :=
  fun x => (rotation t).comp (w x)

lemma rotateFrame_zero (w : Frame M) : rotateFrame w 0 = w :=
  funext fun _ => DFunLike.ext _ _ fun _ => rotation_zero _

lemma rotateFrame_one (w : Frame M) : rotateFrame w 1 = -w :=
  funext fun _ => DFunLike.ext _ _ fun _ => rotation_one _

lemma rotateFrame_supp (w : Frame M) (t) : TangleCategory.support (rotateFrame w t) = TangleCategory.support w := by
  ext x
  apply not_congr
  constructor
  · intro h
    exact DFunLike.ext _ _ fun v =>
      (rotation_bij t).injective ((congrArg (fun f => f v) h).trans (map_zero _).symm)
  intro h
  rw [rotateFrame, h]
  exact DFunLike.ext _ _ fun v => map_zero (rotation t)

lemma rotateFrame_cut (s : Set ℝ) (w : Frame M) (z) (f)
    (h : DefinesFamilyAt R M s (fun _ => w) f z) :
    DefinesFamilyAt R M s (rotateFrame w) (fun y => rotation y.1 (f y)) z := by
  refine ⟨(smoothAt_fst.prodVec h.1).post _ rotation_cont _, ?_⟩
  filter_upwards [h.1.near, h.2] with y hy b m
  rw [show rotateFrame w y.1 y.2 ≠ 0 ↔ w y.2 ≠ 0 from Set.ext_iff.mp (rotateFrame_supp w y.1) y.2]
  change SmoothAt (R.prod M) (TangleCategory.Euclidean 2) f y at hy
  refine ⟨(map_eq_zero_iff _ (rotation_bij _).injective).trans (b m).1, fun c => ?_⟩
  obtain ⟨s', e⟩ := (b m).2 c
  exact ⟨(rotation_bij y.1).surjective.comp s', (hy.slice.d_post (rotation y.1)
    (TangleCategory.Euclidean 2).atlas.dim).trans (congrArg (rotation y.1).comp e)⟩

lemma rotateFrame_family (s : Set ℝ) {w : Frame M} (h : CompactFraming M w) :
    CompactFamily R M s (rotateFrame w) := by
  refine ⟨?_, _, h.compact, fun _ _ => (rotateFrame_supp ..).subset⟩
  intro z hz
  obtain ⟨f, c⟩ := (family_const (P := R) s h).1 z hz
  exact ⟨_, rotateFrame_cut _ _ _ f c⟩

lemma rotateFrame_tidy {w : Frame M} (h : CompactFraming M w) (t : ℝ) :
    CompactFraming M (rotateFrame w t) :=
  family_compactFraming (rotateFrame_family univ h) trivial

lemma tidy_neg {w : Frame M} (h : CompactFraming M w) : CompactFraming M (-w) :=
  rotateFrame_one w ▸ rotateFrame_tidy h 1

lemma move_neg {N : OpenManifold 3} {w : Frame N} (h : CompactFraming N w) :
    (ColoredLink.blueLink w h).Isotopic (ColoredLink.blueLink (-w) (tidy_neg h)) :=
  ⟨fun t => .blueLink _ (rotateFrame_tidy h t),
    ColoredLink.ext (rotateFrame_zero w) rfl, ColoredLink.ext (rotateFrame_one w) rfl,
    rotateFrame_family _ h, family_const _ (CompactFraming.zero _)⟩

lemma charge_neg [T2Space M.X] [LocallyCompactSpace M.X] [SecondCountableTopology M.X]
    {w : Frame M} (h : CompactFraming M w) :
    cohomologyClass M (-w) = cohomologyClass M w := by
  have e := cohomologyClass_path (rotateFrame_family univ h)
    (show Continuous (fun t : unitInterval => t.val) from continuous_subtype_val)
    (fun _ => trivial) 1 0
  change cohomologyClass M (rotateFrame w 1) = cohomologyClass M (rotateFrame w 0) at e
  rwa [rotateFrame_one, rotateFrame_zero] at e

end Annulus.BandDuality.NegatedFrame

end

end OAI.Geometry.ExoticSphere
