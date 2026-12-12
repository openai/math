import OAI.Geometry.Manifold.RadialOrientation
import OAI.Geometry.Skein.FramedDisk.Shrinking
import OAI.Geometry.Skein.FramedDisk.SmoothFamilies
import OAI.Geometry.Skein.PhaseLifting

/-!
Smooth disk placements carry centers and derivative frames. The axis-aligned placements are
described by the centers and scales of little disks.
-/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open CouponArray FramedFamily
open scoped ContDiff _root_.Manifold

abbrev unitBall := Metric.ball (0 : Axis) 1

abbrev interiorModel := diskCylinder.inside.toOpenManifold

abbrev LinearFrame := Axis ≃L[ℝ] Axis

lemma unitBall_open : IsOpen unitBall := Metric.isOpen_ball

lemma reaches_iff (z) : z ∈ range coords ↔ z ∈ unitBall := by
  rw [unitBall, reaches, Metric.mem_ball, dist_zero_right]

lemma coords_mem (x) : coords x ∈ unitBall := (reaches_iff _).mp (mem_range_self ..)

lemma zero_in : (0 : Axis) ∈ unitBall := Metric.mem_ball_self one_pos

def fromCoords : Axis → Interior :=
  letI : Nonempty Interior := ⟨center⟩
  invFun coords

lemma fromCoords_coords (x) : fromCoords (coords x) = x :=
  letI : Nonempty Interior := ⟨center⟩
  leftInverse_invFun embedded.injective _

lemma fromCoords_zero : fromCoords 0 = center := center_zero ▸ fromCoords_coords _

lemma coords_fromCoords {z} (m : z ∈ unitBall) : coords (fromCoords z) = z := by
  obtain ⟨x, rfl⟩ := (reaches_iff _).mpr m
  rw [fromCoords_coords]

private def toAxis : Diffeo (pairModel Plane ℝ) (vec Axis) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    SmoothAt.global (A := pairModel Plane ℝ) (B := vec Axis) (f := id)
      (fun _ => smoothAt_fst.prodVec smoothAt_snd)
  contMDiff_invFun :=
    SmoothAt.global (B := pairModel Plane ℝ) (A := vec Axis) (f := id)
      (fun _ => (smooth_of_open contDiff_fst.contDiffOn univ_mem).pair
        (smooth_of_open contDiff_snd.contDiffOn univ_mem))

lemma here_coords (x : Interior) : LocalDiffeoAt interiorModel (vec Axis) coords x :=
  have a := localDiffeoAt_val (A := (Manifold.Collars.euclidean 2).toOpenManifold) _ x.1
  have b : LocalDiffeoAt openBand R Subtype.val x.2 :=
    Manifold.Orientation.positive_band_val.regular x.2
  (localDiffeoAt_diffeo toAxis (coords x)).comp (A := interiorModel) (B := pairModel Plane ℝ)
    (C := vec Axis)
    (f := coords) (g := id) (x := x)
    (a.prod b)

lemma here_fromCoords {z} (m : z ∈ unitBall) :
    LocalDiffeoAt (vec Axis) interiorModel fromCoords z := by
  obtain ⟨x, rfl⟩ := (reaches_iff _).mpr m
  exact (here_coords x).of_left (Eventually.of_forall fromCoords_coords)

lemma interior_preconnected : IsPreconnected (univ : Set Interior) := by
  have e : fromCoords '' unitBall = univ :=
    eq_univ_of_forall fun x => ⟨coords x, coords_mem x, fromCoords_coords x⟩
  rw [← e]
  exact (convex_ball _ _).isPreconnected.image _
    (fun _ m => (here_fromCoords m).continuous.continuousWithinAt)

private theorem dim_axis : Module.finrank ℝ Axis = 3 := by simp [Axis, Plane]

private abbrev B₀ := Module.finBasisOfFinrankEq ℝ Axis dim_axis

private abbrev sq := Manifold.Orientation.VectorSpace Axis dim_axis

private lemma coords_sign :
    Manifold.Orientation.PreservesOrientation diskCylinder.inside.orientation
      (Manifold.Orientation.basisOrientation B₀) coords ∨ Manifold.Orientation.PreservesOrientation
      diskCylinder.inside.orientation.neg (Manifold.Orientation.basisOrientation B₀) coords := by
  let h : LocalDiffeoAt interiorModel sq coords center := here_coords _
  let o := (Manifold.Orientation.basisOrientation B₀).field (coords center)
  let t := map (AtlasOrientation.derivativeEquiv h) _ (diskCylinder.inside.orientation.field center)
  have k := Orientation.eq_or_eq_neg t o (by rw [Fintype.card_fin]; exact dim_axis.symm)

  have all (v : Orientation.Field sq) (s : Manifold.Orientation.PreservesOrientationAt
        diskCylinder.inside.orientation v coords center) :
      Manifold.Orientation.PreservesOrientation diskCylinder.inside.orientation v coords :=
    Manifold.Orientation.positive_of fun _ => s.extend interior_preconnected (fun _ _ => here_coords _) trivial trivial
  exact k.imp (fun e => all _ ⟨h, e⟩) (fun e => (all (Manifold.Orientation.basisOrientation B₀).neg
        ⟨h, e⟩).negL)

def coordMap (e : BoxPlacement) : Axis → Axis := coords ∘ e.f ∘ fromCoords

lemma coordMap_coords (e : BoxPlacement) (x) : coordMap e (coords x) = coords (e.f x) := by
  unfold coordMap; rw [comp_apply, comp_apply, fromCoords_coords]

lemma coordMap_mem (e : BoxPlacement) (z) : coordMap e z ∈ unitBall := coords_mem _

lemma coordMap_cat (e f : BoxPlacement) : coordMap (e.comp f) = coordMap f ∘ coordMap e :=
  funext fun _ => (coordMap_coords f _).symm

private lemma coordMap_pos (e : BoxPlacement) {z} (m : z ∈ unitBall) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.basisOrientation B₀)
      (Manifold.Orientation.basisOrientation B₀) (coordMap e) z := by
  obtain ⟨x, rfl⟩ := (reaches_iff _).mpr m
  have s : coordMap e ∘ coords = coords ∘ e.f := funext (coordMap_coords e)
  rcases coords_sign with p|p
  · exact (p.pointwise x).of_comp_right (s.symm ▸ (e.preservesOrientation.comp p).pointwise x)
  · exact (p.pointwise x).of_comp_right (s.symm ▸ (e.preservesOrientation.neg.comp p).pointwise x)

lemma here_coordMap (e : BoxPlacement) {z} (m : z ∈ unitBall) :
    LocalDiffeoAt (vec Axis) (vec Axis) (coordMap e) z := (coordMap_pos e m).regular

def derivEquiv (e : BoxPlacement) (x : Interior) : LinearFrame :=
  AtlasOrientation.derivativeEquiv (coordMap_pos e (coords_mem x)).regular

lemma derivEquiv_pos (e : BoxPlacement) (x) :
    0 < (cl (derivEquiv e x)).toLinearMap.det :=
  (B₀.orientation_comp_linearEquiv_eq_iff_det_pos (derivEquiv e x).toLinearEquiv).mp
    ((Manifold.Orientation.RightFirst.shift_basis B₀ (derivEquiv e x)).symm.trans
        (coordMap_pos e (coords_mem x)).preserves)

lemma derivEquiv_eq (e : BoxPlacement) (x) :
    cl (derivEquiv e x) = fderiv ℝ (coordMap e) (coords x) :=
  d_self ..

lemma derivEquiv_diff (e : BoxPlacement) (x) :
    HasFDerivAt (coordMap e) (cl (derivEquiv e x)) (coords x) := by
  rw [derivEquiv_eq]
  exact (((smoothAt_self_iff ..).mp (here_coordMap e
          (coords_mem x)).smoothAt).self_of_nhds.differentiableAt
    (by simp)).hasFDerivAt

lemma linearFrame_ext {A B : LinearFrame} (h : cl A = cl B) : A = B :=
  let k := DFunLike.congr_fun h
  DFunLike.ext _ _ k

lemma derivEquiv_cat (e f : BoxPlacement) (x) :
    derivEquiv (e.comp f) x = derivEquiv f (e.f x) * derivEquiv e x := by
  have d := derivEquiv_diff f (e.f x)
  rw [← coordMap_coords e] at d
  apply linearFrame_ext
  rw [derivEquiv_eq, coordMap_cat]
  exact (d.comp _ (derivEquiv_diff e x)).fderiv

lemma derivEquiv_refl (x) : derivEquiv (.refl _) x = 1 :=
  mul_left_cancel (a := derivEquiv (.refl _) x) (by
    rw [mul_one]; exact (derivEquiv_cat (.refl _) (.refl _) x).symm)

variable {P Q : Topology.Prism}

def SmoothPlacementFamily (e : P → BoxPlacement) : Prop :=
  SmoothFamilyOn unitBall (fun p => coordMap (e p))

def SmoothInteriorMap (x : P → Interior) : Prop := PiecewiseSmooth (coords ∘ x)

lemma SmoothInteriorMap.const (x) : SmoothInteriorMap (fun _ : P => x) := PiecewiseSmooth.const _

namespace SmoothPlacementFamily
variable {e f : P → BoxPlacement}

lemma smoothFamilyOn (h : SmoothPlacementFamily e) :
    SmoothFamilyOn unitBall (fun p => coordMap (e p)) := h

lemma pull (h : SmoothPlacementFamily e) (r : Q ⟶ P) :
    SmoothPlacementFamily (fun q => e (r q)) := h.smoothFamilyOn.pull r

lemma cat (h : SmoothPlacementFamily e) (k : SmoothPlacementFamily f) :
    SmoothPlacementFamily (fun p => (e p).comp (f p)) := by
  unfold SmoothPlacementFamily; simp only [coordMap_cat]
  exact k.smoothFamilyOn.compParam h.smoothFamilyOn fun _ _ _ => coordMap_mem ..

lemma refl : SmoothPlacementFamily (fun _ : P => .refl _) :=
  SmoothFamilyOn.space.cong_open unitBall_open (fun _ _ m => (coords_fromCoords m).symm)

lemma eval_smoothInteriorMap (h : SmoothPlacementFamily e) {x : P → Interior} (k : SmoothInteriorMap x) :
    SmoothInteriorMap (fun p => (e p).f (x p)) := by
  have a := h.smoothFamilyOn.eval (g := fun p => coords (x p)) k (fun _ => coords_mem _)
  simp only [coordMap_coords] at a
  exact a

lemma jets (h : SmoothPlacementFamily e) {x : P → Interior} (k : SmoothInteriorMap x) :
    SmoothLinearEquivs (fun p => derivEquiv (e p) (x p)) := by
  unfold SmoothLinearEquivs; simp only [derivEquiv_eq]
  exact h.smoothFamilyOn.deriv.eval k fun _ => coords_mem _

end SmoothPlacementFamily

variable {ι : Type} {b : P → ι → Background .bare diskCylinder}
  {c : P → Background .bare diskCylinder}

lemma op_smoothPlacementFamily {f : ∀ p, Insertion (b p) (c p)} (h : InsertionPlot f) (i : ι) :
    SmoothPlacementFamily (fun p => (f p).placements i) := by
  refine (retractParam_spec.insertionPlot.mp h).mono fun q g p mp z mz => ?_
  have m : (p, z) ∈ paramCylinder q.v := mp
  let r : P.E × Axis → P.E × Interior := fun x => (x.1, fromCoords x.2)
  have hr : SmoothAt (pairModel P.E Axis) ((vec P.E).prod interiorModel) r (p, z) :=
    smoothAt_fst.pair ((here_fromCoords mz).smoothAt.comp smoothAt_snd)
  have k := g.smooth i (r (p, z)) mp
  exact (here_coords _).smoothAt.compOn
    (k.comp (A := pairModel P.E Axis) (B := (vec P.E).prod interiorModel) (f := r) hr.smoothGermWithin m (eventually_mem_set.mpr self_mem_nhdsWithin))
    m

open OAI.Topology.Prism

def radialScale (x : Interior) (t : interval) : Interior :=
  fromCoords ((t.val : ℝ) • coords x)

lemma coords_radialScale (x : Interior) (t) :
    coords (radialScale x t) = ((t : interval).val : ℝ) • coords x := by
  apply coords_fromCoords
  rw [unitBall, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg t.prop.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.prop.2).trans_lt (norm_lt x)

lemma radialScale_zero (x) : radialScale x 0 = center := by
  unfold radialScale; change fromCoords ((0 : ℝ) • _) = _
  rw [zero_smul, fromCoords_zero]

lemma radialScale_one (x) : radialScale x 1 = x := by
  unfold radialScale; change fromCoords ((1 : ℝ) • _) = _
  rw [one_smul, fromCoords_coords]

lemma SmoothInteriorMap.radialScale {x : P → Interior} (h : SmoothInteriorMap x)
    (t : P ⟶ interval) :
    SmoothInteriorMap (fun p => radialScale (x p) (t p)) := by
  unfold SmoothInteriorMap
  simp only [Function.comp_def, coords_radialScale]
  exact (PiecewiseSmooth.via t).smul h

abbrev FramePath := interval → LinearFrame

abbrev FramingPaths := Interior → FramePath

def composeFramings (e : BoxPlacement) (a b : FramingPaths) : FramingPaths :=
  fun x t => b (e.f x) t * a x t

/-- A family of frames from identity to slot derivative. -/
structure FramedFamily (e : P → BoxPlacement) (a : P → FramingPaths) : Prop where
  smoothPlacementFamily : SmoothPlacementFamily e
  start (p x) : a p x 0 = 1
  finish (p x) : a p x 1 = derivEquiv (e p) x
  view {Q : Topology.Prism} (r : Q ⟶ P) (t : Q ⟶ interval) {x : Q → Interior} :
    SmoothInteriorMap x → SmoothLinearEquivs (fun q => a (r q) (x q) (t q))

namespace FramedFamily
variable {e f : P → BoxPlacement} {a b : P → FramingPaths}

lemma cat (h : FramedDisk.FramedFamily e a) (k : FramedDisk.FramedFamily f b) :
    FramedDisk.FramedFamily (fun p => (e p).comp (f p)) (fun p => composeFramings (e p) (a p)
        (b p)) where
  smoothPlacementFamily := h.smoothPlacementFamily.cat k.smoothPlacementFamily
  start p x := by rw [composeFramings,h.start,k.start,mul_one]
  finish p x := by rw [composeFramings,h.finish,k.finish,derivEquiv_cat]
  view r t _ i := (k.view r t ((h.smoothPlacementFamily.pull r).eval_smoothInteriorMap i)).mul (h.view r t i)

lemma refl : FramedDisk.FramedFamily (fun _ : P => .refl _) 1 where
  smoothPlacementFamily := .refl
  start _ _ := rfl
  finish _ x := (derivEquiv_refl x).symm
  view _ _ _ _ := .const _

lemma pull (h : FramedDisk.FramedFamily e a) (r : Q ⟶ P) :
    FramedDisk.FramedFamily (fun q => e (r q)) (fun q => a (r q)) where
  smoothPlacementFamily := h.smoothPlacementFamily.pull r
  start q x := h.start (r q) x
  finish q x := h.finish (r q) x
  view s t _ i := h.view (s ≫ r) t i

lemma exists_of (h : SmoothPlacementFamily e) :
    ∃ a, FramedDisk.FramedFamily e a := by
  let J := derivEquiv (e P.point) center
  obtain ⟨g, c, d, k⟩ := SmoothLinearEquivs.path J (derivEquiv_pos ..)
  refine ⟨fun p x t => derivEquiv (e (P.interpolation P.point p t)) (radialScale x t) * J⁻¹ * g t,
    h, ?_, ?_, ?_⟩

  · intro p x; rw [interpolation_zero, radialScale_zero, c, mul_one]
    exact mul_inv_cancel _
  · intro p x; rw [interpolation_one, radialScale_one, d, mul_assoc, inv_mul_cancel, mul_one]
  · intro Q r t x i
    exact (((h.pull (interpolationMap (const _ P.point) r t)).jets (i.radialScale t)).mul
      (.const (J⁻¹))).mul (k.pull t)

end FramedFamily

/-- Frame decoration. -/
def framedPlacements : Decorations (diskCylinderSignatures .bare) where
  Tag := FramingPaths
  one := 1
  composeTags := composeFramings
  composeTags_one _ a := funext fun x => funext fun t => one_mul (a x t)
  one_composeTags _ a := funext fun x => funext fun t => mul_one (a x t)
  composeTags_assoc _ _ _ _ _ := funext fun _ => funext fun _ => mul_assoc _ _ _
  Ok := FramedDisk.FramedFamily
  ok_one _ _ := .refl
  ok_composeTags := FramedFamily.cat
  ok_pull := FramedFamily.pull

abbrev LogScales := ℝ × ℝ

abbrev MatrixEnd := Axis →L[ℝ] Axis

private def horizontalProj : MatrixEnd :=
  (ContinuousLinearMap.fst ℝ Plane ℝ).prod 0

private def verticalProj : MatrixEnd :=
  (0 : Axis →L[ℝ] Plane).prod (ContinuousLinearMap.snd ℝ Plane ℝ)

private def scaleEnd (d : LogScales) : MatrixEnd :=
  Real.exp d.1 • horizontalProj + Real.exp d.2 • verticalProj

private lemma scaleEnd_apply (d : LogScales) (z : Axis) :
    scaleEnd d z = (Real.exp d.1 • z.1, Real.exp d.2 • z.2) := by
  change (_ : ℝ) • (z.1, (0 : ℝ)) + (_ : ℝ) • ((0 : Plane), z.2) = _
  apply Prod.ext <;> simp

private lemma scaleEnd_add (a b : LogScales) (z : Axis) :
    scaleEnd (a + b) z = scaleEnd a (scaleEnd b z) := by
  simp only [scaleEnd_apply, Prod.fst_add, Prod.snd_add, Real.exp_add, mul_smul]

private lemma scaleEnd_zero (z) : scaleEnd 0 z = z := by
  simp [scaleEnd_apply]

def scaleEquiv (d : LogScales) : LinearFrame :=
  ContinuousLinearEquiv.equivOfInverse (scaleEnd d) (scaleEnd (-d))
    (fun z => by rw [← scaleEnd_add, neg_add_cancel, scaleEnd_zero])
    (fun z => by rw [← scaleEnd_add, add_neg_cancel, scaleEnd_zero])

lemma scaleEquiv_apply (d) (z) :
    scaleEquiv d z = (Real.exp d.1 • z.1, Real.exp d.2 • z.2) :=
  scaleEnd_apply ..

lemma scaleEquiv_add (a b) : scaleEquiv (a + b) = scaleEquiv a * scaleEquiv b :=
  DFunLike.ext _ _ (scaleEnd_add a b)

lemma scaleEquiv_zero : scaleEquiv 0 = 1 := DFunLike.ext _ _ scaleEnd_zero

lemma PiecewiseSmooth.scaleEquiv {d : P → LogScales} (h : PiecewiseSmooth d) :
    SmoothLinearEquivs (fun p => scaleEquiv (d p)) :=
  h.post scaleEnd ((contDiff_fst.exp.smul contDiff_const).add
      (contDiff_snd.exp.smul contDiff_const))

private def horizontalUnit : Plane := (exists_norm_eq Plane zero_le_one).choose

private lemma horizontalUnit_norm : ‖horizontalUnit‖ = 1 :=
  (exists_norm_eq Plane zero_le_one).choose_spec

private def logNorm (z : Axis) : ℝ :=
  Real.log (‖z.1‖ ^ 2 + z.2 ^ 2) / 2

private lemma logNorm_piecewiseSmooth {f : P → Axis} (h : PiecewiseSmooth f) (m : ∀ p, f p ≠ 0) :
    PiecewiseSmooth (fun p => logNorm (f p)) := by
  refine h.postOn logNorm (U := {0}ᶜ) ?_ (fun p => isOpen_compl_singleton.mem_nhds (m p))
  unfold logNorm
  refine ContDiffOn.div_const (ContDiffOn.log ?_ ?_) _
  · exact ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow _)).contDiffOn
  · rintro ⟨x, y⟩ hm e
    exact hm (Prod.ext
      (norm_eq_zero.mp (sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg
        (sq_nonneg _) (sq_nonneg _)).mp e).1))
      (sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg
        (sq_nonneg _) (sq_nonneg _)).mp e).2))

/-- Smooth projection to positive diagonal (in log coordinates). -/
def logNorms (A : LinearFrame) : LogScales :=
  (logNorm (A (horizontalUnit, 0)), logNorm (A (0, 1)))

lemma logNormsScaleEquiv (d : LogScales) : logNorms (scaleEquiv d) = d := by
  apply Prod.ext
  · change logNorm _ = _
    rw [scaleEquiv_apply]
    simp only [logNorm, smul_zero, norm_smul, horizontalUnit_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [zero_pow (by decide), add_zero, Real.log_pow, Real.log_exp]
    push_cast; ring
  · change logNorm _ = _
    rw [scaleEquiv_apply]
    simp only [logNorm, smul_zero, smul_eq_mul, mul_one, norm_zero]
    rw [zero_pow (by decide), zero_add, Real.log_pow, Real.log_exp]
    push_cast; ring

lemma SmoothLinearEquivs.logNorms {f : P → LinearFrame} (h : SmoothLinearEquivs f) :
    PiecewiseSmooth (fun p => logNorms (f p)) := by
  refine (logNorm_piecewiseSmooth (h.eval (.const (horizontalUnit, 0))) ?_).pair
    (logNorm_piecewiseSmooth (h.eval (.const (0, 1))) ?_)
  · intro p hp
    have k := (f p).injective (hp.trans ((f p).map_zero).symm)
    have e : horizontalUnit = 0 := congrArg Prod.fst k
    exact zero_ne_one (show (0 : ℝ) = 1 by simpa [e] using horizontalUnit_norm)
  · intro p hp
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Prod.snd
      ((f p).injective (hp.trans ((f p).map_zero).symm)))

def centerScales (e : BoxPlacement) : LogScales := logNorms (derivEquiv e center)

lemma SmoothPlacementFamily.centerScales {e : P → BoxPlacement} (h : SmoothPlacementFamily e) :
    PiecewiseSmooth (fun p => centerScales (e p)) :=
  (h.jets (.const center)).logNorms

def AgreesAffineAt (e : BoxPlacement) (d : LogScales) (z : Axis) : Prop :=
  coordMap e z = coordMap e 0 + scaleEquiv d z

def AxisAligned (e : BoxPlacement) : Prop :=
  ∀ z ∈ unitBall, AgreesAffineAt e (centerScales e) z

variable {e f : BoxPlacement} {d : LogScales}

lemma agreesAffineAt_derivEquiv (x) (h : ∀ᶠ z in 𝓝 (coords x), AgreesAffineAt e d z) :
    derivEquiv e x = scaleEquiv d :=
  linearFrame_ext ((derivEquiv_diff e x).unique
    (((cl (scaleEquiv d)).hasFDerivAt.const_add (coordMap e 0)).congr_of_eventuallyEq h))

lemma agreesAffineAt_centerScales (h : ∀ᶠ z in 𝓝 0, AgreesAffineAt e d z) : centerScales e = d := by
  have k : derivEquiv e center = scaleEquiv d := agreesAffineAt_derivEquiv _ (by rw [center_zero]; exact h)
  rw [centerScales, k, logNormsScaleEquiv]

lemma axisAligned_of (h : ∀ z ∈ unitBall, AgreesAffineAt e d z) :
    AxisAligned e ∧ centerScales e = d := by
  have k :=
    agreesAffineAt_centerScales ((eventually_mem_set.mpr (unitBall_open.mem_nhds zero_in)).mono h)
  unfold AxisAligned
  exact ⟨k.symm ▸ h, k⟩

lemma AxisAligned.derivEquiv (h : AxisAligned e) (x) :
    derivEquiv e x = scaleEquiv (centerScales e) :=
  agreesAffineAt_derivEquiv x ((eventually_mem_set.mpr (unitBall_open.mem_nhds (coords_mem x))).mono
      h)

lemma labelInjective_cat (h : AxisAligned e) (k : ∀ z ∈ unitBall, AgreesAffineAt f (centerScales f)
      (coordMap e z)) :
    AxisAligned (e.comp f) ∧ centerScales (e.comp f) = centerScales f + centerScales e := by
  apply axisAligned_of
  intro z m
  unfold AgreesAffineAt
  rw [coordMap_cat, comp_apply, k _ m, h _ m, comp_apply, k _ zero_in, map_add, scaleEquiv_add,
      ← add_assoc]
  rfl

lemma AxisAligned.centerScales_cat (h : AxisAligned e) (k : AxisAligned f) :
    centerScales (e.comp f) = centerScales f + centerScales e :=
  (labelInjective_cat h (fun _ _ => k _ (coordMap_mem ..))).2

lemma centerScales_refl : centerScales (.refl _) = 0 := by
  rw [centerScales, derivEquiv_refl, ← scaleEquiv_zero, logNormsScaleEquiv]

lemma axisAligned_lines {u : LittleDisk Plane} {v : LittleDisk ℝ} (h : HasFactors e u v) :
    AxisAligned e := by
  let d : LogScales := (Real.log u.r, Real.log v.r)
  have a (z) (m : z ∈ unitBall) : coordMap e z = (u.c, v.c) + scaleEquiv d z := by
    rw [scaleEquiv_apply, show Real.exp d.1 = _ from Real.exp_log u.pos,
      show Real.exp d.2 = _ from Real.exp_log v.pos]
    obtain ⟨x, rfl⟩ := (reaches_iff _).mpr m
    rw [coordMap_coords]
    exact Prod.ext (h x).1 (h x).2
  exact (axisAligned_of (d := d) (fun z m => by
    unfold AgreesAffineAt; rw [a z m, a 0 zero_in, map_zero, add_zero])).1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma littleDisk_bound [Nontrivial E] (a : Homothety E)
    (h : ∀ x, ‖x‖ < 1 → ‖a.f x‖ < 1) :
    ‖a.c‖ + a.r ≤ 1 := by
  obtain ⟨x, m, e⟩ := a.max_norm_f
  rw [← e]
  have hx : x ∈ closure (Metric.ball 0 1) := by
    rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_zero_right, m]
  have c : Continuous a.f := continuous_const.add (continuous_const.smul continuous_id)
  exact closure_minimal (t := {x | ‖a.f x‖ ≤ 1})
    (fun x i => (h x (by rwa [Metric.mem_ball, dist_zero_right] at i)).le)
    (isClosed_le c.norm continuous_const) hx

open OAI.Topology.AffinePlot

lemma littleDisk_piecewiseSmooth (a : P → LittleDisk E) :
    (LittleDisk.plot E).IsPlot a ↔ PiecewiseSmooth (fun p => (a p).c) ∧ PiecewiseSmooth
      (fun p => (a p).r) := by
  have k : (LittleDisk.plot E).IsPlot a ↔
      (LittleDisk.plot E).Piecewise (a ∘ retractParam P) P.s :=
    ⟨fun h => h.piecewise (fun p => congrArg a (retractParam_spec p)),
     fun h => ⟨_, h, fun p => congrArg a (retractParam_spec p)⟩⟩
  rw [k]
  constructor
  · intro h
    have i := h.cover
    exact ⟨i.mono fun _ g p m => (g p m).c, i.mono fun _ g p m => (g p m).r⟩
  · rintro ⟨hc, hr⟩
    exact Piecewise.of_cover P.cell ((hc.and hr).mono fun _ ⟨c, r⟩ p m => ⟨c p m, r p m⟩)

end

lemma unitBall_iff (z : Axis) : z ∈ unitBall ↔ ‖z.1‖ < 1 ∧ ‖z.2‖ < 1 := by
  rw [unitBall, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]

lemma SmoothPlacementFamily.rect {e : P → BoxPlacement} (h : SmoothPlacementFamily e)
    (k : ∀ p, AxisAligned (e p)) :
    Rectangular e := by
  let u (p) : Homothety Plane :=
    ⟨(coordMap (e p) 0).1, Real.exp (FramedDisk.centerScales (e p)).1, Real.exp_pos _⟩
  let v (p) : Homothety ℝ :=
    ⟨(coordMap (e p) 0).2, Real.exp (FramedDisk.centerScales (e p)).2, Real.exp_pos _⟩
  have a (p) (z) (m : z ∈ unitBall) :
      coordMap (e p) z = ((u p).f z.1, (v p).f z.2) := by rw [k p z m,scaleEquiv_apply]; rfl
  have i (p) (x : Plane) (y : ℝ) (mx : ‖x‖ < 1) (my : ‖y‖ < 1) :
      ‖(u p).f x‖ < 1 ∧ ‖(v p).f y‖ < 1 := by
    have q := coordMap_mem (e p) (x, y)
    rw [a p (x, y) ((unitBall_iff _).mpr ⟨mx, my⟩)] at q
    exact (unitBall_iff ((u p).f x, (v p).f y)).mp q
  let U (p) : LittleDisk Plane := ⟨u p, littleDisk_bound _ (fun x m => (i p x 0 m (by simp)).1)⟩
  let V (p) : LittleDisk ℝ := ⟨v p, littleDisk_bound _ (fun y m => (i p 0 y (by simp) m).2)⟩

  have c := h.smoothFamilyOn.eval_const zero_in
  refine ⟨⟨U, (littleDisk_piecewiseSmooth _).mpr ⟨c.fst,
          h.centerScales.fst.post _ Real.contDiff_exp⟩⟩,
    ⟨V, (littleDisk_piecewiseSmooth _).mpr ⟨c.snd, h.centerScales.snd.post _ Real.contDiff_exp⟩⟩, ?_⟩
  intro p x
  have q := a p _ (coords_mem x)
  rw [coordMap_coords] at q
  exact ⟨congrArg Prod.fst q, congrArg Prod.snd q⟩

lemma smoothPlacementFamily_axisAligned {e : P → BoxPlacement} (h : Rectangular e) :
    SmoothPlacementFamily e ∧ ∀ p, AxisAligned (e p) := by
  obtain ⟨u, v, k⟩ := h
  refine ⟨?_, fun p => axisAligned_lines (k p)⟩
  have space : SmoothFamilyOn unitBall (fun _ : P => fun z => z) := SmoothFamilyOn.space
  obtain ⟨a, b⟩ := (littleDisk_piecewiseSmooth _).mp u.pp
  obtain ⟨c, d⟩ := (littleDisk_piecewiseSmooth _).mp v.pp
  have hu : SmoothFamilyOn unitBall (fun p z => (u.get p).f z.1) :=
    (SmoothFamilyOn.base a).add ((SmoothFamilyOn.base b).smul (space.post _ contDiff_fst))
  have hv : SmoothFamilyOn unitBall (fun p z => (v.get p).f z.2) :=
    (SmoothFamilyOn.base c).add ((SmoothFamilyOn.base d).smul (space.post _ contDiff_snd))
  refine (hu.pair hv).cong_open unitBall_open ?_
  intro p z m
  obtain ⟨x, rfl⟩ := (reaches_iff _).mpr m
  rw [coordMap_coords]
  exact (Prod.ext (k p x).1 (k p x).2).symm

end

end OAI.Geometry.Skein.FramedDisk
