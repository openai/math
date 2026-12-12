import OAI.Geometry.ExoticSphere.Diagram.StrandTemplates

/-!
Affine boxes along an axis carry the local strands and preserve their vertical framing.
-/

/-! Axial affine slots. -/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

structure AxialBox where
  axialCenter : ℝ
  lateralCenter : ℝ
  halfLength : ℝ
  radius : ℝ
  halfLength_pos : 0 < halfLength
  radius_pos : 0 < radius

namespace AxialBox
variable (K : AxialBox)

/-- Positioning map. -/
def place (p : Solid) : Solid :=
  point (K.axialCenter+K.halfLength*p.1.1) (K.lateralCenter+K.radius*p.1.2) (K.radius*p.2)

def toLocal (p : Solid) : Solid :=
  point ((p.1.1-K.axialCenter)/K.halfLength) ((p.1.2-K.lateralCenter)/K.radius) (p.2/K.radius)

lemma pu : LeftInverse K.place K.toLocal := by
  rintro ⟨⟨x, y⟩, z⟩
  simp [place, toLocal, point, mul_div_cancel₀ _ K.halfLength_pos.ne',
      mul_div_cancel₀ _ K.radius_pos.ne']

lemma up : LeftInverse K.toLocal K.place := by
  rintro ⟨⟨x, y⟩, z⟩
  simp [place, toLocal, point, K.halfLength_pos.ne', K.radius_pos.ne']

lemma pos :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation K.place := by
  have p {r : ℝ} (h : 0 < r) (y : ℝ) :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation (fun x : ℝ => y+r*x) :=
    Manifold.Orientation.positive_real (by fun_prop) (by intro x; rw [(((hasDerivAt_id' x).const_mul r).const_add y).deriv, mul_one]; exact h)
  exact ((p K.halfLength_pos K.axialCenter).prod (p K.radius_pos K.lateralCenter)).neg.prod
    (show Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation (fun x : ℝ => K.radius*x) by simpa using p K.radius_pos 0)

lemma pos_toLocal :
    Manifold.Orientation.PreservesOrientation spaceOrientation spaceOrientation K.toLocal :=
  K.pos.inverse K.up K.pu.surjective

lemma normalCoord_place (p) :
    normalCoords (K.place p) = horizontalNormal K.lateralCenter + K.radius • normalCoords p := by
  rw [normalCoords, horizontalNormal, normalCoords, ← map_smul, ← map_add]
  simp [place]

lemma smoothAt (p) : SmoothAt ambientSpace ambientSpace K.place p :=
  LocalDiffeoAt.smoothAt (K.pos.regular p)

lemma normalCoord_d (p v) :
    normalCoords (derivAt ambientSpace ambientSpace K.place p v) = K.radius • normalCoords v := by
  rw [← d_normalCoords (K.place p), ← ContinuousLinearMap.comp_apply,
    ← (smoothAt_normalCoords _).d_comp (K.smoothAt p),
    show normalCoords ∘ K.place = _ from funext K.normalCoord_place]
  erw [(smoothAt_const (B := TangleCategory.Euclidean 2) _).d_add
      ((smoothAt_const (B := R) K.radius).smul (smoothAt_normalCoords _)),
    (smoothAt_const (B := R) K.radius).d_smul (smoothAt_normalCoords _), d_const, d_const]
  simp
  erw [d_normalCoords]

lemma axle_d (p v) :
    axisCoord (derivAt ambientSpace ambientSpace K.place p v) = K.halfLength * axisCoord v := by
  rw [← d_axisCoord (K.place p), ← ContinuousLinearMap.comp_apply,
    ← (smoothAt_axisCoord _).d_comp (K.smoothAt p)]
  erw [(smoothAt_const (B := R) K.axialCenter).d_add
      ((smoothAt_const (B := R) K.halfLength).smul (smoothAt_axisCoord _)),
    (smoothAt_const (B := R) K.halfLength).d_smul (smoothAt_axisCoord _), d_const, d_const]
  simp
  erw [d_axisCoord]
  exact Or.inl rfl

lemma d_vertical (p) :
    derivAt ambientSpace ambientSpace K.place p Diagram.vertical = K.radius • vertical := by
  apply extPoint
  · rw [K.axle_d]; change K.halfLength*0 = K.radius*0; simp
  · rw [K.normalCoord_d, normalCoords, normalCoords, ← map_smul]; rfl

abbrev dist (y : ℝ) (p : Solid) := ‖normalCoords p - horizontalNormal y‖

abbrev body := {p : Solid | |axisCoord p - K.axialCenter| ≤ K.halfLength ∧ dist K.lateralCenter p ≤ K.radius}

abbrev interior := {p : Solid | |axisCoord p - K.axialCenter| < K.halfLength ∧ dist K.lateralCenter p < K.radius}

lemma interior_sub : K.interior ⊆ K.body := fun _ k => ⟨k.1.le, k.2.le⟩

lemma place_dist (p) : dist K.lateralCenter (K.place p) = K.radius * ‖normalCoords p‖ := by
  rw [dist, K.normalCoord_place, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg K.radius_pos.le]

lemma place_depth (p) : |axisCoord (K.place p) - K.axialCenter| = K.halfLength * |axisCoord p| := by
  change |K.axialCenter+K.halfLength*_ - K.axialCenter| = _
  rw [add_sub_cancel_left, abs_mul, abs_of_pos K.halfLength_pos]
  rfl

lemma place_body (p) : K.place p ∈ K.body ↔ p ∈ barrel := by
  simp [body, barrel, K.place_depth, K.place_dist, mul_le_iff_le_one_right K.halfLength_pos,
      mul_le_iff_le_one_right K.radius_pos]

lemma place_interior (p) : K.place p ∈ K.interior ↔ p ∈ bore := by
  simp [interior, bore, K.place_depth, K.place_dist, mul_lt_iff_lt_one_right K.halfLength_pos,
      mul_lt_iff_lt_one_right K.radius_pos]

lemma body_eq : K.place '' barrel = K.body :=
  Set.ext <| K.pu.surjective.forall.mpr fun _ =>
    (K.up.injective.mem_set_image).trans (K.place_body _).symm

lemma interior_eq : K.place '' bore = K.interior :=
  Set.ext <| K.pu.surjective.forall.mpr fun _ =>
    (K.up.injective.mem_set_image).trans (K.place_interior _).symm

lemma dist_zero (p) : dist 0 p = ‖normalCoords p‖ := by
  rw [dist, horizontalNormal, zip2_zero, sub_zero]

lemma dist_point (x y z) : dist z (point x y 0) = |y-z| := by
  rw [dist, normalCoord_level, horizontalNormal, horizontalNormal, ← map_sub]
  simpa [horizontalNormal] using norm_y (y-z)

lemma dist_tri (y z p) : dist y p ≤ dist z p + |z-y| := by
  rw [← dist_point 0, dist, dist, dist, normalCoord_level]
  exact norm_sub_le_norm_sub_add_norm_sub ..

lemma compact_body : IsCompact K.body :=
  K.body_eq ▸ compact_barrel.image (continuous_iff_continuousAt.mpr
      fun p => (K.smoothAt p).continuous)

lemma open_interior : IsOpen K.interior :=
  K.interior_eq ▸ LocalDiffeoAt.isOpen_image _ open_bore (fun p _ => K.pos.regular p)

def Within (B : AxialBox) := B.body ⊆ K.interior

lemma within (B : AxialBox) (x : B.halfLength + |B.axialCenter - K.axialCenter| < K.halfLength)
    (y : B.radius + |B.lateralCenter - K.lateralCenter| < K.radius) : K.Within B :=
  fun _ m => ⟨(abs_sub_le _ B.axialCenter _).trans_lt ((add_le_add_left m.1 _).trans_lt x),
    (dist_tri _ B.lateralCenter _).trans_lt ((add_le_add_left m.2 _).trans_lt y)⟩

lemma disjoint (B : AxialBox) (x : K.halfLength + B.halfLength < |K.axialCenter - B.axialCenter|) :
    Disjoint K.body B.body :=
  Set.disjoint_left.mpr fun p m n =>
    x.not_ge ((abs_sub_le _ (axisCoord p) _).trans (add_le_add ((abs_sub_comm ..).trans_le m.1)
          n.1))

def subblock (B : AxialBox) : AxialBox :=
  ⟨(B.axialCenter-K.axialCenter)/K.halfLength, (B.lateralCenter-K.lateralCenter)/K.radius,
      B.halfLength/K.halfLength, B.radius/K.radius, div_pos B.halfLength_pos K.halfLength_pos,
      div_pos B.radius_pos K.radius_pos⟩

abbrev inset (B : AxialBox) : Inset :=
  let S := K.subblock B
  ⟨S.place, fun p _ => S.pos.pointwise p, S.up.injective.injOn⟩

lemma erase (B : AxialBox) (p) : K.place ((K.inset B).f p) = B.place p := by
  simp [place, ← add_assoc, subblock, point, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ K.halfLength_pos.ne', mul_div_cancel₀ _ K.radius_pos.ne']

lemma clear (B : AxialBox) (i : K.Within B) :
    (K.inset B).area ⊆ bore := by
  rintro _ ⟨p, m, rfl⟩
  rw [← K.place_interior, K.erase]
  exact i ((B.place_body p).mpr m)

lemma hole (B : AxialBox) (p) : p ∈ (K.inset B).slot ↔ K.place p ∈ B.interior := by
  constructor
  · rintro ⟨q, m, rfl⟩
    rw [K.erase, B.place_interior]
    exact m
  rw [← B.interior_eq]
  rintro ⟨q, m, e⟩
  exact ⟨q, m, K.up.injective ((K.erase B q).trans e)⟩

end AxialBox

variable {M : OpenManifold 3} {o : Orientation.Field M}

/-- Raw coordinates on an open block. -/
structure BoxChart (o : Orientation.Field M) (R : AxialBox) where
  f : Solid → M.X
  pos {p} : p ∈ R.interior → Manifold.Orientation.PreservesOrientationAt spaceOrientation o f p
  inj : InjOn f R.interior

namespace BoxChart
variable {R : AxialBox} (m : BoxChart o R) {A B : AxialBox}

abbrev read (w : Frame M) : BarrelFrame := pullFrame ambientSpace m.f w

lemma localDiffeomorph {p} (h : p ∈ R.interior) : LocalDiffeoAt ambientSpace M m.f p :=
  (m.pos h).regular

lemma supp_iff {p} (h : p ∈ R.interior) (w) :
    p ∈ TangleCategory.support (m.read w) ↔ m.f p ∈ TangleCategory.support w :=
  (m.localDiffeomorph h).supp_iff

abbrev band (i : R.Within B) : Chart o :=
  ⟨m.f ∘ B.place,
   fun p h => (B.pos.pointwise _).comp (m.pos (i ((B.place_body p).mpr h))),
   m.inj.comp B.up.injective.injOn (fun p h => i ((B.place_body p).mpr h))⟩

lemma area (i : R.Within B) : (m.band i).area = m.f '' B.body := by
  rw [← B.body_eq, image_image]; rfl

lemma slot (i : R.Within B) : (m.band i).slot = m.f '' B.interior := by
  rw [← B.interior_eq, image_image]; rfl

lemma mem_area {p} (i : R.Within B) (h : p ∈ R.interior) :
    m.f p ∈ (m.band i).area ↔ p ∈ B.body := by
  rw [m.area]
  refine ⟨?_, fun k => ⟨_, k, rfl⟩⟩
  rintro ⟨_, k, e⟩; exact m.inj (i k) h e ▸ k

lemma mem_slot {p} (i : R.Within B) (h : p ∈ R.interior) :
    m.f p ∈ (m.band i).slot ↔ p ∈ B.interior := by
  rw [m.slot]
  refine ⟨?_, fun k => ⟨_, k, rfl⟩⟩
  rintro ⟨_, k, e⟩; exact m.inj (i (B.interior_sub k)) h e ▸ k

lemma within (i : R.Within A) (j : R.Within B) (k : A.Within B) :
    (m.band j).area ⊆ (m.band i).slot := by
  rw [m.area, m.slot]; exact image_mono k

lemma sep (i : R.Within A) (j : R.Within B) (e : Disjoint A.body B.body) :
    Disjoint (m.band i).area (m.band j).area := by
  rw [m.area]
  exact Set.disjoint_left.mpr fun _ ⟨_, a, t⟩ b =>
    Set.disjoint_left.mp e a ((m.mem_area j (i a)).mp (t ▸ b))

lemma comp (i : R.Within A) (j : R.Within B) :
    (m.band i).f ∘ (A.inset B).f = (m.band j).f :=
  funext fun p => congrArg m.f (A.erase B p)

lemma trace (i : R.Within B) (w) {p} (h : B.place p ∈ R.interior) :
    (m.band i).read w p = pullFrame (B := ambientSpace) ambientSpace B.place (m.read w) p :=
  ((B.smoothAt p).pullFrame_comp (m.localDiffeomorph h).smoothAt w).symm

lemma trace_supp (i : R.Within B) (w) {p} (h : p ∈ barrel) :
    p ∈ TangleCategory.support ((m.band i).read w) ↔ B.place p ∈ TangleCategory.support (m.read w) :=
  ((m.band i).regular h).supp_iff.trans (m.supp_iff (i ((B.place_body p).mpr h)) w).symm

lemma trace_vertical (i : R.Within B) (w) {p} (h : p ∈ barrel)
    (s : 0 < m.read w (B.place p) Diagram.vertical 0) :
    0 < (m.band i).read w p Diagram.vertical 0 := by
  rw [m.trace _ _ (i ((B.place_body p).mpr h))]
  change 0 < m.read w _ (derivAt _ _ _ _ _) 0
  rw [B.d_vertical, map_smul]
  exact mul_pos B.radius_pos s

end BoxChart

namespace AxialBox
variable {B : AxialBox}

lemma planar {p} : (B.place p).2 = 0 ↔ p.2 = 0 := mul_eq_zero_iff_left B.radius_pos.ne'

lemma inset_vertical (A B : AxialBox) (p : Solid) (h : p.2 = 0) :
    ((A.inset B).f p).2 = 0 ∧
      ∃ r : ℝ, 0 < r ∧ derivAt ambientSpace ambientSpace (A.inset B).f p Diagram.vertical =
        r • vertical :=
  ⟨planar.mpr h, _, (A.subblock B).radius_pos, (A.subblock B).d_vertical p⟩

end AxialBox
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
