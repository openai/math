import OAI.Geometry.ExoticSphere.Diagram.LocalExchange
import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.FramedFamily.TubularCoordinates
import OAI.Geometry.Skein.SignedDisk.Closure

/-!
Boundary germs and disjoint slots specify how framed disk tangles fit into a barrel.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

abbrev BarrelFrame := Frame ambientSpace

def axisCoord : Solid → ℝ := fun p => p.1.1

def normalCoords : Solid → Skein.Euclidean 2 := fun p => zip2 (p.1.2, p.2)

abbrev barrel : Set Solid := {p | |axisCoord p| ≤ 1 ∧ ‖normalCoords p‖ ≤ 1}

abbrev bore : Set Solid := {p | |axisCoord p| < 1 ∧ ‖normalCoords p‖ < 1}

abbrev rim := barrel \ bore

def chamberCoords (p : Manifold.Collars.DiskPoint × Band) : Solid :=
  ((p.2.val, p.1.val 0), p.1.val 1)

structure Boundary extends SignedDisk.OrderedConfig where
  level (x : Manifold.Collars.DiskPoint) : x ∈ config.sites → x.val 1 = 0

namespace Boundary

def nil : Boundary := ⟨.nil, fun x h => (Finset.notMem_empty x h).elim⟩

variable (r : Boundary)

abbrev n := r.ord.n

abbrev point (i : Fin r.n) : Manifold.Collars.DiskPoint := r.ord.atIndex i

abbrev y (i : Fin r.n) := SignedDisk.yc (r.point i)

abbrev plus (i : Fin r.n) := r.sign i

/-- Extended frame on full (y,z) plane. -/
def pointFrame : Frame (TangleCategory.Euclidean 2) := by
  classical
  exact fun v => if h : v ∈ (disk 2) then r.config.w ⟨v, h⟩ else 0

def line : BarrelFrame :=
  pullFrame ambientSpace normalCoords r.pointFrame (B := TangleCategory.Euclidean 2)

end Boundary

structure Ends where
  l : Boundary
  r : Boundary

namespace Ends

abbrev nil : Ends := ⟨.nil, .nil⟩

abbrev through (r : Boundary) : Ends := ⟨r, r⟩

variable (p : Ends)

abbrev DiskTangle := SignedDisk.DiskTangle p.l.toOrderedConfig p.r.toOrderedConfig

abbrev site := SignedDisk.BoundarySite p.l.toOrderedConfig p.r.toOrderedConfig

def piecewiseFrame : BarrelFrame :=
  fun x => if axisCoord x < 0 then p.l.line x else p.r.line x

def side : Bool → Boundary := fun b => if b then p.r else p.l

end Ends

/-- Standard collar, including germs around rim. -/
abbrev BoundaryGerm (p : Ends) (w : BarrelFrame) :=
  w =ᶠ[𝓝ˢ rim] p.piecewiseFrame

structure Tangle (p : Ends) (w : BarrelFrame) : Prop where
  boundaryGerm : BoundaryGerm p w
  regular (x) : x ∈ barrel → RegularFrameAt ambientSpace w x

def PositiveVertical (w : BarrelFrame) : Prop :=
  ∀ x ∈ barrel, x ∈ TangleCategory.support w → 0 < w x vertical 0

def Flat (w : BarrelFrame) : Prop :=
  ∀ x : Solid, x ∈ barrel → x ∈ TangleCategory.support w → x.2 = 0

/-- Barrel embeddings in X. -/
structure Chart {X : OpenManifold 3} (o : Orientation.Field X) where
  f : Solid → X.X
  pos (x) : x ∈ barrel → Manifold.Orientation.PreservesOrientationAt spaceOrientation o f x
  inj : InjOn f barrel

abbrev Inset := Chart spaceOrientation

variable {X : OpenManifold 3} {o : Orientation.Field X}
namespace Chart
variable (c : Chart o)

abbrev area := c.f '' barrel

abbrev slot := c.f '' bore

abbrev read (w : Frame X) : BarrelFrame := pullFrame ambientSpace c.f w

abbrev boundaryGerm (p : Ends) (w : Frame X) := BoundaryGerm p (c.read w)

end Chart

variable {J : Type}

structure DisjointSlots (p : J → Ends) (c : J → Chart o) (w : Frame X) : Prop where
  apart : Pairwise fun i j => Disjoint (c i).area (c j).area
  hems (j) : (c j).boundaryGerm (p j) w

structure Configuration (p : J → Ends) (q : Ends) (c : J → Inset) (w : BarrelFrame)
    : Prop extends DisjointSlots p c w, Barrel.Tangle q w where
  planar (j) : (c j).area ⊆ bore

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

lemma positive_plate :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeDisk.orientation
      (Manifold.Collars.euclidean 2).orientation Subtype.val :=
  Manifold.Orientation.positive_pullOrientation ..

lemma xyWind_eq :
    planeOrientation = Manifold.Orientation.leftFirst Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation := by
  norm_num [planeOrientation, Manifold.Orientation.leftFirst, Manifold.Orientation.withSign]

lemma positive_zip2 :
    Manifold.Orientation.PreservesOrientation planeOrientation
      (Manifold.Collars.euclidean 2).orientation zip2 := by
  have b : Manifold.Orientation.pairBasis.map zip2.toLinearEquiv =
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    apply DFunLike.ext; intro i
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [Manifold.Orientation.pairBasis_fst, Manifold.Orientation.pairBasis_snd, zip2_fst,
          zip2_snd]
  rw [xyWind_eq]
  exact (Manifold.Orientation.positive_axis_prod Manifold.Orientation.realBasis
      Manifold.Orientation.realBasis).comp
    (Manifold.Orientation.positive_axis_linear _ (congrArg Module.Basis.orientation b))

lemma positive_assoc_xyz :
    Manifold.Orientation.PreservesOrientation spaceOrientation
      (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation planeOrientation)
      (Equiv.prodAssoc _ _ _) := by
  rw [spaceOrientation, planeOrientation, Manifold.Orientation.rightFirst_neg_left,
      Manifold.Orientation.rightFirst_neg_right]
  exact (Manifold.Orientation.positive_assoc Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation).neg

lemma positive_axisCoord :
    Manifold.Orientation.PreservesOrientation spaceOrientation (Manifold.Orientation.rightFirst
        (Manifold.Collars.euclidean 2).orientation Manifold.Orientation.realOrientation)
      (fun p => (normalCoords p, axisCoord p)) := by
  have h := Manifold.Orientation.positive_swap Manifold.Orientation.realOrientation (Manifold.Collars.euclidean 2).orientation; norm_num at h
  exact positive_assoc_xyz.comp (((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation).prod positive_zip2).comp h)

lemma axisCoord_chamberCoords (p) : axisCoord (chamberCoords p) = p.2.val := rfl

lemma yz_chamberCoords (p) : normalCoords (chamberCoords p) = p.1.val := zip2_eta _

def splitCoords : Solid ≃ₜ Skein.Euclidean 2 × ℝ where
  toFun x := (normalCoords x, axisCoord x)
  invFun p := ((p.2, p.1 0), p.1 1)
  left_inv _ := rfl
  right_inv p := Prod.ext (zip2_eta _) rfl
  continuous_toFun := by unfold normalCoords axisCoord; fun_prop
  continuous_invFun := by fun_prop

lemma positive_chamberCoords :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      spaceOrientation chamberCoords := by
  apply positive_axisCoord.of_comp_left splitCoords.injective
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand
      Manifold.Collars.planeDisk.orientation) _ _
  rw [Manifold.Orientation.withBand_eq]
  have e : ((fun p => (normalCoords p, axisCoord p)) ∘ chamberCoords) =
      Prod.map Subtype.val Subtype.val :=
    funext fun p => Prod.ext (yz_chamberCoords _) rfl
  erw [e]
  exact positive_plate.prod Manifold.Orientation.positive_band_val

lemma here_chamberCoords (p) :
    LocalDiffeoAt Manifold.Collars.planeCylinder.inside.toOpenManifold ambientSpace chamberCoords
      p :=
  positive_chamberCoords.regular p

lemma injective_chamberCoords : Injective chamberCoords := by
  intro a b e
  exact Prod.ext (Subtype.ext (by rw [← yz_chamberCoords, ← yz_chamberCoords, e]))
    (Subtype.ext (congrArg axisCoord e))

lemma plate_iff {x : Skein.Euclidean 2} : x ∈ disk 2 ↔ ‖x‖ < 1 := by
  change x ∈ Metric.ball 0 1 ↔ _
  rw [Metric.mem_ball, dist_zero_right]

lemma chamberCoords_mem (p) : chamberCoords p ∈ bore :=
  ⟨abs_lt.mpr p.2.property, yz_chamberCoords p ▸ plate_iff.mp p.1.property⟩

lemma range_chamberCoords : range chamberCoords = bore := by
  refine Subset.antisymm (range_subset_iff.mpr chamberCoords_mem) ?_
  intro x hx
  exact ⟨(⟨_, plate_iff.mpr hx.2⟩, ⟨_, abs_lt.mp hx.1⟩), rfl⟩

lemma bore_subset : bore ⊆ barrel :=
  fun _ h => ⟨h.1.le, h.2.le⟩

lemma chamberCoords_barrel (p) : chamberCoords p ∈ barrel := bore_subset (chamberCoords_mem p)

lemma continuous_axisCoord : Continuous axisCoord := splitCoords.continuous.snd

lemma continuous_normalCoords : Continuous normalCoords := splitCoords.continuous.fst

lemma open_bore : IsOpen bore :=
  (isOpen_lt continuous_axisCoord.abs continuous_const).inter
    (isOpen_lt continuous_normalCoords.norm continuous_const)

lemma barrel_eq : barrel = splitCoords ⁻¹' (Metric.closedBall 0 1 ×ˢ Icc (-1) 1) := by
  ext p
  rw [mem_preimage, mem_prod, Metric.mem_closedBall, dist_zero_right, mem_Icc, ← abs_le]
  exact and_comm

lemma compact_barrel : IsCompact barrel := by
  rw [barrel_eq]
  exact splitCoords.isCompact_preimage.mpr ((isCompact_closedBall _ _).prod isCompact_Icc)

lemma smoothAt_axisCoord (x) : SmoothAt ambientSpace R axisCoord x := smoothAt_fst.fst

lemma d_axisCoord (x v) : derivAt ambientSpace R axisCoord x v = axisCoord v := by
  change derivAt ambientSpace R (Prod.fst ∘ Prod.fst) _ _ = _
  rw [(smoothAt_fst (A := R)).d_comp smoothAt_fst, d_fst, d_fst]
  rfl

lemma smoothAt_normalCoords (x) :
    SmoothAt ambientSpace (TangleCategory.Euclidean 2) normalCoords x :=
  (smoothAt_zip _).comp (smoothAt_fst.snd.pair smoothAt_snd)

lemma d_normalCoords (x v) :
    derivAt ambientSpace (TangleCategory.Euclidean 2) normalCoords x v = normalCoords v := by
  have h : SmoothAt ambientSpace R (Prod.snd ∘ Prod.fst) x := smoothAt_fst.snd
  let d' :=
    (h.prodVec smoothAt_snd).d_post zip2.toContinuousLinearMap
      (TangleCategory.Euclidean 2).atlas.dim
  rw [h.d_prodVec smoothAt_snd, smoothAt_snd.d_comp smoothAt_fst, d_snd, d_fst, d_snd] at d'
  exact DFunLike.congr_fun d' v

lemma d_plate (p : Manifold.Collars.planeDisk.X) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold (TangleCategory.Euclidean 2) Subtype.val p =
      .id ℝ (Skein.Euclidean 2) :=
  mfderiv_extChartAt_self (I := Manifold.Collars.planeDisk.atlas.I) (x := p)

lemma d_chamberCoords (p) (v : Skein.Euclidean 2 × ℝ) :
    derivAt Manifold.Collars.planeCylinder.inside.toOpenManifold ambientSpace chamberCoords p v =
      ((v.2, v.1 0), v.1 1) := by
  apply splitCoords.injective
  apply Prod.ext
  · suffices normalCoords (derivAt Manifold.Collars.planeCylinder.inside.toOpenManifold ambientSpace
          chamberCoords p v) = v.1 from
      this.trans (zip2_eta v.1).symm
    rw [← d_normalCoords (chamberCoords p)]
    have e : normalCoords ∘ chamberCoords = Subtype.val ∘ Prod.fst := funext yz_chamberCoords
    have h :
        SmoothAt Manifold.Collars.planeDisk.toOpenManifold (TangleCategory.Euclidean 2) Subtype.val
          p.1 :=
      LocalDiffeoAt.smoothAt (positive_plate.regular _)
    have d := (smoothAt_normalCoords (chamberCoords p)).d_comp (here_chamberCoords p).smoothAt
    erw [e, h.d_comp smoothAt_fst, d_plate, d_fst] at d
    exact (DFunLike.congr_fun d v).symm
  · change axisCoord _ = v.2
    rw [← d_axisCoord (chamberCoords p)]
    have e : axisCoord ∘ chamberCoords = Subtype.val ∘ Prod.snd := rfl
    have h : SmoothAt openBand R Subtype.val p.2 :=
      LocalDiffeoAt.smoothAt (Manifold.Orientation.positive_band_val.regular _)
    have d := (smoothAt_axisCoord (chamberCoords p)).d_comp (here_chamberCoords p).smoothAt
    have db : derivAt openBand R Subtype.val p.2 = .id ℝ ℝ := Orientation.mfderiv_band _
    erw [e, h.d_comp smoothAt_snd, db, d_snd] at d
    exact (DFunLike.congr_fun d v).symm

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

namespace Boundary
variable (r : Boundary)

lemma point_site (i) : r.point i ∈ r.config.sites := (r.ord.hits _).mpr ⟨i, rfl⟩

lemma y_strict : StrictMono r.y := r.ord.inc

lemma point_y (i) : (r.point i).val = zip2 (r.y i, 0) := by
  have := zip2_eta (r.point i).val
  rw [r.level _ (r.point_site i)] at this
  exact this.symm

lemma abs_y (i) : |r.y i| < 1 := by
  have h := plate_iff.mp (r.point i).property
  exact lt_of_le_of_lt (by simpa [y, SignedDisk.yc] using PiLp.norm_apply_le (r.point i).val 0) h

lemma pointFrame_val (p : Manifold.Collars.DiskPoint) : r.pointFrame p.val = r.config.w p := by
  rw [pointFrame, dite_eq_left p.property]
  rfl

lemma back_pointFrame :
    pullFrame Manifold.Collars.planeDisk.toOpenManifold Subtype.val r.pointFrame
      (B := TangleCategory.Euclidean 2) = r.config.w := by
  funext p
  change (r.pointFrame _).comp (derivAt _ _ _ _) = _
  rw [d_plate, pointFrame_val]
  rfl

lemma pointFrame_iff (v : Skein.Euclidean 2) :
    v ∈ TangleCategory.support r.pointFrame ↔ ∃ i, v = (r.point i).val := by
  constructor
  · intro h
    by_cases m : v ∈ disk 2
    · let p : Manifold.Collars.DiskPoint := ⟨v, m⟩
      have s : p ∈ TangleCategory.support r.config.w :=
        fun n => h ((r.pointFrame_val p).trans n)
      rw [spot_support] at s
      obtain ⟨i, e⟩ := (r.ord.hits p).mp s
      exact ⟨i, congrArg Subtype.val e.symm⟩
    · exact (h (by rw [pointFrame, dite_eq_right m])).elim
  rintro ⟨i, rfl⟩ e
  have s : r.point i ∈ TangleCategory.support r.config.w := (spot_support _) ▸ r.point_site i
  exact s ((r.pointFrame_val _).symm.trans e)

lemma pointFrame_disk {v} (h : v ∈ TangleCategory.support r.pointFrame) : ‖v‖ < 1 :=
  let ⟨_, e⟩ := (r.pointFrame_iff _).mp h; e.symm ▸ plate_iff.mp (r.point _).property

lemma pointFrame_closed : IsClosed (TangleCategory.support r.pointFrame) :=
  ((finite_range (fun i => (r.point i).val)).subset
    (fun _ h => let ⟨_, e⟩ := (r.pointFrame_iff _).mp h; ⟨_, e.symm⟩)).isClosed

lemma pointFrame_regular (v) : RegularFrameAt (TangleCategory.Euclidean 2) r.pointFrame v := by
  by_cases h : v ∈ TangleCategory.support r.pointFrame
  · obtain ⟨i, rfl⟩ := (r.pointFrame_iff _).mp h
    exact LocalDiffeoAt.regular_of_pullback (positive_plate.regular _) (by rw [back_pointFrame]; exact regularFrameAt_spot ..)
  exact regularFrameAt_blank (r.pointFrame_closed.isOpen_compl.mem_nhds h)

lemma line_apply (x v : Solid) :
    r.line x v = r.pointFrame (normalCoords x) (normalCoords v) := by
  change r.pointFrame _ (derivAt ambientSpace (TangleCategory.Euclidean 2) normalCoords _ _) = _
  rw [d_normalCoords]

lemma line_pointFrame (x : Solid) : x ∈ TangleCategory.support r.line ↔ normalCoords x ∈ TangleCategory.support r.pointFrame := by
  apply not_congr
  constructor
  · intro h
    apply DFunLike.ext
    intro (v : Skein.Euclidean 2)
    have e := r.line_apply x ((0, v 0), v 1)
    rw [show normalCoords ((0, v 0), v 1) = v from zip2_eta _, h] at e
    exact e.symm
  intro h
  apply DFunLike.ext; intro v; rw [line_apply, h]; rfl

lemma line_iff (x : Solid) : x ∈ TangleCategory.support r.line ↔ ∃ i, x.1.2 = r.y i ∧ x.2 = 0 := by
  rw [r.line_pointFrame, r.pointFrame_iff]
  simp only [r.point_y, normalCoords, zip2.injective.eq_iff, Prod.mk.injEq]

lemma line_regular (x) : RegularFrameAt ambientSpace r.line x := by
  apply (r.pointFrame_regular _).pull_submersion (smoothAt_normalCoords _)
  intro (v : Skein.Euclidean 2); exact ⟨((0, v 0), v 1), (d_normalCoords ..).trans (zip2_eta _)⟩

lemma line_vertical {x} (h : x ∈ TangleCategory.support r.line) :
    0 < r.line x vertical 0 ∧ r.line x vertical 1 = 0 := by
  obtain ⟨i, e⟩ := (r.pointFrame_iff _).mp ((r.line_pointFrame _).mp h)
  have z : normalCoords vertical = SignedDisk.vertical := by
    ext j; fin_cases j <;> simp [normalCoords, vertical, SignedDisk.vertical, zip2_fst, zip2_snd]

  rw [line_apply, e, z, pointFrame_val, FramedPoints.w, dite_eq_left (r.point_site i)]
  exact r.ord.positiveFraming _ _

lemma line_back :
    pullFrame Manifold.Collars.planeCylinder.inside.toOpenManifold chamberCoords r.line
      (B := ambientSpace) =
      pullFrame Manifold.Collars.planeCylinder.inside.toOpenManifold Prod.fst r.config.w
        (B := Manifold.Collars.planeDisk.toOpenManifold) := by
  funext p
  have h := (here_chamberCoords p).smoothAt.pullFrame_comp (smoothAt_normalCoords _) r.pointFrame
  have e : normalCoords ∘ chamberCoords = Subtype.val ∘ Prod.fst := funext yz_chamberCoords
  have h' :=
    (smoothAt_fst (A := Manifold.Collars.planeDisk.toOpenManifold) (B := openBand)
        (z := p)).pullFrame_comp
    (LocalDiffeoAt.smoothAt (positive_plate.regular _)) r.pointFrame
  rw [back_pointFrame] at h'
  erw [e] at h
  exact h.trans h'.symm

lemma line_zero {x} (h : 1 ≤ ‖normalCoords x‖) :
    r.line =ᶠ[𝓝 x] 0 := by
  have u : normalCoords x ∉ TangleCategory.support r.pointFrame := fun e => (r.pointFrame_disk e).not_ge h
  filter_upwards [continuous_normalCoords.continuousAt (r.pointFrame_closed.isOpen_compl.mem_nhds
        u)] with y k
  by_contra h
  exact k ((r.line_pointFrame _).mp h)

lemma line_direct (r : Boundary) : Barrel.Tangle (.through r) r.line where
  boundaryGerm := Eventually.of_forall fun _ => by simp [Ends.piecewiseFrame]
  regular x _ := r.line_regular x

lemma nil_line : Boundary.nil.line = 0 := by
  funext x; by_contra h
  obtain ⟨i, _⟩ := (Boundary.nil.line_iff _).mp h
  exact Fin.elim0 i

end Boundary

namespace Ends
variable (p : Ends) {x : Solid}

lemma lining_left (h : axisCoord x < 0) : p.piecewiseFrame =ᶠ[𝓝 x] p.l.line := by
  filter_upwards [continuous_axisCoord.continuousAt (gt_mem_nhds h)] with y hy
  exact ite_eq_left hy

lemma lining_right (h : 0 < axisCoord x) : p.piecewiseFrame =ᶠ[𝓝 x] p.r.line := by
  filter_upwards [continuous_axisCoord.continuousAt (lt_mem_nhds h)] with y (hy : 0 < axisCoord y)
  exact ite_eq_right hy.not_gt

lemma lining_zero (h : 1 ≤ ‖normalCoords x‖) : p.piecewiseFrame =ᶠ[𝓝 x] 0 := by
  filter_upwards [p.l.line_zero h, p.r.line_zero h] with y e₁ e₂
  rw [piecewiseFrame, e₁, e₂, ite_self]

lemma lining_regular (h : x ∉ bore) : RegularFrameAt ambientSpace p.piecewiseFrame x := by
  rcases lt_trichotomy (axisCoord x) 0 with l|e|r
  · exact (p.l.line_regular _).congr (p.lining_left l).symm
  · exact regularFrameAt_zero.congr (p.lining_zero (le_of_not_gt
      (fun u => h ⟨by rw [e]; norm_num,u⟩))).symm
  · exact (p.r.line_regular _).congr (p.lining_right r).symm

lemma nil_lining : Ends.nil.piecewiseFrame = 0 := by
  funext x
  simp [Ends.piecewiseFrame, Boundary.nil_line]

end Ends

lemma BoundaryGerm.eventuallyEq_on_rim {p : Ends} {w : BarrelFrame} (h : BoundaryGerm p w)
    {x : Solid} (m : x ∈ rim) :
    w =ᶠ[𝓝 x] p.piecewiseFrame :=
  h.filter_mono (nhds_le_nhdsSet m)

lemma tangle_of_boundaryGerm {p : Ends} {w : BarrelFrame} (h : BoundaryGerm p w)
    (n : ∀ x ∈ bore, RegularFrameAt ambientSpace w x) : Barrel.Tangle p w where
  boundaryGerm := h
  regular x m := by
    by_cases k : x ∈ bore
    · exact n x k
    exact (p.lining_regular k).congr (h.eventuallyEq_on_rim ⟨m, k⟩).symm

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Barrel
open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Skein Skein.TangleCategory Skein.FramedFamily Diagram Skein.FramedCurve

open Manifold.TangentOrientation

namespace Boundary

def frame (m : Boundary) (i : Fin m.n) : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 :=
  m.config.atSite _ (m.point_site i)

lemma frame_bb (m : Boundary) (i) :
    0 < m.frame i SignedDisk.vertical 0 ∧ m.frame i SignedDisk.vertical 1 = 0 :=
  m.ord.positiveFraming _ _

lemma line_at (m : Boundary) (i) (x : ℝ) (v : Solid) :
    m.line ((x, m.y i), 0) v = m.frame i (normalCoords v) := by
  rw [line_apply]
  change m.pointFrame (zip2 _) _ = _
  rw [← point_y, pointFrame_val, FramedPoints.w, dite_eq_left (m.point_site _)]
  rfl

private lemma wind_plate (x) :
    Manifold.Collars.planeDisk.orientation.field x = standardOrientation 2 := by
  have e := positive_plate.preserves x
  have d :
      AtlasOrientation.derivativeEquiv (positive_plate.regular x) = .refl ℝ (Skein.Euclidean 2) :=
    DFunLike.ext _ _ (fun v => DFunLike.congr_fun (d_plate x) v)
  rw [AtlasOrientation.PreservesAt, d] at e
  exact (map_id _).symm.trans e

lemma plus_det (m : Boundary) (i) :
    m.plus i = true ↔ 0 < (m.frame i).toContinuousLinearMap.det := by
  classical
  change positiveAt _ _ = true ↔ _
  rw [positiveAt, decide_eq_true_eq, wind_plate]
  have e := Orientation.map_eq_iff_det_pos (standardOrientation 2) (m.frame i).toLinearEquiv
    (by simp [Skein.Euclidean])
  exact ⟨fun ⟨_, h⟩ => e.mp h, fun h => ⟨m.point_site i, e.mpr h⟩⟩

lemma frame_dir (m : Boundary) (i) :
    (m.plus i = true → m.frame i firstUnit 1 < 0) ∧
    (m.plus i = false → 0 < m.frame i firstUnit 1) := by
  let f := m.frame i
  have z : firstUnit = EuclideanSpace.single 0 (1 : ℝ) := by
    ext j; fin_cases j <;> simp [firstUnit, zip2_fst, zip2_snd]
  obtain ⟨p, q⟩ := m.frame_bb i
  have D : f.toContinuousLinearMap.det = - (f SignedDisk.vertical 0 * f firstUnit 1) := by
    rw [ContinuousLinearMap.det,
        ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two,
        z]
    simp [LinearMap.toMatrix_apply, SignedDisk.vertical]
    exact Or.inr q
  have dn : f.toContinuousLinearMap.det ≠ 0 := f.toLinearEquiv.isUnit_det'.ne_zero
  rw [← Bool.not_eq_true, m.plus_det]
  constructor
  · intro h
    rw [D, neg_pos] at h
    exact neg_of_mul_neg_right h p.le
  · intro h
    have k := lt_of_le_of_ne (le_of_not_gt h) dn
    rw [D, neg_neg_iff_pos] at k
    exact pos_of_mul_pos_right k p.le

lemma norm_tip (x : ℝ) : ‖zip2 (x,0)‖ = |x| := by
  rw [show zip2 (x, 0) = EuclideanSpace.single 0 x from by
    ext i; fin_cases i <;> simp [zip2_fst, zip2_snd]]
  simp

section
variable {n : ℕ} (y : Fin n → ℝ) (small : ∀ i, |y i| < 1)
  (inc : StrictMono y) (f : Fin n → Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2)
  (bb : ∀ i, 0 < f i SignedDisk.vertical 0 ∧ f i SignedDisk.vertical 1 = 0)

def make : Boundary := by
  let t (i : Fin n) : Manifold.Collars.DiskPoint := ⟨zip2 (y i, 0), plate_iff.mpr ((norm_tip _).trans_lt (small i))⟩
  let s := Set.range t
  let a := (finite_range t).toFinset
  have hit : ∀ x, x ∈ a ↔ x ∈ s := fun _ => Set.Finite.mem_toFinset _
  let j := fun x (h : x ∈ a) => ((hit x).mp h).choose
  let r : TangleCategory.Configuration Manifold.Collars.planeDisk := ⟨a, fun x h => f (j x h)⟩
  exact ⟨⟨r, ⟨n, t, hit, inc, fun x h => bb (j x h)⟩⟩, fun x h => by
    obtain ⟨_, rfl⟩ := (hit x).mp h
    exact zip2_snd _ _⟩

lemma make_frame (i) : (make y small inc f bb).frame i = f i := by
  dsimp only [frame, make]
  congr 1

  let m := make y small inc f bb
  have k (h : ∃ j, m.point j = m.point i) : h.choose = i :=
    inc.injective (congrArg SignedDisk.yc h.choose_spec)
  exact k ⟨_, rfl⟩

end

/-- Canonical end frame sends (y,z) to (z,-y) if positive. -/
def signedFrame (b : Bool) : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2 := by
  let σ : ℝ ≃L[ℝ] ℝ := if b then .neg ℝ else .refl ℝ ℝ
  exact zip2.symm.trans ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr σ).trans zip2))

lemma signedFrame_apply (b : Bool) (p : Skein.Euclidean 2) :
    signedFrame b p = zip2 (p 1, if b then -p 0 else p 0) := by
  cases b <;> rfl

lemma signedFrame_vertical (b : Bool) : signedFrame b SignedDisk.vertical = firstUnit := by
  simp [signedFrame_apply, SignedDisk.vertical, firstUnit]

variable {n : ℕ} (y : Fin n → ℝ) (small : ∀ i, |y i| < 1)
  (inc : StrictMono y) (s : Fin n → Bool)

def pins : Boundary :=
  make y small inc (fun i => signedFrame (s i))
    (by simp [signedFrame_vertical, firstUnit, zip2_fst, zip2_snd])

lemma pins_frame (i) : (pins y small inc s).frame i = signedFrame (s i) :=
  make_frame ..

lemma pins_plus (i) : (pins y small inc s).plus i = s i := by
  have h := (pins y small inc s).frame_dir i
  rw [pins_frame, signedFrame_apply] at h
  revert h
  cases (pins y small inc s).plus i <;> cases s i <;> norm_num [firstUnit, zip2_fst, zip2_snd]

end Boundary

end Disk.Barrel

end

end OAI.Geometry.ExoticSphere
