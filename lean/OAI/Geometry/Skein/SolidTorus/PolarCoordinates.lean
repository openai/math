import OAI.Geometry.ExoticSphere.Holonomy.LocalSystems
import OAI.Geometry.ExoticSphere.VertexCharge.Models
import OAI.Geometry.Skein.TorusSlopes.LayerIsotopies

/-!
Polar coordinates identify the complement of the core of a solid torus with an oriented torus band.
-/

/-! ## The solid tube in polar coordinates -/

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes

def level (h : Band) : ℝ := (h.val + 1)/2

lemma level_pos (h : Band) : 0 < level h := by unfold level; linarith [h.property.1]

lemma level_lt (h : Band) : level h < 1 := by unfold level; linarith [h.property.2]

def polar (p : annulus.X) : ExoticSphere.VertexCharge.orientedOpenDisk.X :=
  ⟨level p.2 • ((p.1 : Circle) : ℂ), by
    change ‖level p.2 • ((p.1 : Circle) : ℂ)‖ < 1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (level_pos p.2)]
    simpa [norm_smul, abs_of_pos (level_pos p.2)] using level_lt p.2⟩

lemma polar_val (x : Circle) (h : Band) :
    (polar (x, h)).val = level h • (x : ℂ) := rfl

lemma polar_norm (p) : ‖(polar p).val‖ = level p.2 := by
  rcases p with ⟨x, h⟩
  change ‖level h • ((x : Circle) : ℂ)‖ = level h
  simp [abs_of_pos (level_pos h)]

lemma level_strict : StrictMono level :=
  fun _ _ h => by unfold level; gcongr

lemma polar_inj : Injective polar := by
  rintro ⟨x, h⟩ ⟨y, k⟩ e
  obtain rfl : h = k := level_strict.injective
    ((polar_norm (x, h)).symm.trans ((by rw [e] : ‖_‖ = ‖(polar (y, k)).val‖).trans (polar_norm (y, k))))
  exact Prod.ext (Subtype.ext (smul_right_injective _ (level_pos h).ne' (congrArg Subtype.val e)))
    rfl

lemma level_positive :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.realOrientation level :=
    Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
        (f := fun x => (x+1)/2)
      (by fun_prop) (by intro x; norm_num))

lemma polar_pos :
    Manifold.Orientation.PreservesOrientation ExoticSphere.AnnularWords.models.annulus.orientation
      ExoticSphere.VertexCharge.orientedOpenDisk.orientation polar := by
  rw [ExoticSphere.AnnularWords.models.annulus_dir]
  refine ExoticSphere.VertexCharge.positive_disk.of_comp_left Subtype.val_injective ?_
  have l := level_positive
  exact Manifold.Orientation.positive_of
    fun p => (((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).prod l).pointwise p).comp
    (Manifold.Orientation.positiveAt_polar p.1 (level_pos p.2))

def annPolar :
    Manifold.Collars.OrientedEmbedding ExoticSphere.AnnularWords.models.annulus
      ExoticSphere.VertexCharge.orientedOpenDisk where
  f := polar
  inj := polar_inj
  preservesOrientation := polar_pos

def unroll :
    Manifold.Collars.OrientedEmbedding thickenedTorus (ExoticSphere.VertexCharge.body
        ExoticSphere.AnnularWords.models.annulus) where
  f := Equiv.prodAssoc _ _ _
  inj := (Equiv.prodAssoc ..).injective
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation _
      (Manifold.Orientation.rightFirst Manifold.Orientation.circleOrientation
        ExoticSphere.AnnularWords.models.annulus.orientation) _
    rw [Manifold.Collars.cylinder_orientation, ExoticSphere.AnnularWords.models.torus_dir,
        ExoticSphere.AnnularWords.models.annulus_dir]
    exact Manifold.Orientation.positive_assoc Manifold.Orientation.circleOrientation
      Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation

/-- Positive polar coordinates on a solid tube minus its core. -/
def radial :
    Manifold.Collars.OrientedEmbedding thickenedTorus ExoticSphere.VertexCharge.diskBundle where
  f := Prod.map id polar ∘ unroll.f
  inj := (injective_id.prodMap polar_inj).comp unroll.inj
  preservesOrientation := unroll.preservesOrientation.comp ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod polar_pos)

lemma radial_apply (p : thickenedTorus.X) :
    radial.f p = (p.1.1, polar (p.1.2, p.2)) := rfl

lemma d_disc (p) :
    derivAt ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold smoothPlane Subtype.val p =
      ContinuousLinearMap.id ℝ ℂ :=
  mfderiv_extChartAt_self (I := ExoticSphere.VertexCharge.orientedOpenDisk.atlas.I) (x := p)

/-- Derivative in a tube at fixed axial circle coordinate. -/
lemma d_well {n} {M : OpenManifold n} {x : Circle} {g : M.X → ExoticSphere.VertexCharge.orientedOpenDisk.X}
    {z}
    (hs : SmoothAt M ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold g z) (v) :
    derivAt M ExoticSphere.VertexCharge.diskBundle.toOpenManifold (fun p => (x, g p)) z v =
      (0, derivAt M smoothPlane (Subtype.val ∘ g) z v) := by
  have hd :
      SmoothAt ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold smoothPlane Subtype.val (g z) :=
    LocalDiffeoAt.smoothAt (ExoticSphere.VertexCharge.positive_disk.regular _)
  rw [hd.d_comp hs, d_disc]
  change derivAt M (smoothCircle.prod ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold) _ _ v = _
  rw [(show SmoothAt M smoothCircle (fun _ => x) z from smoothAt_const _).d_pair hs, d_const]
  rfl

lemma d_level (h : Band) (z : ℝ) : derivAt openBand R level h z = z/2 := by
  let f := fun t : ℝ => (t+1)/2
  have s : SmoothAt R R f h.val := by
    rw [smoothAt_self_iff]
    exact Eventually.of_forall fun t =>
      (show ContDiff ℝ _ f from by unfold f; fun_prop).contDiffAt
  change derivAt openBand R (f ∘ Subtype.val) _ _ = _
  rw [s.d_comp (localDiffeoAt_band h).smoothAt, d_band, d_self]
  calc
    _ = z * deriv f h.val := by
      nth_rw 1 [show z = z • (1 : ℝ) from (mul_one z).symm]
      exact map_smul (fderiv ℝ f h.val) z 1
    _ = _ := by norm_num [f]; ring

def radialVector (y : Circle) (dz : ℝ) : ℂ := (dz/2) • (y : ℂ)

lemma d_radial (x y : Circle) (h : Band) (dz : ℝ) :
    derivAt thickenedTorus.toOpenManifold ExoticSphere.VertexCharge.diskBundle.toOpenManifold
      radial.f ((x, y), h) (verticalVector dz) =
      (0, radialVector y dz) := by
  have s :
      SmoothAt ((smoothCircle.prod smoothCircle).prod openBand)
        ExoticSphere.VertexCharge.diskBundle.toOpenManifold radial.f ((x, y), h) :=
    (placeHere radial _).smoothAt
  refine (s.d_slice dz).symm.trans ?_
  have g :
      SmoothAt openBand ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold
        (fun z => polar (y, z)) h :=
    (s.comp smoothAt_slice).snd
  refine (d_well g dz).trans (Prod.ext rfl ?_)
  change derivAt openBand smoothPlane (fun z => level z • (y : ℂ)) h dz = _
  have l : SmoothAt openBand R level h := LocalDiffeoAt.smoothAt (level_positive.regular h)
  erw [l.d_smul (show SmoothAt openBand smoothPlane (fun _ => (y : ℂ)) h from smoothAt_const _),
      d_const, smul_zero, zero_add]
  change (show ℝ from derivAt openBand R level h dz) • (y : ℂ) = _
  rw [d_level]
  rfl

private local instance : T2Space ExoticSphere.VertexCharge.orientedOpenDisk.X := ExoticSphere.VertexCharge.orientedOpenDisk.hausdorff
private local instance : T2Space ExoticSphere.VertexCharge.diskBundle.X := ExoticSphere.VertexCharge.diskBundle.hausdorff

abbrev FramedLink := Ribbon ExoticSphere.VertexCharge.diskBundle.toOpenManifold

def axisAt (p : ExoticSphere.VertexCharge.orientedOpenDisk.X) (v : ℂ) (hv : v ≠ 0) : FramedLink :=
  Ribbon.axial ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold p v hv

def axis : FramedLink := axisAt ExoticSphere.VertexCharge.diskCenter 1 one_ne_zero

def layers (s : OrderedSlopes) : FramedLink := s.link.place radial

def radius (x : ExoticSphere.VertexCharge.diskBundle.X) : ℝ := ‖x.2.val‖

lemma radius_zero {x} : radius x = 0 ↔ x ∈ axis.s := by
  unfold axis axisAt radius
  rw [Ribbon.axial_s, norm_eq_zero, ExoticSphere.VertexCharge.disk_zero]; rfl

lemma radius_radial (p : thickenedTorus.X) :
    radius (radial.f p) = level p.2 := polar_norm (p.1.2, p.2)

lemma axis_disjoint (a : Ribbon thickenedTorus.toOpenManifold) :
    Disjoint axis.s (a.place radial).s :=
  Set.disjoint_right.mpr (by
    rintro _ ⟨p, -, rfl⟩ h
    exact (level_pos p.2).ne' ((radius_radial p).symm.trans (radius_zero.mpr h)))

lemma mem_layers (s : OrderedSlopes) {x} :
    x ∈ (layers s).s ↔ ∃ a ∈ s.framedSlopes, ∃ z, radial.f (a.point z) = x := by
  constructor
  · rintro ⟨p, m, rfl⟩
    obtain ⟨a, ha, k⟩ := s.mem_link.mp m
    rcases a.link_s ▸ k with ⟨z, rfl⟩
    exact ⟨a, ha, z, rfl⟩
  · rintro ⟨a, ha, z, rfl⟩
    exact ⟨_, s.mem_link.mpr ⟨a, ha, a.point_mem z⟩, rfl⟩

lemma layers_v {s : OrderedSlopes} {a} (ha : a ∈ s.framedSlopes) (z) :
    (layers s).v (radial.f (a.point z)) =
      (0, radialVector (a.point z).1.2 a.normalSpeed) := by
  rw [layers, Ribbon.place_v radial (s.mem_link.mpr ⟨a, ha, a.point_mem z⟩),
      s.link_v ha (a.point_mem z)]
  exact d_radial (a.point z).1.1 _ (a.point z).2 a.normalSpeed

lemma layers_join {s t : OrderedSlopes} (h : s.Before t) :
    layers (s.join t h) = (layers s).union (layers t)
      (Ribbon.disjoint_place radial h.disjoint) := by
  rw [layers, OrderedSlopes.link_join, Ribbon.place_union]
  rfl

lemma layers_nil : layers OrderedSlopes.nil = Ribbon.empty _ := by
  rw [layers, OrderedSlopes.link_nil, Ribbon.place_empty]

/-- A stack of framed slopes in polar coordinates, with optional axial core. -/
def coreWithLayers (core : Bool) (s : OrderedSlopes) : FramedLink :=
  if core then axis.union (layers s) (axis_disjoint _) else layers s

lemma coreWithLayers_false (s) : coreWithLayers false s = layers s := rfl

lemma coreWithLayers_true (s) :
    coreWithLayers true s = axis.union (layers s) (axis_disjoint _) := rfl

lemma layers_move {s t : OrderedSlopes} (e : s.slopes = t.slopes) :
    Ribbon.Isotopic (layers s) (layers t) :=
  (OrderedSlopes.slide_all e).place radial

lemma radialVector_ne_zero (y : Circle) {dz} (ne : dz ≠ 0) : radialVector y dz ≠ 0 :=
  smul_ne_zero (by exact div_ne_zero ne two_ne_zero) (by simp)

lemma axisAt_s {p v hv} : (axisAt p v hv).s = {x | x.2 = p} := Ribbon.axial_s

lemma axisAt_v {p v hv x} (hx : x ∈ (axisAt p v hv).s) :
    (axisAt p v hv).v x = (0, v) := Ribbon.axial_v hx

private local instance : T2Space annulus.X := inferInstanceAs (T2Space (Circle × Band))

lemma radial_longitude {a : FramedSlope} (ha : a.slope = firstSlope) :
    a.link.place radial = axisAt (polar (a.base.2, a.height)) (radialVector a.base.2 a.normalSpeed)
      (radialVector_ne_zero _ a.nonzero) := by
  have s : (a.link.place radial).s = {x | x.2 = polar (a.base.2,a.height)} := by
    rw [Ribbon.place_s, ← a.set_firstSlope ha, ← image_comp, FramedSlope.axial, Ribbon.axial_s]
    apply subset_antisymm
    · rintro _ ⟨⟨x, p⟩, m, rfl⟩
      change p = _ at m; subst p; exact rfl
    · rintro ⟨x, p⟩ (m : p = _)
      subst p
      exact ⟨(x, a.base.2, a.height), rfl, rfl⟩

  refine Ribbon.ext (s.trans axisAt_s.symm) ?_
  rintro _ ⟨p, m, rfl⟩
  have k : polar (p.1.2, p.2) = polar (a.base.2, a.height) :=
    s.subset (show radial.f p ∈ (a.link.place radial).s from mem_image_of_mem radial.f m)
  rw [axisAt_v (by rw [axisAt_s]; exact k), Ribbon.place_v radial m, a.link_v m,
    ← (Prod.mk.inj (polar_inj k)).1]
  exact d_radial p.1.1 p.1.2 p.2 a.normalSpeed

/-- Axials move freely under a radius cutoff. -/
lemma axisAt_move {r : ℝ} {p q : ExoticSphere.VertexCharge.orientedOpenDisk.X} {v w hv hw}
    (hp : ‖p.val‖ < r) (hq : ‖q.val‖ < r) :
    Ribbon.IsotopicIn (fun a => a.s ⊆ {x | radius x < r})
      (axisAt p v hv) (axisAt q w hw) := by
  let U := {p : ExoticSphere.VertexCharge.orientedOpenDisk.X | ‖p.val‖ < r}
  have o : IsOpen U :=
    isOpen_lt continuous_subtype_val.norm continuous_const
  refine Ribbon.axial_isotopicIn (Y := ExoticSphere.VertexCharge.orientedOpenDisk.toOpenManifold)
    (by decide) o ?_ hp hq
  have i : IsInducing (Subtype.val : ExoticSphere.VertexCharge.orientedOpenDisk.X → ℂ) := ⟨rfl⟩
  apply i.isPreconnected_image.mp
  have e : Subtype.val '' U = Metric.ball 0 (min r 1) := by
    ext x; rw [Metric.mem_ball, dist_zero_right, lt_min_iff]
    exact ⟨by rintro ⟨p,h,rfl⟩; exact ⟨h,p.property⟩,
      fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩
  rw [e]
  exact (convex_ball ..).isPreconnected

lemma coreWithLayers_longitude {a : FramedSlope} (ha : a.slope = firstSlope) {s : OrderedSlopes}
    (h : (OrderedSlopes.one a).Before s) :
    Ribbon.Isotopic (layers ((OrderedSlopes.one a).join s h)) (coreWithLayers true s) := by
  have m := OrderedSlopes.fits_one.mp (OrderedSlopes.before_iff.mp h)
  obtain ⟨z, b, d⟩ := OrderedSlopes.band_above s.below_open m
  have k : Ribbon.IsotopicIn (fun x => x.s ⊆ {p | radius p < level z})
      (layers (OrderedSlopes.one a)) axis := by
    rw [layers, OrderedSlopes.link_one, radial_longitude ha]
    exact axisAt_move (by rw [polar_norm]; exact level_strict d)
      (by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact level_pos _)
  rw [layers_join, coreWithLayers_true]
  refine (k.tailUnion (layers s) ?_ (H := fun _ => True) (fun _ _ => trivial)).isotopic
  intro x hx
  refine Set.disjoint_left.mpr fun p mp np => ?_
  obtain ⟨c, j, t, rfl⟩ := mem_layers s |>.mp np
  have r := hx mp
  change radius _ < _ at r
  rw [radius_radial] at r
  exact (level_strict (b c j)).not_gt r

end

end OAI.Geometry.Skein.SolidTorus

namespace OAI.Geometry.Skein.SolidTorus

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing Manifold.Surface
open Set Function Filter _root_.Topology FramedFamily ExoticSphere.Decomposition FramedCurve
open TorusSlopes ExoticSphere.Holonomy

def halfWidth (y : Band) : ℝ := Real.sqrt (1-y.val^2)

lemma halfWidth_sq_pos (y : Band) : 0 < 1-y.val^2 := by
  nlinarith [y.property.1, y.property.2]

lemma halfWidth_pos (y) : 0 < halfWidth y := Real.sqrt_pos.mpr (halfWidth_sq_pos y)

lemma halfWidth_sq (y) : halfWidth y ^ 2 = 1-y.val^2 :=
  Real.sq_sqrt (halfWidth_sq_pos y).le

lemma halfWidth_smoothAt (y : Band) : SmoothAt openBand R halfWidth y := by
  let f : ℝ → ℝ := fun t => Real.sqrt (1-t^2)
  have s : SmoothAt R R f y.val := by
    rw [smoothAt_self_iff]
    filter_upwards [isOpen_Ioo.mem_nhds y.property] with t ht
    exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (halfWidth_sq_pos ⟨t, ht⟩).ne'
  exact s.comp (localDiffeoAt_band y).smoothAt

lemma halfWidth_test (z : ℂ) (y : Band) (h : z.im = y.val) :
    ‖z‖ < 1 ↔ |z.re| < halfWidth y := by
  rw [← sq_lt_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm, Complex.normSq_apply, h,
    ← sq_lt_sq₀ (abs_nonneg _) (halfWidth_pos y).le, sq_abs, halfWidth_sq]
  constructor <;> intro <;> linarith

/-- Band-square onto disk. -/
def diskCoords (p : Band × Band) : ExoticSphere.VertexCharge.orientedOpenDisk.X :=
  ⟨⟨halfWidth p.1 * p.2.val, p.1.val⟩, (halfWidth_test _ p.1 rfl).mpr (by
    change |halfWidth p.1 * p.2.val| < _
    rw [abs_mul, abs_of_pos (halfWidth_pos _)]
    exact mul_lt_of_lt_one_right (halfWidth_pos _) (abs_lt.mpr p.2.property))⟩

def verticalCoord (z : ExoticSphere.VertexCharge.orientedOpenDisk.X) : Band :=
  ⟨z.val.im, abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt z.property)⟩

def squareCoords (z : ExoticSphere.VertexCharge.orientedOpenDisk.X) : Band × Band :=
  (verticalCoord z, ⟨z.val.re/halfWidth (verticalCoord z), abs_lt.mp (by
    rw [abs_div, abs_of_pos (halfWidth_pos _), div_lt_one (halfWidth_pos _)]
    exact (halfWidth_test _ _ rfl).mp z.property)⟩)

lemma squareCoords_diskCoords : LeftInverse squareCoords diskCoords := by
  rintro ⟨y, w⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  change halfWidth y * w.val / halfWidth y = w.val
  exact mul_div_cancel_left₀ _ (halfWidth_pos y).ne'

lemma diskCoords_squareCoords : LeftInverse diskCoords squareCoords := by
  intro z
  refine Subtype.ext (Complex.ext ?_ rfl)
  change halfWidth (verticalCoord z) * (z.val.re / halfWidth (verticalCoord z)) = z.val.re
  exact mul_div_cancel₀ _ (halfWidth_pos _).ne'

lemma diskCoords_positive :
    Manifold.Orientation.PreservesOrientation Disk.orientation
      ExoticSphere.VertexCharge.orientedOpenDisk.orientation diskCoords := by
  have s :
      Manifold.Orientation.PreservesOrientation Disk.orientation
        (Manifold.Orientation.rightFirst Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation)
      (fun p => (p.1.val, halfWidth p.1 * p.2.val)) := by
    refine Manifold.Orientation.positive_of ?_
    rintro ⟨y, w⟩
    have k :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
          Manifold.Orientation.realOrientation (fun t => halfWidth y * t.val) :=
      Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real (f := fun t => halfWidth y * t)
        (by fun_prop) (by intro t; simpa using halfWidth_pos y))

    have t : SmoothAt (openBand.prod openBand) R (halfWidth ∘ Prod.fst) (y, w) :=
      (halfWidth_smoothAt y).comp smoothAt_fst
    have u : SmoothAt (openBand.prod openBand) R (Subtype.val ∘ Prod.snd) (y, w) :=
      (localDiffeoAt_band w).smoothAt.comp smoothAt_snd
    exact Manifold.Orientation.positiveAt_skew_right (t.mul u)
      (Manifold.Orientation.positive_band_val.pointwise y) (k.pointwise w)
  have e :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst
          Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation)
        Manifold.Orientation.complexOrientation
      (fun p => (⟨p.2, p.1⟩ : ℂ)) := by
    have q : (fun p : ℝ × ℝ => (⟨p.2, p.1⟩ : ℂ)) =
        Complex.equivRealProdCLM.symm ∘ Prod.swap := by
      ext p : 1
      apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]
    erw [q]
    exact (Manifold.Orientation.positive_swap_tail_head Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation).comp Manifold.Orientation.positive_complex
  exact ExoticSphere.VertexCharge.positive_disk.of_comp_left Subtype.val_injective (s.comp e)

def squareToDisk : Manifold.Collars.OrientedEmbedding Disk ExoticSphere.VertexCharge.orientedOpenDisk where
  f := diskCoords
  preservesOrientation := diskCoords_positive
  inj := squareCoords_diskCoords.injective

def diskToSquare : Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.orientedOpenDisk Disk where
  f := squareCoords
  preservesOrientation := diskCoords_positive.inverse squareCoords_diskCoords (show RightInverse squareCoords diskCoords from diskCoords_squareCoords).surjective
  inj := diskCoords_squareCoords.injective

lemma squareToDisk_diskToSquare : LeftInverse squareToDisk.f diskToSquare.f :=
  diskCoords_squareCoords

lemma diskToSquare_squareToDisk : LeftInverse diskToSquare.f squareToDisk.f :=
  squareCoords_diskCoords

lemma squareToDisk_surj : Surjective squareToDisk.f := fun z => ⟨_, squareToDisk_diskToSquare z⟩

abbrev annulusCylinder := ExoticSphere.AnnularWords.models.annulus.cylinder

def productDiskToSquare :
    Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.diskBundle
      (ExoticSphere.Holonomy.total Disk) where
  f := Prod.map id diskToSquare.f
  preservesOrientation := (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod diskToSquare.preservesOrientation
  inj := injective_id.prodMap diskToSquare.inj

/-- The positive place taking geometric tube links into the annulus. -/
def cylinderEquiv :
    Manifold.Collars.OrientedEmbedding ExoticSphere.VertexCharge.diskBundle
      annulusCylinder.inside :=
  productDiskToSquare.comp diskFrame

def fromCylinder (p : annulusCylinder.inside.X) : ExoticSphere.VertexCharge.diskBundle.X :=
  (p.1.1, squareToDisk.f (p.1.2, p.2))

private lemma cylinderEquiv_left : LeftInverse fromCylinder cylinderEquiv.f :=
  fun p => Prod.ext rfl (squareToDisk_diskToSquare p.2)

private lemma cylinderEquiv_right : RightInverse fromCylinder cylinderEquiv.f :=
  fun p => Prod.ext (Prod.ext rfl (congrArg (fun z : Band × Band => z.1)
        (diskToSquare_squareToDisk (p.1.2, p.2))))
    (congrArg (fun z : Band × Band => z.2) (diskToSquare_squareToDisk (p.1.2, p.2)))

lemma cylinderEquiv_surj : Surjective cylinderEquiv.f := cylinderEquiv_right.surjective

def inverseCylinderEquiv :
    Manifold.Collars.OrientedEmbedding annulusCylinder.inside
      ExoticSphere.VertexCharge.diskBundle where
  f := fromCylinder
  preservesOrientation := cylinderEquiv.preservesOrientation.inverse cylinderEquiv_left cylinderEquiv_surj
  inj := cylinderEquiv_right.injective

lemma leftInverse_cylinderEquiv : LeftInverse inverseCylinderEquiv.f cylinderEquiv.f :=
  cylinderEquiv_left

lemma rightInverse_cylinderEquiv : LeftInverse cylinderEquiv.f inverseCylinderEquiv.f :=
  cylinderEquiv_right

lemma diskCoords_white (w : Band) :
    (squareToDisk.f (0, w)).val = (w.val : ℂ) := by
  have a : halfWidth 0 = 1 := by
    unfold halfWidth; change Real.sqrt (1-(0 : ℝ)^2) = _; simp
  change (⟨halfWidth 0 * w.val, 0⟩ : ℂ) = _
  rw [a, one_mul]
  rfl

end

end OAI.Geometry.Skein.SolidTorus
