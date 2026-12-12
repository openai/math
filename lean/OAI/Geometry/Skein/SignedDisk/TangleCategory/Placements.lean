import OAI.Geometry.Skein.CylinderSpacing
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidDiagram

/-!
Disk and interval placements in the box correspond to planar rescaling and stacking of collared
tangles.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory Skein
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace

variable {p q r s : OrderedConfig}

namespace PlaneEquiv

def center (a : DiskPlacement) : Skein.Euclidean 2 :=
  TangleCategory.planeEquiv.symm (a.y.center, a.z.center)

lemma atQ (a : DiskPlacement) (x) :
    TangleCategory.planeEquiv (center a + a.y.radius • x) =
      a.atQ (TangleCategory.planeEquiv x) := by
  rw [map_add, center, TangleCategory.planeEquiv.apply_symm_apply, map_smul]
  exact Prod.ext rfl (congrArg (fun r => a.z.center + r * (TangleCategory.planeEquiv x).2) a.scales)

def rescale (a : DiskPlacement) (x : Manifold.Collars.DiskPoint) : Manifold.Collars.DiskPoint :=
  ⟨center a + a.y.radius • x.val, planeEquiv_mem_openDisk.mp (by rw [atQ]; exact a.inDisk (plateCoords_inDisk x))⟩

lemma localRescaling (a : DiskPlacement) : LocalRescaling diskChart (rescale a) a.rescalingMap where
  inj := LeftInverse.injective a.at_read
  left x := by
    rw [show diskChart.map (rescale a x) = _ from atQ a x.val]
    exact a.read_at _

private lemma dim2 : Module.finrank ℝ (Skein.Euclidean 2) = 2 := by simp [Skein.Euclidean]

lemma jet (a : DiskPlacement) (x) :
    derivAt Manifold.Collars.planeDisk.toOpenManifold Manifold.Collars.planeDisk.toOpenManifold
      (rescale a) x =
      a.y.radius • ContinuousLinearMap.id ℝ (Skein.Euclidean 2) := by
  let f := fun z => center a + a.y.radius • z
  let D := a.y.radius • ContinuousLinearMap.id ℝ (Skein.Euclidean 2)
  have s :
      SmoothAt (Manifold.Collars.euclidean 2).toOpenManifold
        (Manifold.Collars.euclidean 2).toOpenManifold f x.val :=
    (smoothAt_self_iff dim2 dim2 _ _).mpr
      (.of_forall fun _ => contDiffAt_const.add D.contDiff.contDiffAt)
  have k : HasFDerivAt f D x.val := D.hasFDerivAt.const_add _
  have m := (plate_here _).smoothAt.d_comp ((localRescaling a).here x).smoothAt
  have e := s.d_comp (plate_here x).smoothAt
  have h :
      derivAt (Manifold.Collars.euclidean 2).toOpenManifold
        (Manifold.Collars.euclidean 2).toOpenManifold f x.val = D :=
    (d_self dim2 dim2 f x.val).trans k.fderiv
  rw [h, d_subtypeVal] at e
  rw [d_subtypeVal] at m
  exact m.symm.trans e

def place (a : DiskPlacement) :
    Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk Manifold.Collars.planeDisk where
  f := rescale a
  inj := fun x y h => diskChart.inj
    (((localRescaling a).left x).symm.trans (h ▸ (localRescaling a).left y))
  preservesOrientation.regular := (localRescaling a).here
  preservesOrientation.preserves := by
    intro x
    rw [Manifold.TangentOrientation.AtlasOrientation.PreservesAt, d_plateCoords, d_plateCoords]
    apply (Orientation.map_eq_iff_det_pos _ _
      (by rw [Fintype.card_fin]; exact dim2.symm)).mpr
    change 0 < (derivAt _ _ (rescale a) x).toLinearMap.det
    rw [jet]
    change 0 < LinearMap.det (a.y.radius • (LinearMap.id : Skein.Euclidean 2 →ₗ[ℝ] _))

    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos a.y.pos _

lemma rect (a : DiskPlacement) : IsAffineDisk (place a) :=
  ⟨center a, a.y.radius, a.y.pos, fun _ => rfl⟩

lemma plateCoords_place (a : DiskPlacement) (x) :
    plateCoords ((place a).f x) = a.atQ (plateCoords x) :=
  atQ _ _

lemma rescale_inj : Injective rescale := by
  intro a b e
  have h := congrArg Subtype.val (congrFun e 0)
  change center a + a.y.radius • (0 : Skein.Euclidean 2) = center b + b.y.radius • 0 at h
  simp only [smul_zero, add_zero] at h

  obtain ⟨i, j⟩ := Prod.mk.inj (TangleCategory.planeEquiv.symm.injective h)
  have k := jet a (0 : Manifold.Collars.DiskPoint)
  rw [e, jet b] at k
  obtain ⟨v, hv⟩ := exists_ne (0 : Skein.Euclidean 2)
  have t : a.y.radius = b.y.radius :=
    smul_left_injective ℝ hv (DFunLike.congr_fun k.symm v)
  exact DiskPlacement.ext (Scale.ext t i) (Scale.ext
    (a.scales.symm.trans (t.trans b.scales)) j)

private lemma place_ext {a b : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk} (h : a.f = b.f) :
    a = b := by
  cases a; cases b; congr

lemma place_onto {z : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
      Manifold.Collars.planeDisk} (h : IsAffineDisk z) :
    ∃ a, place a = z := by
  obtain ⟨c, r, p, h⟩ := h
  let m : PlanarRescaling :=
    ⟨⟨r, (TangleCategory.planeEquiv c).1, p⟩, ⟨r, (TangleCategory.planeEquiv c).2, p⟩⟩
  have i (x) : plateCoords (z.f x) = m.atQ (plateCoords x) := by
    rw [plateCoords, h, map_add, map_smul]
    rfl
  have w : MapsTo m.atQ openDisk openDisk := by
    intro u hu
    rw [← plateCoords_range] at hu
    obtain ⟨x, rfl⟩ := hu
    exact i x ▸ plateCoords_inDisk _
  let a : DiskPlacement := ⟨m, rfl, w⟩
  exact ⟨a, place_ext (funext fun x =>
    diskChart.inj ((plateCoords_place a x).trans (i x).symm))⟩

lemma yc_apart (b : OrderedPlacements) (x y) :
    yc ((place b.low).f x) < yc ((place b.high).f y) := by
  change (plateCoords ((place b.low).f x)).1 < (plateCoords ((place b.high).f y)).1
  rw [plateCoords_place, plateCoords_place]
  exact b.apart _ (plateCoords_inDisk x) _ (plateCoords_inDisk y)

def axis (b : OrderedPlacements) : OrderedPair where
  l := place b.low
  r := place b.high
  lo := rect b.low
  hi := rect b.high
  order := yc_apart b
  disjointRanges := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact (yc_apart b x y).ne (congrArg yc e.symm)

private lemma axis_ext {a b : OrderedPair} (hl : a.l = b.l) (hr : a.r = b.r) : a = b := by
  obtain ⟨⟨_, _, _⟩, _⟩ := a; obtain ⟨⟨_, _, _⟩, _⟩ := b
  dsimp at hl hr
  subst hl; subst hr; rfl

lemma axis_bij : Bijective axis := by
  constructor
  · intro a b h
    exact OrderedPlacements.ext (rescale_inj (congrArg (fun e => e.l.f) h))
      (rescale_inj (congrArg (fun e => e.r.f) h))
  intro a
  obtain ⟨l, p⟩ := place_onto a.lo
  obtain ⟨r, q⟩ := place_onto a.hi
  have k (u) (hu : u ∈ openDisk) (v) (hv : v ∈ openDisk) :
      (l.atQ u).1 < (r.atQ v).1 := by
    rw [← plateCoords_range] at hu hv
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨y, rfl⟩ := hv
    rw [← plateCoords_place, ← plateCoords_place, p, q]
    exact a.order x y

  exact ⟨⟨l, r, k⟩, axis_ext p q⟩

end PlaneEquiv

def axisEquiv : OrderedPlacements ≃ OrderedPair := Equiv.ofBijective _ PlaneEquiv.axis_bij

lemma row_map (p : OrderedConfig) : p.boundaryList = p.orderedDiagram.row.map SignedPoint.single :=
  List.map_ofFn.symm

private lemma extendEnds_of {p : Configuration Manifold.Collars.planeDisk} {s : Boundary}
    (h : p.w = diskChart.crop s.s) :
    extendEnds p = s.s := by
  change diskChart.extend p.w = _
  rw [h]
  exact diskChart.extend_crop (plateCoords_range.symm ▸ s.inDisk)

lemma transport_field (T : TangleOperations) (p : OrderedConfig) (a : DiskPlacement) :
    (T.send (PlaneEquiv.place a) p.config).w = diskChart.crop (p.orderedDiagram.place a).s := by
  have k := T.sends (PlaneEquiv.place a) p.config
  refine PushforwardFrame.unique ⟨k.1, k.2⟩ ?_ (PlaneEquiv.localRescaling a).here
  have j :=
    (PlaneEquiv.localRescaling a).pushforwardFrame (s := p.orderedDiagram.s)
      (plateCoords_range.symm ▸ p.orderedDiagram.inDisk)
  rw [show diskChart.crop p.orderedDiagram.s = p.config.w from diskChart.crop_extend _] at j
  exact j

lemma extendEnds_send (T : TangleOperations) (p : OrderedConfig) (a : DiskPlacement) :
    extendEnds (T.send (PlaneEquiv.place a) p.config) = (p.orderedDiagram.place a).s :=
  extendEnds_of (transport_field T p a)

lemma extendEnds_mix (T : TangleOperations) (e : OrderedPair) (p q : OrderedConfig) :
    extendEnds (T.union e.toSplitPlace p.config q.config) =
      (p.orderedDiagram.join q.orderedDiagram (axisEquiv.symm e)).s := by
  obtain ⟨b, rfl⟩ := axisEquiv.surjective e
  rw [axisEquiv.symm_apply_apply]
  apply extendEnds_of
  rw [T.union_eq]
  change (T.send (PlaneEquiv.place b.low) _).w + (T.send (PlaneEquiv.place b.high) _).w = _
  rw [transport_field, transport_field, ← diskChart.crop_add]
  rfl

def layouts (T : TangleOperations) : Juxtaposition T where
  orderedConfig e p q := (ordered_of_extendEnds_eq (extendEnds_mix T e p q)).some
  merge e p q := by
    rw [row_map, row_map p, row_map q]
    refine (congrArg (fun s : Boundary => s.row.map SignedPoint.single)
      (Boundary.ext (extendEnds_mix T e p q))).trans ?_
    rw [Boundary.row_join, List.map_append]

lemma orderedDiagram_cat {T : TangleOperations} (J : Juxtaposition T) (e : OrderedPair)
    (p q : OrderedConfig) :
    (J.cat e p q).orderedDiagram = p.orderedDiagram.join q.orderedDiagram (axisEquiv.symm e) :=
  Boundary.ext (extendEnds_mix T e p q)

lemma tangleEquiv_of_crop {a : DiskTangle p q} {x y : Boundary} {r : BasedTangle x y}
    (l : p.orderedDiagram = x) (k : q.orderedDiagram = y) (h : a.w = boxChart.crop r.field) :
    (tangleEquiv a).field = r.field := by
  subst x; subst y
  obtain ⟨b, rfl⟩ := tangleEquiv.surjective r
  rw [tangle_ext (h.trans (strand_crop b))]

lemma pushforwardFrame_tangleEquiv {x y : Boundary} (a : BasedTangle x y) (l : DiskPlacement) :
    PushforwardFrame (Prod.map (PlaneEquiv.place l).f id)
      (boxChart.crop a.field) (boxChart.crop (a.place l).field) :=
  (PlaneEquiv.localRescaling l).pushforwardFrame_up band (plateCoords_range.symm ▸ a.inDisk)

lemma pushforwardFrame_way (a : DiskTangle p q) (l : DiskPlacement) :
    PushforwardFrame (Prod.map (PlaneEquiv.place l).f id)
      a.w (boxChart.crop ((tangleEquiv a).place l).field) :=
  strand_crop a ▸ pushforwardFrame_tangleEquiv (tangleEquiv a) l

lemma crop_duo {x y : OrderedConfig} (l h : DiskPlacement)
    (D : BinaryPlacement (BoundarySite p q) (BoundarySite r s) (BoundarySite x y))
    (ls : D.l.f = Prod.map (PlaneEquiv.place l).f id)
    (rs : D.r.f = Prod.map (PlaneEquiv.place h).f id)
    (bare : D.bare)
    (a : DiskTangle p q) (b : DiskTangle r s) :
    (D.obj a b).w =
      boxChart.crop (((tangleEquiv a).place l).field + ((tangleEquiv b).place h).field) := by
  have m : PushforwardPair D.l.f D.r.f a.w b.w (D.obj a b).w :=
    ⟨D.innerL a b, D.innerR a b, bare a b⟩
  refine m.unique ?_ D.l.preservesOrientation.regular D.r.preservesOrientation.regular
  rw [boxChart.crop_add]
  exact (ls.symm ▸ pushforwardFrame_way a l).add (rs.symm ▸ pushforwardFrame_way b h)
    D.disjointRanges

lemma tangleEquiv_beside {T : TangleOperations} (J : Juxtaposition T)
    (e : OrderedPair) (a : DiskTangle p q) (b : DiskTangle r s) :
    (tangleEquiv ((Composition.beside (J := J) e p q r s).act a b)).field =
      ((tangleEquiv a).join (tangleEquiv b) (axisEquiv.symm e)).field := by
  apply tangleEquiv_of_crop (orderedDiagram_cat J e p r) (orderedDiagram_cat J e q s)

  obtain ⟨w, rfl⟩ := axisEquiv.surjective e
  rw [axisEquiv.symm_apply_apply]
  obtain ⟨l, u, bare⟩ := T.beside_eq (axisEquiv w).toSplitPlace
    p.config q.config r.config s.config
  exact crop_duo w.low w.high (Composition.beside (J := J) (axisEquiv w) p q r s).actual l u bare a
    b

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Vertical spacing ↔ slot fit/stack. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open Cylinder CylinderReparam PhasedTangle

private def subintervalOfInterval (g : Interval) : Subinterval :=
  ⟨⟨g.r, g.c, g.pos⟩, g.neg_one_le_lo, g.hi_le_one⟩

private def intervalOfSubinterval (s : Subinterval) : Interval :=
  ⟨⟨s.center, s.radius, s.pos⟩, by
    change |s.center|+s.radius ≤ 1
    have h := s.floor; have k := s.ceil
    unfold Scale.lo Scale.atX at h
    unfold Scale.hi Scale.atX at k
    exact (le_sub_iff_add_le).mp (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

def intervalEquivSubinterval : Interval ≃ Subinterval := ⟨subintervalOfInterval, intervalOfSubinterval, fun _ => rfl, fun _ => rfl⟩

def forkEquiv : CylinderReparam.OrderedPair ≃ AdjacentIntervals where
  toFun g := ⟨intervalEquivSubinterval g.l, intervalEquivSubinterval g.r, g.le⟩
  invFun t := ⟨intervalEquivSubinterval.symm t.left, intervalEquivSubinterval.symm t.right, t.gap⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma intervalEquivSubinterval_one : intervalEquivSubinterval 1 = .one := rfl

lemma forkEquiv_half : forkEquiv .half = .mid := by
  ext <;>
    norm_num [forkEquiv, intervalEquivSubinterval, subintervalOfInterval, OrderedPair.half, AdjacentIntervals.mid, AdjacentIntervals.juxtaposed, Subinterval.span, Scale.span]

lemma forkEquiv_early : forkEquiv .early = .earlier := by
  ext <;>
    norm_num [forkEquiv, intervalEquivSubinterval, subintervalOfInterval, OrderedPair.early, AdjacentIntervals.earlier, AdjacentIntervals.juxtaposed, Subinterval.span, Scale.span]

lemma forkEquiv_late : forkEquiv .late = .later := by
  ext <;>
    norm_num [forkEquiv, intervalEquivSubinterval, subintervalOfInterval, OrderedPair.late, AdjacentIntervals.later, AdjacentIntervals.juxtaposed, Subinterval.span, Scale.span]

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : OpenManifold n}

def scan (s : Subinterval) : RescalingMap (ℝ × E) where
  read := s.arg
  derivative _ := s.inverseDerivative
  smooth := (s.inv.smooth_const.atX contDiff_fst).prodMk contDiff_snd
  hasFDerivAt x := ((s.inv.has x.1).comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
  onto _ := s.inverseDerivative_onto

variable [FiniteDimensional ℝ E]

lemma scan_localRescaling {k : ℕ} {N : OpenManifold k}
    (p : CoordinateChart M E) (q : CoordinateChart N ℝ) {s : Subinterval} {f : N.X → N.X}
    (h : ∀ x, q.map (f x) = s.atX (q.map x)) :
    LocalRescaling (p.insert q) (Prod.map id f) (scan s) where
  inj := by
    refine LeftInverse.injective (g := Prod.map s.atX id) ?_
    exact fun _ => Prod.ext (s.at_read _) rfl
  left x := Prod.ext (by
    change s.read (q.map (f x.2)) = _
    rw [h, s.read_at]
    rfl) rfl

lemma slot_localRescaling (g : Interval) :
    LocalRescaling boxChart (Prod.map id g.bandMap) (scan (intervalEquivSubinterval g)) :=
  scan_localRescaling diskChart band fun _ => rfl

lemma span_localRescaling (g : Interval) :
    LocalRescaling tangleChart (Prod.map id g.f) (scan (intervalEquivSubinterval g)) :=
  scan_localRescaling diskChart TangleCategory.line fun _ => rfl

lemma rescale_crop (g : Interval) {p : Field (infiniteCylinder Manifold.Collars.planeDisk)}
    {s : ConormalField Space}
    (h : p.frame = tangleChart.crop s) :
    (g.pushMark p).frame = tangleChart.crop ((intervalEquivSubinterval g).send s) := by
  rw [g.pushMark_def]
  let f := Prod.map (@id Manifold.Collars.planeDisk.X) g.f
  let e := Prod.map (@id Manifold.Collars.planeDisk.X) g.toHomothety⁻¹.f
  change pullFrame (infiniteCylinder Manifold.Collars.planeDisk)
    (B := infiniteCylinder Manifold.Collars.planeDisk) e p.frame = tangleChart.crop
    ((scan (intervalEquivSubinterval g)).send s)
  rw [h]
  have l (y) : e (f y) = y := Prod.ext rfl (g.inv_cancel _)
  have r (y) : f (e y) = y := Prod.ext rfl (g.f_inv _)
  funext y
  rw [← r y]
  exact (((span_localRescaling g).here (e y)).pullFrame_inverse (g := e) (.of_forall l)).mp
    (congrFun ((span_localRescaling g).back_crop s) _)

variable {p q r : OrderedConfig}

lemma line_flat (a : boundaryTangles p q) :
    a.flat.field.frame = tangleChart.crop (basedEquiv a).field :=
  (tangleChart.crop_extend _).symm

lemma line_of_flat {a : boundaryTangles p q} {r : TangleWithEnds p q}
    (h : a.flat.field.frame = tangleChart.crop r.field) : basedEquiv a = r :=
  BasedTangle.ext ((congrArg _ h).trans (tangleChart.extend_crop (span_range.symm ▸
    (show MovieMap.support r.field ⊆ _ from r.inDisk))))

lemma through_crop (p : OrderedConfig) :
    (pull (infiniteCylinder Manifold.Collars.planeDisk) Prod.fst
        (unphasedBoundary p.config).field).frame =
      tangleChart.crop (productRegion p.orderedDiagram.s) :=
  funext fun z => ((span_crop_stationary p z.2 z.1).mpr rfl).symm

lemma line_through (p : OrderedConfig) :
    basedEquiv (p := p) (q := p) (constantDecoration (unphasedBoundary p.config)) =
      p.orderedDiagram.strand := by
  apply line_of_flat
  rw [constantDecoration_flat]
  exact through_crop p

variable [IntervalOperations]

lemma line_fit (a : boundaryTangles p q) (g : Interval) :
    basedEquiv (rescale a g) = (basedEquiv a).fit (intervalEquivSubinterval g) := by
  apply line_of_flat
  rw [rescale_flat]
  exact rescale_crop g (line_flat a)

lemma line_stack (a : boundaryTangles p q) (b : boundaryTangles q r)
    (g : CylinderReparam.OrderedPair) :
    basedEquiv (p := p) (q := r) (concat a b rfl g) =
      (basedEquiv a).stack (basedEquiv b) (forkEquiv g) := by
  apply line_of_flat
  rw [concat_flat, Field.frame_sub, Field.frame_add, rescale_crop g.l (line_flat a),
      rescale_crop g.r (line_flat b),
      show (unframedBoundary q r).src = unphasedBoundary q.config from rfl, through_crop q,
      ← tangleChart.crop_add, ← tangleChart.crop_sub]
  rw [show q.orderedDiagram.s = restrict (basedEquiv a).field 1
    from (basedEquiv a).rhs.symm]
  rfl

omit [IntervalOperations]

lemma tangleEquiv_line (a : boundaryTangles p q) :
    tangleEquiv (p := p) (q := q) a.tangle = basedEquiv a :=
  congrArg basedEquiv (DecoratedTangle.unphased_ext rfl)

lemma tangleEquiv_unit (T : TangleOperations) (p : OrderedConfig) :
    tangleEquiv (p := p) (q := p) (T.unit p.config) = p.orderedDiagram.strand := by
  apply BasedTangle.ext
  apply tangleEquiv_of_crop rfl rfl
  refine (T.isUnit p.config).trans ?_
  funext z
  rw [boxChart.crop_eq, pullFrame_fst, ← diskChart_crop p, diskChart.crop_eq]
  rfl

lemma unit_eq_through (T : TangleOperations) (p : OrderedConfig) :
    unframedEquiv (p := p) (q := p) (T.unit p.config) =
      constantDecoration (unphasedBoundary p.config) :=
  basedEquiv.injective ((tangleEquiv_unit T p).trans (line_through p).symm)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
