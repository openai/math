import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Representatives

/-!
Paths of tangle representatives induce movie comparisons compatible with vertical and horizontal
placement.
-/

/-! Vertical pair compatibility with track stack. -/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CylinderReparam

open LittleDisks Cylinder Set Manifold.Gluing Manifold.Cutting
open FramedFamily PhasedTangle PhasedTangle.OpenInclusion TangleCategory EnhancedSewing

variable [IntervalOperations] {Y : Manifold.Collars.OrientedManifold 2} {p q r : Configuration Y}

lemma concat_traverse (T : TangleOperations)
    (x : DecoratedTangle (Boundary.bare p q).signature) (y : DecoratedTangle
        (Boundary.bare q r).signature) :
    (concat x y rfl .half).tangle = (T.stack p q r).obj x.tangle y.tangle := by
  rw [cylinderOperations_unique T cylinderOperations, concat_orderedStack]
  exact ((BasicOperations.stackFamilyOrderedStack p q r).op.underlying_insert _).trans
    (congrArg (BasicOperations.stackFamilyOrderedStack p q r).op.insertRaw (by
      funext i; cases i <;> rfl))

end CylinderReparam

namespace SignedDisk.TangleCategory

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory Cylinder PhasedTangle CylinderReparam

variable {p q r : OrderedConfig}

lemma tangleEquiv_stack (T : TangleOperations) (a : DiskTangle p q) (b : DiskTangle q r) :
    tangleEquiv (p := p) (q := r) ((T.stack p.config q.config r.config).obj a b) =
      (tangleEquiv a).stack (tangleEquiv b) AdjacentIntervals.mid := by
  let := intervalActions
  have s := concat_traverse T (unframedEquiv a) (unframedEquiv b)
  refine (congrArg (tangleEquiv (p := p) (q := r)) s.symm).trans
    ((tangleEquiv_line _).trans ?_)
  rw [line_stack, forkEquiv_half]
  rfl

end SignedDisk.TangleCategory

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

def smoothTime (t : ℝ) := transition ((t+1)/2)

lemma smoothTime_mem (t) : smoothTime t ∈ unitIntervalSet :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma smoothTime_start : smoothTime (-1) = 0 := by norm_num [smoothTime, transition_zero]

lemma smoothTime_finish : smoothTime 1 = 1 := by norm_num [smoothTime, transition_one]

lemma smoothTime_film (t) : smoothTime (filmTime.map t) = transition t.val := by
  rw [smoothTime, time_eq]; congr 1; ring

lemma smoothTime_smooth : ContDiff ℝ ∞ smoothTime := by
  unfold smoothTime transition
  apply Real.smoothTransition.contDiff.comp
  fun_prop

lemma smoothTime_change : SmoothChangeOn R R univ unitIntervalSet smoothTime where
  maps := fun _ _ => smoothTime_mem _
  smooth := fun _ _ => (smoothAt_of_global (A := R) (B := R) smoothTime_smooth.contMDiff _).smoothGermWithin

lemma smoothTime_still : Still smoothTime := by
  intro b
  refine eventually_orderedSlices.mpr ⟨1/3, by norm_num, fun t h => ?_⟩
  cases b
  · change smoothTime t = smoothTime (-1)
    rw [smoothTime_start]
    exact Real.smoothTransition.zero_of_nonpos (by change 1/3 < -1*t at h; linarith)
  · change smoothTime t = smoothTime 1
    rw [smoothTime_finish]
    exact Real.smoothTransition.one_of_one_le (by change 1/3 < 1*t at h; linarith)

variable {p q : OrderedConfig} {K : BallOperations}

private lemma exists_basedIsotopy_of_objectPath {x y : TanglePresentation p q} (j : ObjectPath x.unframed y.unframed) :
    ∃ w : BasedIsotopy x.basedTangle y.basedTangle, ∀ t, w.step t = tangleRepresentative
      (j.curve (smoothTime t)) := by
  let m t := tangleRepresentative (j.curve (smoothTime t))
  let c t := (m t).toTangle
  have h : Tangle.IsFamily c :=
    ((TanglePresentation.plot (fun t => TanglePresentation.ofUnframed (j.curve (smoothTime t)))).mpr
    (j.smoothFamily.reparam smoothTime_change)).toTangleFamily
  have k : Still c :=
    fun b => (smoothTime_still b).mono fun _ ht => by unfold c m; rw [ht]
  have u : m (-1) = x.basedTangle := by unfold m; rw [smoothTime_start,j.start,x.tangleRepresentative_eq]
  have v : m 1 = y.basedTangle := by unfold m; rw [smoothTime_finish,j.finish,y.tangleRepresentative_eq]
  have l :=
    Isotopy.step_trace h k (congrArg BasedTangle.toTangle u) (congrArg BasedTangle.toTangle v)
  exact ⟨.ofIsotopy _ m l, fun t => BasedTangle.ext (congrArg Tangle.field (l t))⟩

def walk (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    BasedIsotopy x.basedTangle y.basedTangle :=
  (exists_basedIsotopy_of_objectPath j).choose

lemma walk_step (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) (t) :
    (walk x y j).step t = tangleRepresentative (j.curve (smoothTime t)) :=
  (exists_basedIsotopy_of_objectPath j).choose_spec t

lemma walk_unique {a b : MovieMap.Boundary} {x y : BasedTangle a b}
    {u v : BasedIsotopy x y} (h : ∀ t, u.step t = v.step t) : u = v := by
  have e : u.isotopy = v.isotopy := Isotopy.unique fun t => congrArg BasedTangle.toTangle (h t)
  exact BasedIsotopy.ext (congrArg (fun m => m.field) e)

lemma walk_constant (x : TanglePresentation p q) :
    walk x x (.constant x.unframed) = BasedIsotopy.const x.basedTangle :=
  walk_unique fun t => (walk_step ..).trans <|
    x.tangleRepresentative_eq.trans (BasedTangle.ext (congrArg Tangle.field
          (Isotopy.step_const _ t).symm))

lemma frame_slice (s : ConormalField SpaceTime) (t : OpenUnit) :
    pullFrame boxInterior (fun z => (z, t)) (movieChart.crop s) =
      boxChart.crop (restrict s (filmTime.map t)) := by
  funext z
  have eq : derivAt boxInterior (Ambient Manifold.Collars.planeCylinder) (fun z => (z, t)) z =
      ContinuousLinearMap.inl ℝ _ _ :=
    (smoothAt_id.d_pair (smoothAt_const (B := openUnitInterval) t)).trans (by rw [d_id, d_const]; rfl)
  change movieChart.crop s (z, t) ∘L derivAt boxInterior (Ambient Manifold.Collars.planeCylinder) _
    z = _
  rw [movieChart.crop_eq, boxChart.crop_eq, eq]
  apply DFunLike.ext
  intro v
  change TangleCategory.planeEquiv.symm (s _ (twice 0, _)) = _
  rw [map_zero]
  rfl

section
variable [HasMovieOperations] {x y : TanglePresentation p q}

lemma representsMovie_run (K : BallOperations) (j : ObjectPath x.unframed y.unframed)
    (hj : ConstantNearEnds j.curve) (w : BasedIsotopy x.basedTangle y.basedTangle)
    (h : ∀ t, w.step (filmTime.map t) = tangleRepresentative (j.curve t.val)) :
    RepresentsMovie (j.traceMovie K hj) w.toBasedMovie := by
  obtain ⟨d, e⟩ := MoviePresentation.of_take K w.toBasedMovie
  have cap := d.represents
  rw [e] at cap
  refine eq_run j hj d.movie ?_ ▸ cap
  refine ⟨cap.pins, fun t => Field.ext ?_ ?_⟩
  · change pullFrame boxInterior _ d.movie.val.w = (j.curve t.val).tangle.w
    erw [cap.frame, frame_slice]
    change boxChart.crop (w.step (filmTime.map t)).field = _
    rw [h]
    exact (TanglePresentation.ofUnframed _).crop.symm
  · change (d.movie.val.u ∘ _) / 1 = (j.curve t.val).phase
    rw [d.movie.admissible.bare rfl, DecoratedTangle.phase_one, div_one]
    rfl

lemma representsMovie_trace (K : BallOperations) (j : ObjectPath x.unframed y.unframed) :
    RepresentsMovie (j.trace K) (walk x y j).toBasedMovie :=
  representsMovie_run K j.flattenEnds j.flattenEnds_constantNearEnds _ (fun t => by
    rw [walk_step, smoothTime_film]
    rfl)

def MoviePresentation.track (K : BallOperations) (x y : TanglePresentation p q)
    (j : ObjectPath x.unframed y.unframed) :
    MoviePresentation K x y :=
  ⟨_, _, representsMovie_trace K j⟩

end

lemma compactlyParametrized_still {s : ℝ → ConormalField Space} (h : Still s) :
    CompactlyParametrized s := by
  refine ⟨Icc (-1) 1, isCompact_Icc, fun t => ?_⟩
  rcases le_total t (-1) with k|k
  · exact ⟨_, ⟨le_rfl, by norm_num⟩, ray_le_initial (h _) k⟩
  rcases le_total 1 t with l|l
  · exact ⟨_, ⟨by norm_num, le_rfl⟩, ray_le_terminal (h _) l⟩
  exact ⟨_, ⟨k, l⟩, rfl⟩

lemma TanglePresentation.wide {p q : ℝ → OrderedConfig} (x : ∀ t, TanglePresentation (p t) (q t))
    (h : TangleFamily (fun t => (x t).basedTangle.field))
      (k : Still (fun t => (x t).basedTangle.field)) :
    DecoratedTangleFamilyOn R univ (fun t => (x t).unframed) :=
  (TanglePresentation.plot x).mp (.ofplot h (compactlyParametrized_still k))

lemma normalize_zero : normalize 0 = -1 := by norm_num [normalize_eq]

lemma normalize_one : normalize 1 = 1 := by norm_num [normalize_eq]

lemma normalize_change : SmoothChangeOn R R unitIntervalSet univ normalize where
  maps := fun _ _ => trivial
  smooth := fun _ _ => (normalize_smooth _).smoothGermWithin

lemma nonempty_objectPath_iff_isotopic (x y : TanglePresentation p q) :
    Nonempty (ObjectPath x.unframed y.unframed) ↔ Isotopic x.basedTangle y.basedTangle := by
  constructor
  · rintro ⟨j⟩; exact ⟨walk x y j⟩
  rintro ⟨w⟩
  have a :=
    TanglePresentation.wide (fun t => TanglePresentation.ofBasedTangle (w.step t)) w.steps fun b =>
    (w.isotopy.pause b).mono fun _ e => congrArg Tangle.field e
  refine ⟨⟨_, ?_, ?_, a.reparam normalize_change⟩⟩
  · exact congrArg TanglePresentation.unframed (TanglePresentation.basedTangle_injective
        (show w.step _ = _ by rw [normalize_zero, w.start]))
  · exact congrArg TanglePresentation.unframed (TanglePresentation.basedTangle_injective
        (show w.step _ = _ by rw [normalize_one, w.finish]))

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open CylinderReparam

variable {p q r : OrderedConfig}

lemma TanglePresentation.rods_unframed (x : TanglePresentation p q) :
    basedEquiv x.unframed = x.basedTangle :=
  (tangleEquiv_line x.unframed).symm.trans x.tangleRepresentative_eq

def strand (T : TangleOperations) (p : OrderedConfig) : TanglePresentation p p where
  way := T.unit p.config
  unframed := constantDecoration (unframedBoundary p p).src
  basedTangle := p.orderedDiagram.strand
  unframed_eq := congrArg DecoratedTangle.tangle (unit_eq_through T p).symm
  based_eq := tangleEquiv_unit T p

variable [IntervalOperations]

structure StackPlacement (g : CylinderReparam.OrderedPair) where
  tray : AdjacentIntervals
  cut : tray = forkEquiv g
  serve {p q r : OrderedConfig} (x : TanglePresentation p q) (y : TanglePresentation q r) : DiskTangle p r
  star_eq {p q r : OrderedConfig} (x : TanglePresentation p q) (y : TanglePresentation q r) :
    (concat x.unframed y.unframed rfl g).tangle = serve x y

instance (g : CylinderReparam.OrderedPair) : Subsingleton (StackPlacement g) where
  allEq := by
    rintro ⟨_, e, _, h⟩ ⟨_, f, _, k⟩
    cases e; cases f
    congr
    funext _ _ _ x y
    exact (h x y).symm.trans (k x y)

namespace StackPlacement

def half (T : TangleOperations) : StackPlacement .half where
  tray := AdjacentIntervals.mid
  cut := forkEquiv_half.symm
  serve {p q r} x y := (T.stack p.config q.config r.config).obj x.way y.way
  star_eq x y := (concat_traverse T x.unframed y.unframed).trans
    (congrArg₂ _ x.unframed_eq y.unframed_eq)

variable {g : CylinderReparam.OrderedPair}

def name (t : AdjacentIntervals) (e : t = forkEquiv g) : StackPlacement g :=
  ⟨t, e, _, fun _ _ => rfl⟩

def flex (g : CylinderReparam.OrderedPair) : StackPlacement g := name _ rfl

def late : StackPlacement .late := name _ forkEquiv_late.symm

def early : StackPlacement .early := name _ forkEquiv_early.symm

def stack (b : StackPlacement g) (x : TanglePresentation p q) (y : TanglePresentation q r) :
    TanglePresentation p r where
  way := b.serve x y
  unframed := concat x.unframed y.unframed rfl g
  basedTangle := x.basedTangle.stack y.basedTangle b.tray
  unframed_eq := b.star_eq x y
  based_eq := by
    rw [b.cut, ← b.star_eq]
    exact (tangleEquiv_line _).trans ((line_stack x.unframed y.unframed g).trans
      (congrArg₂ (fun u v => BasedTangle.stack u v _) x.rods_unframed y.rods_unframed))

end StackPlacement

abbrev vertical (p q r : OrderedConfig) (g : CylinderReparam.OrderedPair) :=
  joinOp (e := unframedBoundary p q) (d := unframedBoundary q r) rfl g

variable [HasMovieOperations]
variable {K : BallOperations} {g : CylinderReparam.OrderedPair}
  {x x' : TanglePresentation p q} {y y' : TanglePresentation q r}

def MoviePresentation.stack (a : MoviePresentation K x x') (d : MoviePresentation K y y')
    (b : StackPlacement g) :
    MoviePresentation K (b.stack x y) (b.stack x' y') where
  movie := placeBinary (TangleCategory.vertical p q r g) a.movie d.movie
  basedMovie := a.basedMovie.stack d.basedMovie b.tray
  represents := by
    have e := (b.stack x y).crop
    change _ = boxChart.crop (x.basedTangle.stack y.basedTangle b.tray).field at e
    rw [b.cut] at e
    change RepresentsMovie (placeBinary _ _ _) (a.basedMovie.stack d.basedMovie b.tray)
    rw [b.cut]
    exact a.represents.stack d.represents _ _ (joinSpec _ _).placeL (joinSpec _ _).placeR e

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open CylinderReparam

/-- Motion of the slot on movie time. -/
def sweep (g h : Interval) (t : ℝ) : Subinterval := intervalEquivSubinterval (g.slide h (smoothTime t))

lemma sweep_plot (g h : Interval) : Subinterval.plot (sweep g h) := by
  have smooth (a b : ℝ) :
      ContDiff ℝ ∞ (fun t => (1-CylinderReparam.cutoff (smoothTime t))*a+CylinderReparam.cutoff (smoothTime t)*b) := by
    simp_rw [cutoff_eq (smoothTime_mem _)]
    exact ((contDiff_const.sub smoothTime_smooth).mul contDiff_const).add
      (smoothTime_smooth.mul contDiff_const)
  refine ⟨⟨smooth _ _, smooth _ _⟩, _, lt_min g.pos h.pos, fun t => ?_⟩
  have u := cutoff_nonneg (smoothTime t)
  have v := sub_nonneg.mpr (cutoff_le (smoothTime t))
  calc
    _ = (1-CylinderReparam.cutoff (smoothTime t))*min g.r h.r + CylinderReparam.cutoff (smoothTime t)*min g.r h.r := by ring
    _ ≤ (1-CylinderReparam.cutoff (smoothTime t))*g.r + CylinderReparam.cutoff (smoothTime t)*h.r :=
      add_le_add
        (mul_le_mul_of_nonneg_left (min_le_left ..) v)
        (mul_le_mul_of_nonneg_left (min_le_right ..) u)
    _ = _ := rfl

lemma sweep_start (g h : Interval) : sweep g h (-1) = intervalEquivSubinterval g := by
  rw [sweep, smoothTime_start, Interval.slide_zero]

lemma sweep_finish (g h : Interval) : sweep g h 1 = intervalEquivSubinterval h := by
  rw [sweep, smoothTime_finish, Interval.slide_one]

def sweep₂ (g h : CylinderReparam.OrderedPair) (t : ℝ) : AdjacentIntervals :=
  forkEquiv (g.slide h (smoothTime t))

lemma sweep₂_plot (g h : CylinderReparam.OrderedPair) : AdjacentIntervals.plot (sweep₂ g h) :=
  ⟨sweep_plot .., sweep_plot ..⟩

lemma sweep₂_start (g h : CylinderReparam.OrderedPair) : sweep₂ g h (-1) = forkEquiv g := by
  rw [sweep₂, smoothTime_start, OrderedPair.slide_zero]

lemma sweep₂_finish (g h : CylinderReparam.OrderedPair) : sweep₂ g h 1 = forkEquiv h := by
  rw [sweep₂, smoothTime_finish, OrderedPair.slide_one]

variable [IntervalOperations] {p q r s : OrderedConfig}

lemma walk_fit (x : TanglePresentation p q) (g h : Interval) {u v : TanglePresentation p q}
    (j : ObjectPath u.unframed v.unframed)
    (e : j.curve = (rescalePath x.unframed g h).curve)
    (t) :
    (walk u v j).step t = x.basedTangle.fit (sweep g h t) := by
  rw [walk_step, e, rescalePath_curve]
  exact (tangleEquiv_line _).trans ((line_fit ..).trans (by rw [TanglePresentation.rods_unframed]; rfl))

lemma walk_stack (x : TanglePresentation p q) (y : TanglePresentation q r)
    (g h : CylinderReparam.OrderedPair) {u v : TanglePresentation p r}
    (j : ObjectPath u.unframed v.unframed)
    (e : j.curve = (concatPath x.unframed y.unframed rfl g h).curve)
    (t) :
    (walk u v j).step t = x.basedTangle.stack y.basedTangle (sweep₂ g h t) := by
  rw [walk_step, e]
  exact (tangleEquiv_line _).trans ((line_stack x.unframed y.unframed (g.slide h _)).trans
    (by rw [TanglePresentation.rods_unframed,TanglePresentation.rods_unframed]; rfl))

omit [IntervalOperations] in
lemma strand_nil_blank (T : TangleOperations) : (strand T .nil).way.w = 0 := by
  have e : OrderedConfig.nil.config.w = 0 := by
    funext x
    simp [OrderedConfig.nil, emptyConfig, FramedPoints.w, FramedPoints.empty]
  exact (T.isUnit OrderedConfig.nil.config).trans (by rw [e]; rfl)

omit [IntervalOperations] in
lemma strand_nil (T : TangleOperations) :
    (strand T .nil).way = SignedDisk.emptyTangle :=
  tangle_ext (strand_nil_blank _)

lemma left_strand_stationary (T : TangleOperations) (p : OrderedConfig) (t) :
    (unitorL (strand T p).unframed).curve t = (strand T p).unframed :=
  rescale_constantDecoration (unframedBoundary p p).src _

variable [HasMovieOperations]

omit [IntervalOperations]

lemma moviePresentation_stationary (K : BallOperations) (x : TanglePresentation p q)
    (j : ObjectPath x.unframed x.unframed)
    (h : ∀ t, j.curve t = x.unframed) :
    MoviePresentation.track K x x j = MoviePresentation.idle K x := by
  have : j = .constant x.unframed := by
    cases j with | mk curve =>
      cases (funext h : curve = fun _ => x.unframed)
      rfl
  subst j
  apply MoviePresentation.take_injective
  exact congrArg BasedIsotopy.toBasedMovie (walk_constant x)

lemma moviePresentation_blank (K : BallOperations) (x y : TanglePresentation p q)
    (j : ObjectPath x.unframed y.unframed)
    (h : ∀ t, j.curve t = x.unframed) (e : x.way.w = 0) :
    clearFrame (MoviePresentation.track K x y j).clearFilm = 0 := by
  have : y = x := TanglePresentation.unframed_injective (j.finish.symm.trans (h _))
  subst y
  rw [moviePresentation_stationary K x j h, ← MoviePresentation.clear_frame]
  change constantFrame x.unframed.tangle = _
  rw [x.unframed_eq]
  funext t
  rw [constantFrame_eq, e]
  rfl

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open CylinderReparam

variable {T : TangleOperations} {J : Juxtaposition T}
variable {p q r s i j : OrderedConfig}

/-- Binary operation type with local slots. -/
abbrev LineOp (p q r s i j : OrderedConfig) :=
  Insertion (inputs (unframedBoundary p q) (unframedBoundary r s)) (unframedBoundary i j).signature

def sideOp (m : Composition J p q r s i j) : LineOp p q r s i j := by
  let f := m.actual
  refine unphasedInsertion (PhasedTangle.both f.l f.r) ?_
    (fun a => f.obj (a false) (a true)) ?_ ?_
  · rintro (_|_) (_|_) h
    · exact (h rfl).elim
    · exact f.disjointRanges
    · exact f.disjointRanges.symm
    · exact (h rfl).elim
  · exact fun a => PhasedTangle.both (f.innerL ..) (f.innerR ..)
  · exact fun _ _ => (f.outside ..).mono
      (compl_subset_compl.mpr
        (union_subset (subset_iUnion _ false) (subset_iUnion _ true)))

structure SidePlacement (J : Juxtaposition T) (p q r s i j : OrderedConfig) where
  bin : OrderedPlacements
  axis : SignedDisk.OrderedPair
  agrees : axisEquiv bin = axis
  left : J.cat axis p r = i
  right : J.cat axis q s = j

namespace SidePlacement

def usual (J : Juxtaposition T) (e : SignedDisk.OrderedPair) (p q r s : OrderedConfig) :
    SidePlacement J p q r s (J.cat e p r) (J.cat e q s) :=
  ⟨_, e, axisEquiv.apply_symm_apply _, rfl, rfl⟩

universe u

@[elab_as_elim]
def usual_cases {motive : ∀ {i j}, SidePlacement J p q r s i j → Sort u}
    (f : ∀ e, motive (usual J e p q r s))
    (w : SidePlacement J p q r s i j) :
    motive w := by
  obtain ⟨b, e, a, rfl, rfl⟩ := w
  cases (axisEquiv.eq_symm_apply.mpr a).symm
  exact f e

variable (w : SidePlacement J p q r s i j)

def move : Composition J p q r s i j :=
  Eq.ndrec (motive := fun t => Composition J p q r s t j)
    (Eq.ndrec (motive := fun t => Composition J p q r s _ t)
      (Composition.beside w.axis p q r s) w.right) w.left

abbrev op := sideOp w.move

def join (x : TanglePresentation p q) (y : TanglePresentation r s) : TanglePresentation i j where
  way := w.move.act x.way y.way
  unframed := applyBinary w.op x.unframed y.unframed
  basedTangle := tangleEquiv (w.move.act x.way y.way)
  unframed_eq := congrArg₂ w.move.act x.unframed_eq y.unframed_eq
  based_eq := rfl

lemma slots :
    (w.op.placements false).f = Prod.map (PlaneEquiv.place w.bin.low).f id ∧
    (w.op.placements true).f = Prod.map (PlaneEquiv.place w.bin.high).f id := by
  induction w using usual_cases
  rename_i e
  obtain ⟨b, rfl⟩ := axisEquiv.surjective e
  simp only [usual, axisEquiv.symm_apply_apply]
  obtain ⟨l, r, -⟩ := T.beside_eq (axisEquiv b).toSplitPlace
    p.config q.config r.config s.config
  exact ⟨l, r⟩

lemma west : p.orderedDiagram.join r.orderedDiagram w.bin = i.orderedDiagram := by
  induction w using usual_cases
  exact (orderedDiagram_cat ..).symm

lemma east : q.orderedDiagram.join s.orderedDiagram w.bin = j.orderedDiagram := by
  induction w using usual_cases
  exact (orderedDiagram_cat ..).symm

def sized (J : Juxtaposition T) (b : OrderedPlacements)
    (l : p.orderedDiagram.join r.orderedDiagram b = i.orderedDiagram)
    (h : q.orderedDiagram.join s.orderedDiagram b = j.orderedDiagram) :
      SidePlacement J p q r s i j :=
  ⟨b, axisEquiv b, rfl,
   orderedDiagram_injective (by rw [orderedDiagram_cat, axisEquiv.symm_apply_apply, l]),
   orderedDiagram_injective (by rw [orderedDiagram_cat,axisEquiv.symm_apply_apply,h])⟩

lemma based_join (x : TanglePresentation p q) (y : TanglePresentation r s) :
    (w.join x y).basedTangle.field = (x.basedTangle.join y.basedTangle w.bin).field := by
  rw [← x.based_eq, ← y.based_eq]
  induction w using usual_cases
  exact tangleEquiv_beside J _ x.way y.way

end SidePlacement

def movieEquivAs {p q p' q' : MovieMap.Boundary}
    {x y : BasedTangle p q} (m : BasedMovie x y)
    {x' y' : BasedTangle p' q'}
    (l : p = p') (r : q = q')
    (a : x'.field = x.field) (b : y'.field = y.field) :
    BasedMovie x' y' where
  field := m.field
  movieFamily := m.movieFamily
  west := l ▸ m.west
  east := r ▸ m.east
  bottom := m.bottom.trans a.symm
  top_eq := m.top_eq.trans b.symm
  lhs := l ▸ m.lhs
  rhs := r ▸ m.rhs
  inDisk := m.inDisk

variable [HasMovieOperations] {K : BallOperations}
variable {x x' : TanglePresentation p q} {y y' : TanglePresentation r s}

def MoviePresentation.join (a : MoviePresentation K x x') (d : MoviePresentation K y y')
    (w : SidePlacement J p q r s i j) :
    MoviePresentation K (w.join x y) (w.join x' y') where
  movie := placeBinary w.op a.movie d.movie
  basedMovie := movieEquivAs (a.basedMovie.join d.basedMovie w.bin) w.west w.east (w.based_join x y) (w.based_join x' y')
  represents := by
    have h := (w.join x y).crop
    rw [w.based_join] at h
    exact (a.represents.join d.represents w.op w.bin w.slots.1 w.slots.2 h).congr
      (w.based_join x y).symm rfl

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Paths with distinguished endpoints. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

namespace Motion

inductive PathTime where
  | lo
  | hi
  | along (t : ℝ)

def PathTime.pos : PathTime → ℝ
  | .lo => -1
  | .hi => 1
  | .along t => t

def parametrize (t : ℝ) : PathTime :=
  if t = -1 then .lo else if t = 1 then .hi else .along t

lemma parametrize_start : parametrize (-1) = .lo := by simp [parametrize]

lemma parametrize_finish : parametrize 1 = .hi := by norm_num [parametrize]

lemma parametrize_pos (t : ℝ) : (parametrize t).pos = t := by
  unfold parametrize; split
  · subst t; rfl
  split
  · subst t; rfl
  · rfl

def smoothParam (t : ℝ) : ℝ := 2 * transition t - 1

lemma smoothParam_smooth : ContDiff ℝ ∞ smoothParam := by
  have : ContDiff ℝ ∞ transition :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  unfold smoothParam
  fun_prop

lemma smoothParam_zero : smoothParam 0 = -1 := by norm_num [smoothParam, transition_zero]

lemma smoothParam_one : smoothParam 1 = 1 := by norm_num [smoothParam, transition_one]

def timeAt (t : ℝ) := parametrize (smoothParam t)

lemma timeAt_zero : timeAt 0 = .lo := by rw [timeAt, smoothParam_zero, parametrize_start]

lemma timeAt_one : timeAt 1 = .hi := by rw [timeAt, smoothParam_one, parametrize_finish]

lemma timeAt_bound (s : PathTime → ConormalField Space) :
    CompactlyParametrized (fun t => s (timeAt t)) := by
  refine ⟨Icc 0 1, isCompact_Icc, fun t => ?_⟩
  rcases le_total t 0 with l|l
  · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    have h : transition t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [timeAt, smoothParam, h, transition_zero]
  rcases le_total 1 t with r|r
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    have h : transition t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [timeAt, smoothParam, h, transition_one]
  · exact ⟨_, ⟨l, r⟩, rfl⟩

/-- Roles along a path. -/
abbrev TangleFamily (p q : PathTime → OrderedConfig) := ∀ t, TanglePresentation (p t) (q t)

variable {p q : PathTime → OrderedConfig}

def IsSmoothFamily (x : Motion.TangleFamily p q) :=
  BasedTangle.curve (fun t => (x (parametrize t)).basedTangle)

lemma IsSmoothFamily.wide {x : Motion.TangleFamily p q} (h : IsSmoothFamily x) :
    DecoratedTangleFamilyOn R unitIntervalSet (fun t => (x (timeAt t)).unframed) :=
  ((TanglePresentation.plot (fun t => x (timeAt t))).mp
    (BoundedIsotopy.ofplot (h.tangleFamily.comp smoothParam_smooth)
      (timeAt_bound (fun t => (x t).basedTangle.field)))).reparam
    (show SmoothChangeOn R R unitIntervalSet univ id from ⟨fun _ _ => trivial,
          SmoothChangeOn.refl.smooth⟩)

abbrev wide {h : EnhancedSewing.PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    {b : PathTime → Background h M} (x : ∀ t, DecoratedTangle (b t)) :=
  DecoratedTangleFamilyOn R unitIntervalSet (fun t => x (timeAt t))

def pathOfFamily {h : EnhancedSewing.PhaseMode} {M : Manifold.Collars.CollaredPiece 2}
    {b : Background h M}
    (x : PathTime → DecoratedTangle b) (hx : wide x) :
    ObjectPath (x .lo) (x .hi) :=
  ⟨_, congrArg _ timeAt_zero, congrArg _ timeAt_one, hx⟩

abbrev tanglePath {p q : OrderedConfig} (x : PathTime → TanglePresentation p q)
    (hx : IsSmoothFamily x) :
    ObjectPath (x .lo).unframed (x .hi).unframed :=
  pathOfFamily (fun t => (x t).unframed) hx.wide

end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
