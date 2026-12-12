import OAI.Geometry.ExoticSphere.AnnularWords.SheetFactorization
import OAI.Geometry.ExoticSphere.Sweep.ColoredLink
import OAI.Geometry.ExoticSphere.Sweep.GraphHomotopy
import OAI.Geometry.Skein.ColoredLinks
import OAI.Geometry.Skein.CylinderMovie.GradedEvaluation

/-!
Identify the reduced vacuum value of a graph movie and describe the slices obtained by adding a
fixed background frame.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {Y : Manifold.Collars.OrientedManifold 2}

abbrev vacuumSite (Y : Manifold.Collars.OrientedManifold 2) : MarkedSurface Y where
  tint := emptyBoundary Y.cylinder
  act := WeightedTangle.emptyTangle Y.cylinder
  markedSites := ∅
  fin := finite_empty
  footprints _ := iff_of_false (fun h => h rfl) id

lemma MarkedSurface.hollow (b : MarkedSurface Y) :
    b.cylinderSite.fiber 1 = emptyBoundary Y.cylinder :=
  ite_eq_right one_ne_zero

lemma hollow_extend {M : Manifold.Collars.CollaredPiece 2}
    (P : ∀ (s : WeightedTangle.Boundary M), DecoratedTangle s → Prop)
    {s t : WeightedTangle.Boundary M} {x : DecoratedTangle s} {y : DecoratedTangle t}
    (e : s = t) (w : frame x = frame y) :
    P s x → P t y := by
  subst t
  cases frame_ext w
  exact id

lemma MarkedSurface.thin (b : MarkedSurface Y)
    (P : ∀ (s : WeightedTangle.Boundary Y.cylinder), DecoratedTangle s → Prop)
      (h : P _ b.emptyAuxiliary) :
    P _ (WeightedTangle.emptyTangle _) :=
  hollow_extend P b.hollow b.vacancy_lays h

section

variable [CompactSpace Y.X] (K : BallOperations)
    {g : FramedInsertion.Graph Y.toOpenManifold} {l m r : OpenUnit}

def vacuumMovie (g : FramedInsertion.Graph Y.toOpenManifold) :
    Movie K (WeightedTangle.emptyTangle Y.cylinder) (WeightedTangle.emptyTangle Y.cylinder) :=
  ⟨preview K g,
    (vacuumSite Y).thin
      (fun _ x => BallGerm.Admissible .bare (strip x x).L (preview K g) ∧
        EndCondition x x (preview K g).field)
      (graphMovie K (vacuumSite Y) g).prop⟩

private lemma thin_series
    (P : ∀ (s : WeightedTangle.Boundary Y.cylinder) (x : DecoratedTangle s),
      (FramedInsertion.Graph Y.toOpenManifold → Movie K x x) → Prop)
    (b : MarkedSurface Y)
    (h : P _ _ (graphMovie K b)) :
    P _ _ (vacuumMovie K) :=
  b.thin (fun s x => ∀ a : FramedInsertion.Graph Y.toOpenManifold → Movie K x x,
    (∀ z, (a z).val = preview K z) → P s x a)
    (fun a e => (show graphMovie K b = a from funext fun z =>
      Subtype.ext (e z).symm) ▸ h) (vacuumMovie K) (fun _ => rfl)

lemma vacuumMovie_replays {G : ℝ → FramedInsertion.Graph Y.toOpenManifold}
    (s : Graph.Smoothly R G) :
    Isotopic (vacuumMovie K (G 0)) (vacuumMovie K (G 1)) :=
  thin_series K (fun _ _ a => Isotopic (a (G 0)) (a (G 1))) (vacuumSite Y)
    ((rolling K (vacuumSite Y) s (show IsCompact unitIntervalSet from isCompact_Icc)).motion)

lemma MovieInterval.vacuumMovie (h : MovieInterval g l r) :
    InitialSlice (vacuumMovie K g) l ∧ FinalSlice (vacuumMovie K g) r :=
  thin_series K (fun _ _ a => InitialSlice (a g) l ∧ FinalSlice (a g) r) (vacuumSite Y)
    ⟨h.low.early K _, h.high.late K _⟩

structure RestrictedMovie (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit) : Prop where
  le : l ≤ r
  low : RegularTime g l
  high : RegularTime g r

omit [CompactSpace Y.X] in
abbrev RegularEnds.reduce {b : MarkedSurface Y} (i : RegularEnds b g l r) : RestrictedMovie g l r :=
  ⟨i.le, i.low.regularTime, i.high.regularTime⟩

abbrev MovieInterval.reduce (h : MovieInterval g l r) : RestrictedMovie g l r :=
  (h.regularEnds (vacuumSite Y)).reduce

abbrev RestrictedMovie.join (h : RestrictedMovie g l m) (k : RestrictedMovie g m r) :
    RestrictedMovie g l r :=
  ⟨h.le.trans k.le, h.low, k.high⟩

abbrev RegularTime.vacuumSlice (h : RegularTime g l) : DecoratedTangle (emptyBoundary Y.cylinder) :=
  regularSlice (vacuumMovie K g) (h.movie_regular K)

abbrev RestrictedMovie.submovie (h : RestrictedMovie g l r) :
    Movie K (h.low.vacuumSlice K) (h.high.vacuumSlice K) :=
  clip (vacuumMovie K g) _ _ h.le

variable [HasMovieOperations] {K} {O : OrdinaryTheory} (B : WeightedTangle.MovieEvaluation K O)

abbrev RestrictedMovie.mark (h : RestrictedMovie g l r) : Arrow O.interpretation (vac Y.cylinder) :=
  B.evaluate (h.submovie K)

namespace RestrictedMovie

lemma mul (h : RestrictedMovie g l m) (k : RestrictedMovie g m r) :
    (h.join k).mark B = k.mark B * h.mark B := by
  unfold mark
  rw [← B.splice]
  apply B.replays
  exact motion_split (vacuumMovie K g) _ _ _ h.le k.le (.inl <| by
    rintro _ ⟨_, d, _⟩
    exact (List.not_mem_nil d).elim)

lemma regularThroughout (h : RestrictedMovie g l r) (f : RegularThroughout g l r) :
    ∃ j : ObjectPath (h.low.vacuumSlice K) (h.high.vacuumSlice K),
      (∀ t, frame (j.curve t) = g.slice (clipTime l r t)) ∧
      h.mark B = O.transport.transportId (ClosedPath.ofIsotopy O.labels j) := by
  obtain ⟨j, s, c, e⟩ := (view_self (vacuumMovie K g) _).carriesOn_smooth
    (carriesOn_self _ (h.low.movie_regular K) (h.high.movie_regular K) h.le)
    (fun _ m => (f _ m).movie_regular K)
  refine ⟨j, fun t => congrArg frame (e t), ?_⟩
  have w : h.submovie K = j.traceMovie K s := eq_run _ _ _ c
  rw [mark, w, B.eval_isotopy]

end RestrictedMovie

omit [CompactSpace Y.X] in
lemma segmentValue_turn {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M}
    {x y z w : DecoratedTangle s}
    {a : Movie K x y} {c : Movie K z w}
    (e : x = z) (f : y = w)
    (m : BallGerm.Motion .bare (ambientWeight s) a.val c.val) :
    B.evaluate a = B.evaluate c := by
  subst z
  subst w
  exact B.replays m

lemma MovieInterval.mark (h : MovieInterval g l r) :
    h.reduce.mark B = B.evaluate (Sweep.Graph.vacuumMovie K g) :=
  let e := h.vacuumMovie K
  Eq.symm <| segmentValue_turn B e.1.start.symm e.2.finish.symm
    (motion_clip e.1 e.2 h.lt.le)

end

def faceSign (g : FramedInsertion.Graph Y.toOpenManifold) : Bool :=
  decide (0 < g.timeWeight * g.depthWeight)

def leveled (g : FramedInsertion.Graph Y.toOpenManifold) : FramedInsertion.Graph Y.toOpenManifold :=
  { g with height := fun _ => midTime
           reg := fun _ => smoothAt_const _ }

lemma leveling (g : FramedInsertion.Graph Y.toOpenManifold) :
    ∃ G : ℝ → FramedInsertion.Graph Y.toOpenManifold, Graph.Smoothly R G ∧ G 0 = g ∧ G 1 =
      leveled g := by
  let h := fun z : ℝ × Y.X => lerpTime (transition z.1) (g.height z.2) midTime
  have s (z) : SmoothAt (R.prod Y.toOpenManifold) openUnitInterval h z :=
    (fuse_smooth (show _ ∈ univ from trivial)
      (((smoothAt_of_global (A := R) (B := R) transition_cd.contMDiff _).comp smoothAt_fst).smoothGermWithin)
      (transition_span _) (((g.reg _).comp smoothAt_snd).smoothGermWithin)
      (smoothAt_const _).smoothGermWithin).smoothAt univ_mem
  let G (p : ℝ) :=
    { g with height := fun x => h (p, x)
             reg := fun x => (s (p, x)).slice }
  exact ⟨G, ⟨s, fun _ => smoothAt_const _, fun _ => smoothAt_const _, fun _ => smoothAt_const _⟩,
    Graph.ext (funext fun x => by simp [G, h, transition_zero, fuse_zero]) rfl rfl rfl,
    Graph.ext (funext fun x => by simp [G,h,leveled,transition_one,fuse_one]) rfl rfl rfl⟩

lemma vacuumMovie_level [CompactSpace Y.X] (K : BallOperations)
    (g : FramedInsertion.Graph Y.toOpenManifold) :
    Isotopic (vacuumMovie K g) (vacuumMovie K (leveled g)) := by
  obtain ⟨_, s, l, r⟩ := leveling g
  have e := vacuumMovie_replays K s
  rwa [l, r] at e

open Skein.EnhancedSewing AnnularWords

def leveledFilm [CompactSpace Y.X] (g : FramedInsertion.Graph Y.toOpenManifold) :
    CompactMovie Y.cylinder .bare where
  frame := (leveled g).frame
  phase := 1
  regular := (leveled g).regularAt
  compatiblePhase := compatiblePhase_bare_iff.mpr rfl
  compactSupport :=
    ⟨_, (leveled g).compact.image continuous_fst, fun x h t =>
      ⟨by_contradiction fun m => h ⟨(x, t), m, rfl⟩, rfl⟩⟩
  emptyNearEnds :=
    ⟨⟨1/4, by norm_num⟩, fun x t h =>
      ⟨(leveled g).off (by
        rintro ⟨(e : t = midTime), _⟩
        subst t
        change (1/2 : ℝ) < 1/4 ∨ _ at h
        norm_num [midTime] at h), rfl⟩⟩

lemma leveledSingle (M : Models) [CompactSpace M.torus.X]
    (K : BallOperations) (g : FramedInsertion.Graph M.torus.toOpenManifold) :
    SingleSheet ((leveledFilm g).phasedFilm K) (faceSign g) := by
  refine ⟨rfl, g.depth, midTime, Set.ext ((leveled g).mem_supp),
    g.timeWeight, g.depthWeight, g.timeWeight_ne_zero, g.depthWeight_ne_zero, (decide_eq_true_iff ..).symm,
    fun z v => ?_⟩
  have e := (leveled g).eval ((leveled g).hit_point z) v
  rw [show (leveled g).slope _ = 0 from d_const _, zero_apply,
    sub_zero] at e
  exact ⟨congrArg (fun x => x 0) e, congrArg (fun x => x 1) e⟩

theorem vacuumMovie_evaluate [HasMovieOperations] {K : BallOperations} {C : PhasedCategories}
    (M : Models) [CompactSpace M.torus.X]
    {Q : FilmEvaluation K C} (P : GradedEvaluation Q)
    (g : FramedInsertion.Graph M.torus.toOpenManifold) :
    P.evaluate (vacuumMovie K g) = Q.eval (bareSheet M K (faceSign g)) := by
  rw [← (leveledSingle M K g).equal_value (singleSheet_bareSheet ..) Q,
    (P.respectsRelations _ _).motion (vacuumMovie_level K g)]
  exact P.via _ _ ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩

variable [CompactSpace Y.X] {K : BallOperations}
    {b : MarkedSurface Y} {g : FramedInsertion.Graph Y.toOpenManifold} {l r : OpenUnit}
    {M : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M}
    {v : MountedWindow s b.cylinderSite} {x y : s.label} {a : Movie K x y}
    (n : Unary s.site.boundary (emptyBoundary Y.cylinder))

lemma RealizesMovie.on_vacuumMovie (p : RealizesMovie g l r (fun _ => v) a)
    (panel : n.placements = v.op.placements) (z : s.label)
    (w : frame (applyUnary n z) = frame (applyUnary v.op z)) :
    CarriesOn (vacuumMovie K g) (fun _ => n) l r a :=
  thin_series K
    (fun t _ f => ∀ m : Unary s.site.boundary t, m.placements = v.op.placements →
      frame (applyUnary m z) = frame (applyUnary v.op z) →
      CarriesOn (f g) (fun _ => m) l r a)
    b
    (fun m e h => by
      rw [Insertion.insertionSample_ext e (fun _ => z) (frame_ext h)]
      exact p)
    n panel w

lemma RealizesMovie.mark [HasMovieOperations] {O : OrdinaryTheory}
    (B : WeightedTangle.MovieEvaluation K O)
    (p : RealizesMovie g l r (fun _ => v) a)
    (panel : n.placements = v.op.placements) (z : s.label)
    (w : frame (applyUnary n z) = frame (applyUnary v.op z))
    (big : NondegenerateInput M Y.cylinder) (h : RestrictedMovie g l r) :
    h.mark B =
      O.action.applyContext (weightZeroContext O.labels n big ⟨z⟩ ⟨WeightedTangle.emptyTangle _⟩)
        (B.evaluate a) := by
  have d := p.on_vacuumMovie n panel z w
  rw [← B.eval_unary]
  apply segmentValue_turn B d.start.symm d.finish.symm
  have e : (placeUnary n a).val = (h.submovie K).val :=
    (placeUnary_spec n a).placedAlong.unique (InsertionFamilyOn.const _) d.shows
  rw [e]
  exact Isotopic.refl _

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {M N : Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.OrientedManifold 2}
  {P : Topology.Prism} {k : ℕ} {A : OpenManifold k}

abbrev ConstantSitePath (P : Topology.Prism) (X : Labels) (g : Prop) (s : WeightedTangle.Site M)
    (i j : P) :=
  ClosedPath X g (fun _ => s) i j

/-- Actual prism ambient-space compact family. -/
abbrev FrameFamily (P : Topology.Prism) (M : Manifold.Collars.CollaredPiece 2) :=
  CompactFamily (vec P.E) (Inner M) P.s

lemma sheltered (e : Window N M)
    {K : Set M.inside.X} (c : IsCompact K) (k : K ⊆ range e.e.f) :
    IsCompact (e.e.f ⁻¹' K) :=
  e.e.embedding.isEmbedding.isCompact_iff.mpr
    ((image_preimage_eq_of_subset k).symm ▸ c)

lemma FrameFamily.back {w} (h : FrameFamily P M w)
    (e : Window N M) (inside : ∀ p : P, TangleCategory.support (w p.val) ⊆ range e.e.f) :
    FrameFamily P N (fun p => pullFrame (Inner N) e.e.f (w p)) := by
  constructor
  · intro z m
    have f : FiberwiseDiffeoAt (vec P.E) (Inner N) (Inner M)
        (fun x => e.e.f x.2) P.s z :=
      ⟨m, ((place_here e.e z.2).smoothAt.comp smoothAt_snd).smoothGermWithin,
        place_here e.e z.2⟩
    exact f.pull (h.1 _ m)
  · refine ⟨_, sheltered e ((FramedCurve.family_total h P.cell.compact).image continuous_snd)
        ?_, ?_⟩
    · rintro _ ⟨⟨p, z⟩, ⟨m, i⟩, rfl⟩
      exact inside ⟨p, m⟩ i
    intro p m x hx
    have i : e.e.f x ∈ TangleCategory.support (w p) :=
      fun n => hx (pullFrame_mono (b' := 0) n)
    exact ⟨(p, _), ⟨m, i⟩, rfl⟩

lemma FrameFamily.act {w} (h : FrameFamily P M w)
    {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) (hx : frame x = 0) :
    ∃ z : P → DecoratedTangle s, DecoratedTanglePlot z ∧ ∀ p, frame (z p) = w p.val := by
  obtain ⟨f, _, c, sub⟩ := h
  have y : AgreesAtInfinity P.s s w :=
    .mk x (by
      rw [hx]
      filter_upwards [c.compl_mem_cocompact] with a ha p m
      exact by_contradiction fun i => ha (sub p m i))
  obtain ⟨z, pp, k⟩ := y.dress (A := vec P.E) ⟨x⟩ (fun p m a => f (p, a) m)
  exact ⟨fun p => z p.val, pp.family.plot, fun p => k p.val p.prop⟩

lemma FrameFamily.exists_constantSitePath (X : Labels) {w} (h : FrameFamily P M w) (i j : P) :
    ∃ v : ConstantSitePath P X True (vac M) i j, ∀ p,
      ColoredLink (v.atP p) 1 (w p.val) := by
  obtain ⟨z, pp, k⟩ := h.act (WeightedTangle.emptyTangle M) rfl
  let v p := weightedTerm X 1 (z p)
  exact ⟨⟨v, weightedTerm_smoothFamily X 1 pp, (v i).disjointWeights, (v j).disjointWeights⟩,
    fun p => k p ▸ coloredLink_weightedTerm X 1 (z p)⟩

variable {X : Labels} {b : MarkedSurface Y} {g : Prop}

structure AuxiliaryFrame (b : MarkedSurface Y) (x : ClosedTerm X g b.cylinderSite)
    (w : FrameField Y.cylinder) :
    Prop where
  plain : x.marks = ∅
  weightedFrame : x.profile = b.stack w

lemma AuxiliaryFrame.eq {x y : ClosedTerm X g b.cylinderSite} {w} (h : AuxiliaryFrame b x w)
    (k : AuxiliaryFrame b y w) :
    x = y :=
  ClosedTerm.ext (h.weightedFrame.trans k.weightedFrame.symm) (h.plain.trans k.plain.symm)

lemma AuxiliaryFrame.lo {i j : P} {v : ConstantSitePath P X g b.cylinderSite i j} {w}
    (h : AuxiliaryFrame b (v.atP i) w) : AuxiliaryFrame b v.lo w :=
  ⟨h.plain, h.weightedFrame⟩

lemma AuxiliaryFrame.hi {i j : P} {v : ConstantSitePath P X g b.cylinderSite i j} {w}
    (h : AuxiliaryFrame b (v.atP j) w) : AuxiliaryFrame b v.hi w :=
  ⟨h.plain, h.weightedFrame⟩

lemma FrameFamily.auxiliaryFrame (b : MarkedSurface Y) (X : Labels) {w}
    (h : FrameFamily P Y.cylinder w) (G : Prop)
    (ok : G → ∀ p : P, DisjointWeights (b.stack (w p.val))) :
    ∃ v : P → ClosedTerm X G b.cylinderSite, TermPlot v ∧ ∀ p, AuxiliaryFrame b (v p) (w p.val) := by
  have a c : ∃ z : P → DecoratedTangle (b.cylinderSite.fiber c), DecoratedTanglePlot z ∧
      ∀ p, frame (z p) = b.stack (w p.val) c := by
    rcases eq_or_ne c 1 with rfl|n
    · simp only [b.stack_1]
      exact h.act _ b.vacancy_lays
    · exact ⟨_, .const (b.wire.fiber c), fun _ => (b.stack_far _ n).symm⟩
  choose z pp e using a
  have f := b.stack_few w P.s
  let u (p : P) : ColoredTangle b.cylinderSite :=
    ⟨fun c => z c p, f.subset (fun c n => ⟨_, p.prop, mt ((e c p).trans ·) n⟩)⟩
  have sky p : (u p).profile = b.stack (w p.val) := funext fun c => e c p
  have m p : G → DisjointWeights (u p).profile := by rw [sky]; exact fun g => ok g p
  have k : ColoredTanglePlot u := by
    refine ⟨pp, f.subset ?_⟩
    intro c n
    by_contra d
    exact n (funext fun p => (e c p).trans (by_contradiction fun nz => d ⟨_, p.prop, nz⟩))
  exact ⟨_, TermPlot.ofColoredTangle X (.const _) k m, fun p => ⟨rfl, sky p⟩⟩

section

variable [CompactSpace Y.X] {g : FramedInsertion.Graph Y.toOpenManifold} {l r : OpenUnit}

lemma auxiliaryFrame_sliceTerm (b : MarkedSurface Y) (X : Labels) (h : RegularTime g l) :
    AuxiliaryFrame b (sliceTerm X b g l) (g.slice l) :=
  ⟨rfl, (congrArg ColoredTangle.profile (sliceWire_sliceObject b h)).trans (h.sliceObject_w b)⟩

lemma auxiliaryFrame_slicePath (X : Labels) (f : RegularThroughout g l r) (i : RegularEnds b g l r)
    (p) :
    AuxiliaryFrame b ((f.slicePath X i).atP p) (g.slice (affineTime l r p)) :=
  auxiliaryFrame_sliceTerm b X (f _ (affineTime_mem i.le p))

end

lemma auxiliaryFrame_vacuumSite {x : ClosedTerm X True (vac Y.cylinder)} {w} :
    AuxiliaryFrame (vacuumSite Y) x w ↔ ColoredLink x 1 w := by
  constructor
  · intro h
    refine ⟨h.plain, ?_, ?_⟩
    · intro c n
      exact (congrFun h.weightedFrame c).trans (((vacuumSite Y).stack_far _ n).trans
        (congrFun (blank_w Y.cylinder) c))
    · exact (congrFun h.weightedFrame 1).trans ((vacuumSite Y).stack_1 _)
  · intro h
    refine ⟨h.plain, funext fun c => ?_⟩
    rcases eq_or_ne c 1 with rfl|n
    · exact h.wire.trans ((vacuumSite Y).stack_1 _).symm
    · exact (h.alone c n).trans (((vacuumSite Y).stack_far _ n).trans
        (congrFun (blank_w Y.cylinder) c)).symm

lemma stack_vacuumSite_disjointColors (Y : Manifold.Collars.OrientedManifold 2) (w) :
    DisjointWeights ((vacuumSite Y).stack w) :=
  (vacuumSite Y).stack_disjointColors (fun _ _ => id)

open Sweep (Window ColoredLink blackTerm)

abbrev SupportedIn (e : Window N M) (w : FrameField M) :=
  TangleCategory.support w ⊆ range e.e.f

lemma carry_on {e : Window N M} {w} (h : Graph.SupportedIn e w) :
    FramedCurve.pushFrame e.e (pullFrame (Inner N) e.e.f w) = w :=
  (FramedCurve.PushesFrame.eq ⟨rfl, fun _ n => by_contradiction fun z => n (h z)⟩).symm

abbrev Inset (e : Window N M) (x : ClosedTerm X True (vac N))
    (w : FrameField M) :=
  ColoredLink x 1 (pullFrame (Inner N) e.e.f w)

lemma inset_zero (e : Window N M) (X : Labels) :
    Inset e (empty X True N) 0 := by
  unfold Inset
  rw [pullFrame_zero]
  exact coloredLink_empty ..

lemma inset_carry (e : Window N M) {x : ClosedTerm X True (vac N)} {w z}
    (h : ColoredLink x 1 w) (u : FramedCurve.pushFrame e.e w = z) :
    Inset e x z := by
  unfold Inset
  rw [← u, (FramedCurve.PushesFrame.canonical _ w).back']
  exact h

lemma FrameFamily.inset (e : Window N M) (X : Labels) {w} (h : FrameFamily P M w)
    (shines : ∀ p : P, Graph.SupportedIn e (w p.val)) (i j : P) :
    ∃ v : ConstantSitePath P X True (vac N) i j, ∀ p,
      Inset e (v.atP p) (w p.val) :=
  (h.back e shines).exists_constantSitePath X i j

def AvoidsMarks (b : MarkedSurface Y) (e : Window N Y.cylinder) :=
  ∀ z, (e.e.f z).1 ∉ b.markedSites

lemma avoidsMarks_vacuumSite (e : Window N Y.cylinder) : AvoidsMarks (vacuumSite Y) e :=
  fun _ => id

namespace AvoidsMarks

variable {e : Window N Y.cylinder} (h : AvoidsMarks b e)

include h in
lemma sep (X : Labels) :
    Separated (fullSupport (blackTerm X b.act)) e.support := by
  rw [blackTerm_fullSupport]
  refine ⟨empty_disjoint _, by simp, disjoint_left.mpr ?_⟩
  rintro _ i ⟨z, rfl⟩
  exact h z ((b.footprints _).mp i)

abbrev vacuumInsertionContext (X : Labels) : Context X True (vac N) b.cylinderSite :=
  e.port ⟨e.wide_target, rfl⟩ (blackTerm X b.act) (h.sep X)

lemma plain (X : Labels) : (h.vacuumInsertionContext X).marks = ∅ :=
  marks_port ..

lemma weightedFrame (X : Labels) : (h.vacuumInsertionContext X).profile = b.wire.profile :=
  frame_port ..

lemma empty (X : Labels) :
    (h.vacuumInsertionContext X).fill (Sweep.empty X True N) = blackTerm X b.act :=
  e.load_empty ..

lemma enter {x : ClosedTerm X True (vac N)} {w}
    (k : ColoredLink x 1 w) :
    AuxiliaryFrame b ((h.vacuumInsertionContext X).fill x) (FramedCurve.pushFrame e.e w) := by
  rw [vacuumInsertionContext, e.load_adjoin]
  have f := k.up e
  refine ⟨?_, ?_⟩
  · change ∅ ∪ (e.up x).marks = ∅
    rw [f.plain, empty_union]
  · change b.wire.profile + (e.up x).profile = _
    funext c
    rw [Pi.add_apply]
    rcases eq_or_ne c 1 with rfl|n
    · rw [f.wire, b.stack_1, show b.wire.profile 1 = 0 from b.vacancy_lays, zero_add]
    · rw [b.stack_far _ n, f.alone c n, add_zero]

lemma inset {x : ClosedTerm X True (vac N)} {w}
    (i : Inset e x w) (k : Graph.SupportedIn e w) :
    AuxiliaryFrame b ((h.vacuumInsertionContext X).fill x) w := by
  exact carry_on k ▸ h.enter i

include h in
lemma disjointColors {w} (k : Graph.SupportedIn e w) :
    DisjointWeights (b.stack w) :=
  b.stack_disjointColors (by
    intro y i
    obtain ⟨z, rfl⟩ := k i
    exact h z)

end AvoidsMarks

lemma AvoidsMarks.regularSlice {e : Window N Y.cylinder} (h : AvoidsMarks b e)
    {g : FramedInsertion.Graph Y.toOpenManifold} {u} (c : RegularTime g u)
      (s : Graph.SupportedIn e (g.slice u)) :
    RegularSlice b g u := by
  refine ⟨c, fun y i k => ?_⟩
  have m : (y, g.depth) ∈ range e.e.f :=
    s ((g.slice_supp _ _).mpr ⟨k, rfl⟩)
  obtain ⟨z, n⟩ := m
  exact h z (n.symm ▸ i)

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
