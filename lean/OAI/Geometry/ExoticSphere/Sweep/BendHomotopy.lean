import OAI.Geometry.ExoticSphere.Sweep.BackgroundFrame

/-!
Compare the entry and exit bends of a graph interval as the aperture and the intervening family of
frames vary.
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

variable {N : Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.OrientedManifold 2}
    {b : MarkedSurface Y} {g : FramedInsertion.Graph Y.toOpenManifold} {l r : OpenUnit}

open Sweep (Window ColoredLink)

variable {e : Window N Y.cylinder}

local notation "IU" => Topology.Prism.interval

def ContainsSlices (e : Window N Y.cylinder) (g : FramedInsertion.Graph Y.toOpenManifold)
    (l r : OpenUnit) :=
  ∀ t ∈ Icc l r, Graph.SupportedIn e (g.slice t)

abbrev pullFrame (e : Window N Y.cylinder) (w : FrameField Y.cylinder) :=
  TangleCategory.pullFrame (Inner N) e.e.f w

lemma AvoidsMarks.inactive (h : AvoidsMarks b e) {c} (n : c ≠ 1) (w) :
    Graph.pullFrame e (b.stack w c) = 0 :=
  funext fun z => pullFrame_mono (b' := 0) (b.stack_sleep w n (h z))

variable [CompactSpace Y.X]

lemma ContainsSlices.tight (h : ContainsSlices e g l r) :
    ∀ᶠ z in cocompact N.inside.X, ∀ t ∈ Icc l r,
      Graph.pullFrame e (g.slice t) z = 0 := by
  have c := ((g.compact.inter_right
    (isClosed_Icc (a := l) (b := r) |>.preimage continuous_snd)).image continuous_fst)
  filter_upwards [(sheltered e c (by
    rintro _ ⟨⟨x, t⟩, ⟨m, mt⟩, rfl⟩
    exact h t mt ((g.slice_supp x t).mpr ((g.mem_supp _).mp m))
    )).compl_mem_cocompact] with z hz t mt
  exact pullFrame_mono (b':=0) <| by_contradiction fun i =>
    hz ⟨(_, t), ⟨(g.mem_supp _).mpr ((g.slice_supp _ _).mp i), mt⟩, rfl⟩

local notation "av" => UnitWeightSite.empty N

lemma ContainsSlices.graphSlab (h : ContainsSlices e g l r) (s : AvoidsMarks b e)
    (f : UnaryFan (UnitWeightSite.empty N).site b.cylinderSite)
    (panel : f.placements = sole e.e) (w : f.profile = b.wire.profile) :
    GraphSlab g l r (t := av) (fun _ => ⟨e.e, f⟩) where
  interior_nonempty := e.wide
  unitWeight _ _ _ n := s.inactive n _
  wide c := .const (f.fiber c)
  plot _ := .const f
  nest c := by
    apply AgreesAtInfinity.mk (WeightedTangle.emptyTangle N)
    rcases eq_or_ne c 1 with rfl|n
    · filter_upwards [h.tight] with z hz t m
      change Graph.pullFrame e (b.stack (g.slice t) 1) z = _
      rw [b.stack_1]
      exact hz t m
    · exact .of_forall fun z t _ =>
        congrFun (s.inactive n (g.slice t)) z
  stationary t m := by
    refine ⟨panel, ?_⟩
    intro c z hz
    change f.profile c z = b.stack (g.slice t) c z
    rw [w]
    rcases eq_or_ne c 1 with rfl|n
    · rw [b.stack_1, show b.wire.profile 1 = 0 from b.vacancy_lays]
      exact (by_contradiction fun i => hz (mem_iUnion.mpr ⟨(), h t m i⟩)).symm
    · rw [b.stack_far _ n]

section

variable {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : UnitWeightSite N}
    (f : MonochromeFan t.site s)

lemma output_blank {x : t.label} (v : frame x = 0) {c} (w : f.profile c = 0) :
    (f.filled (fun _ => t.withWeightOne x)).profile c = 0 :=
  f.gone (fun _ => (t.withWeightOne x).toColoredTangle) w <| fun _ => by
    rcases eq_or_ne c 1 with rfl|n
    · exact (RegularTangle.withWeight_w _ x).trans v
    · exact RegularTangle.withWeight_supportedAt _ x _ n

lemma primary_blank {x : t.label} (v : frame x = 0) (w : f.profile 1 = 0) :
    frame (applyUnary (f.fiber 1) x) = 0 := by
  have h := output_blank f v w
  change frame (applyUnary (f.fiber 1) ((t.withWeightOne x).fiber 1)) = 0 at h
  rwa [t.dip_focused] at h

lemma pack_blank {x : t.label} (v : frame x = 0) (w : f.profile = 0) :
    frame (applyUnary f.pack x) = 0 := by
  have h := f.pack_act (fun _ => t.withWeightOne x)
  simp only [UnitWeightSite.withWeightOne, RegularTangle.all_withWeight] at h
  exact (congrArg frame h).trans <| funext fun z =>
    (f.filled (fun _ => t.withWeightOne x)).mergesWeights.none z <|
      fun c => congrFun (output_blank f v (congrFun w c)) z

end

variable {O : OrdinaryTheory} [HasMovieOperations] {K : BallOperations}
    (B : Graph.MovieEvaluation K O) {T : TwistedTheory O} (W : CollisionTransport T)
    (sg : AdmissibleGraph b g) (i : RegularEnds b g l r)

abbrev VacuumSite (Y : Manifold.Collars.OrientedManifold 2) := vac Y.cylinder

structure ApertureValue (e : Window N Y.cylinder) {s : WeightedTangle.Site N}
    (F : Context T.labels True s b.cylinderSite)
    (G : Context T.labels True s (VacuumSite Y))
    (u : Arrow T.integral s) : Prop where
  left : ColoredLink u.src 1 (Graph.pullFrame e (g.slice l))
  right : ColoredLink u.tgt 1 (Graph.pullFrame e (g.slice r))
  homDegreeZero : u.HorizontalDegreeZero
  evaluate : (T.action true).applyContext F (T.localizedArrow u) = sg.evaluate B W i
  reduce : T.reducedArrow ((T.action false).applyContext G u) = i.reduce.mark B.toMovieEvaluation

lemma reduce_slot {t : UnitWeightSite N} {x y : t.label} {a : Movie K x y}
    (f : MonochromeFan t.site b.cylinderSite) (k : MonochromeFan t.site (VacuumSite Y))
    (agree : k.placements = f.placements) (wf : f.profile 1 = 0) (wk : k.profile = 0)
    (d : Embedding N Y.cylinder)
    (p : RealizesMovie g l r (fun _ => ⟨d, f.toAdmissibleOp⟩) a)
    (z : t.label) (blank : frame z = 0)
    {u} (v : IntegralLift B T a u) :
    T.reducedArrow ((T.action false).applyContext (Term.pure T.labels k) u) =
      i.reduce.mark B.toMovieEvaluation := by
  refine (T.reductionMap.action (Term.pure T.labels k) u).trans ?_
  change O.action.applyContext (T.forgetfulLabels.term (Term.pure T.labels k)) (T.reducedArrow u) =
    _
  rw [ForgetfulLabels.pure, v.reduce_eq]
  exact (p.mark k.pack B.toMovieEvaluation
    ((k.pack_e.trans agree).trans (f.placements_eq 1).symm) z
    ((pack_blank k blank wk).trans (primary_blank f blank wf).symm)
    k.nondegenerateInputs i.reduce).symm

omit [CompactSpace Y.X] [HasMovieOperations] in
lemma slab_coloredLink {t : UnitWeightSite N} {v : MountedWindow t b.cylinderSite}
    (c : GraphSlab g l r (fun _ => v))
    {m} (hm : m ∈ Icc l r) {x} (p : RealizesSlice g m v x)
    (X : Labels) :
    ColoredLink (t.ofWire X x) 1
      (TangleCategory.pullFrame (Inner N) v.d.f (g.slice m)) :=
  ⟨rfl, RegularTangle.withWeight_supportedAt _ x,
    (RegularTangle.withWeight_w _ x).trans <|
      (c.scan hm p).trans <|
        congrArg (TangleCategory.pullFrame _ v.d.f) (b.stack_1 _)⟩

lemma ContainsSlices.apertureValue_vacuumValue (h : ContainsSlices e g l r) (s : AvoidsMarks b e)
    (f : MonochromeFan (av).site b.cylinderSite) (k : MonochromeFan (av).site (VacuumSite Y))
    (panel : f.placements = sole e.e) (agree : k.placements = f.placements)
    (wf : f.profile = b.wire.profile) (wk : k.profile = 0) :
    ∃ u, ApertureValue B W sg i e (Term.pure T.labels f) (Term.pure T.labels k) u := by
  have c := h.graphSlab s f.toAdmissibleOp panel wf
  obtain ⟨u, ⟨x, y, a, p, v⟩, cost⟩ := sg.representsSegment B W i c
  refine ⟨u, ?_, ?_, v.homDegreeZero, ?_, reduce_slot B i f k agree
    ((congrFun wf 1).trans b.vacancy_lays) wk e.e p (WeightedTangle.emptyTangle _) rfl v⟩
  · rw [v.route.1]
    exact slab_coloredLink c ⟨le_rfl, i.le⟩ p.left T.labels
  · rw [v.route.2]
    exact slab_coloredLink c ⟨i.le, le_rfl⟩ p.right T.labels
  · exact (W.carry_const _ (0 : IU) 1 (Term.pure T.labels f)).symm.trans cost

lemma ContainsSlices.apertureValue_localDiagram (h : ContainsSlices e g l r) (s : AvoidsMarks b e)
    (F : Context T.labels True (vac N) b.cylinderSite)
    (G : Context T.labels True (vac N) (VacuumSite Y))
    (panel : F.placements = sole e.e) (agree : G.placements = F.placements)
    (wf : F.profile = b.wire.profile) (wk : G.profile = 0)
    (sf : F.marks = ∅) (sk : G.marks = ∅) :
    ∃ u, ApertureValue B W sg i e F G u := by
  revert F G
  rw [← UnitWeightSite.empty_site]
  intro F G panel agree wf wk sf sk
  have a : Term.pure T.labels (g := True) (F.asRegularOp sf) = F := F.of_asAdmissibleOp sf
  have d : Term.pure T.labels (g := True) (G.asRegularOp sk) = G := G.of_asAdmissibleOp sk
  rw [← a, ← d]
  exact h.apertureValue_vacuumValue B W sg i s _ _
    ((F.asAdmissibleOp_placements sf).trans panel)
    ((G.asAdmissibleOp_placements sk).trans <| agree.trans (F.asAdmissibleOp_placements sf).symm)
    ((F.asAdmissibleOp_profile sf).trans wf)
    ((G.asAdmissibleOp_profile sk).trans wk)

theorem ContainsSlices.exists_apertureValue (h : ContainsSlices e g l r) (s : AvoidsMarks b e) :
    ∃ u, ApertureValue B W sg i e (s.vacuumInsertionContext T.labels) ((avoidsMarks_vacuumSite e).vacuumInsertionContext T.labels) u :=
  h.apertureValue_localDiagram B W sg i s _ _ (funext fun _ => rfl) (funext fun _ => rfl)
    (s.weightedFrame T.labels) (((avoidsMarks_vacuumSite e).weightedFrame T.labels).trans
        (blank_w Y.cylinder))
    (s.plain T.labels) ((avoidsMarks_vacuumSite e).plain T.labels)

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

variable {N : Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.OrientedManifold 2}
variable {X : Labels} {G : Prop}
variable {b : MarkedSurface Y} {g : FramedInsertion.Graph Y.toOpenManifold}
    {l r : OpenUnit} {O : OrdinaryTheory} {T : TwistedTheory O}

open Sweep (Window ColoredLink)
variable {e f : Window N Y.cylinder}

local notation "Iₕ" => Topology.Prism.interval

abbrev BackgroundPath (X : Labels) (G : Prop) (b : MarkedSurface Y) :=
  ConstantSitePath Iₕ X G b.cylinderSite 0 1

abbrev CarriesFrame (b : MarkedSurface Y) (x : BackgroundPath X G b)
    (w : Iₕ → FrameField Y.cylinder) :=
  ∀ p, AuxiliaryFrame b (x.atP p) (w p)

lemma CarriesFrame.eq {x y : BackgroundPath X G b} {w}
    (h : CarriesFrame b x w) (k : CarriesFrame b y w) : x = y :=
  TermPath.ext (funext fun p => (h p).eq (k p))

abbrev framePath (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit) :=
  fun p => g.slice (affineTime l r p)

lemma forgetWeights_flier {Y₀ : Labels} (k : ForgetfulLabels X Y₀)
    (z : DecoratedTangle (emptyBoundary N)) :
    k.closedTerm (weightedTerm X 1 z) = blackTerm Y₀ z := by
  refine (ForgetfulLabels.of k _).trans ?_
  change blackTerm Y₀ (RegularTangle.withWeight (vac_hue N 1) z).all = _
  rw [RegularTangle.all_withWeight]

lemma RestrictedMovie.exists_backgroundPath [CompactSpace Y.X] [HasMovieOperations] {K : BallOperations}
    (B : WeightedTangle.MovieEvaluation K O) (T : TwistedTheory O)
    (h : RestrictedMovie g l r) (k : RegularThroughout g l r) :
    ∃ v : BackgroundPath T.labels True (vacuumSite Y),
      CarriesFrame (vacuumSite Y) v (framePath g l r) ∧
      T.reducedArrow ((T.transport false).transportId v) = h.mark B := by
  obtain ⟨j, q, price⟩ := h.regularThroughout B k
  let v : BackgroundPath T.labels True (vacuumSite Y) :=
    TermPath.reg 0 1 (weightedTerm_smoothFamily T.labels 1 (objectPath_plot j))
  have eq : T.forgetfulLabels.termMap.closedPath v = ClosedPath.ofIsotopy O.labels j :=
    TermPath.ext (funext fun p => forgetWeights_flier T.forgetfulLabels (j.curve p.val))
  refine ⟨v, fun p => ?_, ?_⟩
  · change AuxiliaryFrame _ _ (g.slice (clipTime l r p.val))
    rw [← q]
    exact auxiliaryFrame_vacuumSite.mpr (coloredLink_weightedTerm ..)
  · rw [T.reducedArrow_run, eq, price]

abbrev entry {C : Interpretation X} (W : FunctorialAction C)
    (s : AvoidsMarks b e) (u : Arrow C (vac N)) :=
  W.applyContext (s.vacuumInsertionContext X) u

abbrev crossing {C : Interpretation X} {W : FunctorialAction C} (D : Transport W G)
    (s : AvoidsMarks b e) (t : AvoidsMarks b f) (x : BackgroundPath X G b)
    (u v : Arrow C (vac N)) :=
  entry W t v * D.transportId x * entry W s u

section caps

variable {w : Iₕ → FrameField Y.cylinder}

/-- Locations and orientations of the caps of a crossing. -/
structure BendEndpoints (e f : Window N Y.cylinder)
    (w : Iₕ → FrameField Y.cylinder)
    {C : Interpretation X} (u v : Arrow C (vac N)) : Prop where
  low : Graph.SupportedIn e (w 0)
  high : Graph.SupportedIn f (w 1)
  start : u.src = empty X True N
  finish : v.tgt = empty X True N
  birth : Inset e u.tgt (w 0)
  death : Inset f v.src (w 1)

lemma BendEndpoints.localize {u v : Arrow T.integral (vac N)}
    (c : BendEndpoints e f w u v) :
    BendEndpoints e f w (T.localizedArrow u) (T.localizedArrow v) :=
  ⟨c.low, c.high, c.start, c.finish, c.birth, c.death⟩

namespace BendEndpoints
variable {C : Interpretation X} {W : FunctorialAction C} {u v : Arrow C (vac N)}
    (c : BendEndpoints e f w u v)
    {x : BackgroundPath X G b} (h : CarriesFrame b x w)
include c h

lemma enters (s : AvoidsMarks b e) :
    (s.vacuumInsertionContext X).fill u.tgt = x.lo :=
  (s.inset c.birth c.low).eq (h 0).lo

lemma exits (t : AvoidsMarks b f) :
    (t.vacuumInsertionContext X).fill v.src = x.hi :=
  (t.inset c.death c.high).eq (h 1).hi

lemma enter (s : AvoidsMarks b e) :
    (entry W s u).Route (b.dot X) x.lo :=
  ⟨(congrArg (s.vacuumInsertionContext X).fill c.start).trans (s.empty X), c.enters h s⟩

lemma exit (t : AvoidsMarks b f) :
    (entry W t v).Route x.hi (b.dot X) :=
  ⟨c.exits h t, (congrArg (t.vacuumInsertionContext X).fill c.finish).trans (t.empty X)⟩

end BendEndpoints

abbrev weightedComposite (W : CollisionTransport T)
    (s : AvoidsMarks b e) (t : AvoidsMarks b f) (x : BackgroundPath T.labels False b)
    (u v : Arrow T.integral (vac N)) :=
  crossing W.toTransport s t x (T.localizedArrow u) (T.localizedArrow v)

abbrev reducedComposite (T : TwistedTheory O)
    (e f : Window N Y.cylinder) (y : BackgroundPath T.labels True (vacuumSite Y))
    (u v : Arrow T.integral (vac N)) :=
  crossing (T.transport false) (avoidsMarks_vacuumSite e) (avoidsMarks_vacuumSite f) y u v

lemma BendEndpoints.reduce_cross {u v : Arrow T.integral (vac N)}
    (c : BendEndpoints e f w u v)
    {y : BackgroundPath T.labels True (vacuumSite Y)} (h : CarriesFrame (vacuumSite Y) y w) :
    T.reducedArrow (reducedComposite T e f y u v) =
      T.reducedArrow (entry (T.action false) (avoidsMarks_vacuumSite f) v) *
      T.reducedArrow ((T.transport false).transportId y) *
      T.reducedArrow (entry (T.action false) (avoidsMarks_vacuumSite e) u) := by
  have well := (c.exit (W := T.action false) h (avoidsMarks_vacuumSite f))
  have run := (T.transport false).route_transportId y
  rw [reducedComposite, crossing,
    T.reducedArrow_mul ((well.mul run).join (c.enter h (avoidsMarks_vacuumSite e))),
    T.reducedArrow_mul (well.join run)]

end caps

structure TwoApertures (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (e f : Window N Y.cylinder) :
    Prop where
  lt : l < r
  regularThroughout : RegularThroughout g l r
  early t : t ≤ l → Graph.SupportedIn e (g.slice t)
  late t : r ≤ t → Graph.SupportedIn f (g.slice t)

variable [CompactSpace Y.X] [HasMovieOperations] {K : BallOperations}
    (B : Graph.MovieEvaluation K O) (W : CollisionTransport T) (sg : AdmissibleGraph b g)
    (s : AvoidsMarks b e) (t : AvoidsMarks b f)

structure ComputesTrace (w : Iₕ → FrameField Y.cylinder)
    (u v : Arrow T.integral (vac N)) : Prop where
  bendEndpoints : BendEndpoints e f w u v
  homDegreeZero : u.HorizontalDegreeZero
  exitDegreeZero : v.HorizontalDegreeZero
  evaluate : ∃ x : BackgroundPath T.labels False b, CarriesFrame b x w ∧
    weightedComposite W s t x u v = sg.total B W
  evaluate_clean : ∃ y : BackgroundPath T.labels True (vacuumSite Y), CarriesFrame (vacuumSite Y) y w ∧
    T.reducedArrow (reducedComposite T e f y u v) = B.evaluate (vacuumMovie K g)

def AdmitsTrace (w : Iₕ → FrameField Y.cylinder) :=
  ∃ u v, ComputesTrace B W sg s t w u v

theorem TwoApertures.weigh (h : TwoApertures g l r e f) :
    AdmitsTrace B W sg s t (framePath g l r) := by
  obtain ⟨p, q, x, y, pq, bef, aft⟩ := time_bracket g l r
  have bracket : MovieInterval g p q := ⟨pq, bef, aft⟩
  have m : RegularEnds b g l r :=
    ⟨h.lt, s.regularSlice (h.regularThroughout l ⟨le_rfl, h.lt.le⟩) (h.early _ le_rfl),
      t.regularSlice (h.regularThroughout r ⟨h.lt.le, le_rfl⟩) (h.late _ le_rfl)⟩
  have i : RegularEnds b g p l := ⟨x, bef.blank.regularSlice b, m.low⟩
  have j : RegularEnds b g r q := ⟨y, m.high, aft.blank.regularSlice b⟩
  obtain ⟨u, a⟩ := (show ContainsSlices e g p l from
    fun _ k => h.early _ k.2).exists_apertureValue B W sg i s
  obtain ⟨v, d⟩ := (show ContainsSlices f g r q from
    fun _ k => h.late _ k.1).exists_apertureValue B W sg j t
  have c : BendEndpoints e f (framePath g l r) u v := by
    constructor
    · rw [framePath, affineTime_zero]
      exact h.early l le_rfl
    · rw [framePath, affineTime_one]
      exact h.late r le_rfl
    · have z := a.left
      rw [bef.blank.slice] at z
      exact z.eq (inset_zero e T.labels)
    · have z := d.right
      rw [aft.blank.slice] at z
      exact z.eq (inset_zero f T.labels)
    · rw [framePath, affineTime_zero]
      exact a.right
    · rw [framePath, affineTime_one]
      exact d.left
  refine ⟨u, v, c, a.homDegreeZero, d.homDegreeZero,
    ⟨h.regularThroughout.slicePath T.labels m, auxiliaryFrame_slicePath T.labels h.regularThroughout m, ?_⟩,
    ?_⟩
  · rw [sg.total_eq B W bracket, sg.mul B W i (m.merge j), sg.mul B W m j,
      sg.regularThroughout B W m h.regularThroughout, ← a.evaluate, ← d.evaluate]
  · obtain ⟨y, n, z⟩ := m.reduce.exists_backgroundPath B.toMovieEvaluation T h.regularThroughout
    refine ⟨y, n, ?_⟩
    rw [c.reduce_cross n, z, ← bracket.mark B.toMovieEvaluation,
      RestrictedMovie.mul B.toMovieEvaluation i.reduce (m.merge j).reduce,
      RestrictedMovie.mul B.toMovieEvaluation m.reduce j.reduce, ← a.reduce, ← d.reduce]

namespace ComputesTrace

variable {B W sg s t}
    {w : Iₕ → FrameField Y.cylinder}
    {u v : Arrow T.integral (vac N)}

lemma total (h : ComputesTrace B W sg s t w u v)
    {x : BackgroundPath T.labels False b} (focus : CarriesFrame b x w) :
    weightedComposite W s t x u v = sg.total B W := by
  obtain ⟨_, k, r⟩ := h.evaluate
  exact k.eq focus ▸ r

lemma clean (h : ComputesTrace B W sg s t w u v)
    {y : BackgroundPath T.labels True (vacuumSite Y)} (focus : CarriesFrame (vacuumSite Y) y w) :
    T.reducedArrow (reducedComposite T e f y u v) = B.evaluate (vacuumMovie K g) := by
  obtain ⟨_, k, r⟩ := h.evaluate_clean
  exact k.eq focus ▸ r

end ComputesTrace

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

/-! Adjustment of a measure. -/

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

local notation "Iₕ" => Topology.Prism.interval
local notation "I□" => Topology.Prism.prod Iₕ Iₕ

variable {N : Manifold.Collars.CollaredPiece 2} {Y : Manifold.Collars.OrientedManifold 2}
  {X : Labels} {G : Prop}
open Sweep (Window ColoredLink)
variable {e f : Window N Y.cylinder}

structure BendHomotopy (e f : Window N Y.cylinder) where
  w : ℝ × ℝ → FrameField Y.cylinder
  family : FrameFamily I□ Y.cylinder w
  left : ∀ p : Iₕ, Graph.SupportedIn e (w (0, p.val))
  right : ∀ p : Iₕ, Graph.SupportedIn f (w (1, p.val))

abbrev VacuumPath (X : Labels) (N : Manifold.Collars.CollaredPiece 2) :=
  ConstantSitePath Iₕ X True (vac N) 0 1

abbrev matchesFrame (e : Window N Y.cylinder) (x : VacuumPath X N)
    (w : Iₕ → FrameField Y.cylinder) :=
  ∀ p, Inset e (x.atP p) (w p)

variable {b : MarkedSurface Y}

abbrev upper (G : Prop) (s : AvoidsMarks b e)
    {p q : Iₕ} (x : ConstantSitePath Iₕ X True (vac N) p q) :=
  MovingContext.fill (TermPath.const (g := G) p q (s.vacuumInsertionContext X)) x.loosen

lemma matchesFrame.upper {x : VacuumPath X N} {w} (h : matchesFrame e x w)
    (j : ∀ p, Graph.SupportedIn e (w p)) (s : AvoidsMarks b e) :
    CarriesFrame b (Graph.upper G s x) w :=
  fun p =>
    ⟨(s.inset (h p) (j p)).plain, (s.inset (h p) (j p)).weightedFrame⟩

namespace BendHomotopy

variable (m : BendHomotopy e f)

abbrev bottom := fun p : Iₕ => m.w (p.val, 0)

abbrev top := fun p : Iₕ => m.w (p.val, 1)

abbrev west := fun p : Iₕ => m.w (0, p.val)

abbrev east := fun p : Iₕ => m.w (1, p.val)

lemma column (q : Iₕ) :
    FrameFamily Iₕ Y.cylinder (fun a => m.w (q.val, a)) :=
  CompactFamily.reparam m.family
    (P := vec (ℝ × ℝ)) (B := vec ℝ) (t := unitIntervalSet) (i := fun a => (q.val, a))
    (fun _ _ => (smoothAt_of_global
      (contDiff_const.prodMk contDiff_id).contMDiff _).smoothGermWithin)
    (fun _ h => ⟨q.prop, h⟩)

lemma accents (X : Labels) :
    (∃ x : VacuumPath X N, matchesFrame e x m.west) ∧
    (∃ y : VacuumPath X N, matchesFrame f y m.east) :=
  ⟨(m.column 0).inset e X m.left 0 1,
   (m.column 1).inset f X m.right 0 1⟩

end BendHomotopy

section

variable {C : Interpretation X} {W : FunctorialAction C} {m : BendHomotopy e f}
    {x y : VacuumPath X N} {u v : Arrow C (vac N)}

lemma BendEndpoints.shift_low (c : BendEndpoints e f m.bottom u v) (h : matchesFrame e x m.west) :
    x.lo = u.tgt :=
  (h 0).eq c.birth

lemma BendEndpoints.shift_high (c : BendEndpoints e f m.bottom u v) (k : matchesFrame f y m.east) :
    v.src = y.lo :=
  ((k 0).eq c.death).symm

abbrev enterBy (D : Transport W G) (x : VacuumPath X N) (u : Arrow C (vac N)) :=
  D.transportId x.loosen * u

abbrev exitBy (D : Transport W G) (y : VacuumPath X N) (v : Arrow C (vac N)) :=
  v * D.transportId y.loosen.symm

lemma BendEndpoints.shift (c : BendEndpoints e f m.bottom u v) (D : Transport W G)
    (h : matchesFrame e x m.west) (k : matchesFrame f y m.east) :
    BendEndpoints e f m.top (enterBy D x u) (exitBy D y v) :=
  ⟨m.left 1, m.right 1, c.start, c.finish, h 1, k 1⟩

variable (D : Transport W G) (s : AvoidsMarks b e) (t : AvoidsMarks b f)
    (h : matchesFrame e x m.west) (k : matchesFrame f y m.east)

include h k in
lemma BendHomotopy.rise
    (ok : G → ∀ z : I□, DisjointWeights (b.stack (m.w z.val)))
    {a : BackgroundPath X G b} (ha : CarriesFrame b a m.bottom) :
    ∃ a' : BackgroundPath X G b, CarriesFrame b a' m.top ∧
      D.transportId a' * D.transportId (Graph.upper G s x) =
        D.transportId (Graph.upper G t y) * D.transportId a := by
  obtain ⟨z, j, n⟩ := m.family.auxiliaryFrame b X G ok
  let a' : BackgroundPath X G b :=
    ⟨fun p => z (Topology.Prism.pair p 1), j.reindex (Topology.Prism.onLeft Iₕ (1 : Iₕ)),
      ((n _).weightedFrame.symm ▸ s.disjointColors (m.left 1)),
      ((n _).weightedFrame.symm ▸ t.disjointColors (m.right 1))⟩
  exact ⟨a', fun _ => n _, (D.parallel_square a a' (Graph.upper G s x) (Graph.upper G t y) j
    (fun p => (n _).eq (ha p)) (fun _ => rfl)
    (fun p => (n _).eq (h.upper m.left s p))
    (fun p => (n _).eq (k.upper m.right t p))).balance⟩

include h k in
lemma BendHomotopy.shift
    (ok : G → ∀ z : I□, DisjointWeights (b.stack (m.w z.val)))
    (c : BendEndpoints e f m.bottom u v)
    {a : BackgroundPath X G b} (ha : CarriesFrame b a m.bottom) :
    ∃ a' : BackgroundPath X G b, CarriesFrame b a' m.top ∧
      crossing D s t a' (enterBy D x u) (exitBy D y v) =
        crossing D s t a u v := by
  obtain ⟨a', ta, balance⟩ := BendHomotopy.rise D s t h k ok ha
  have route : (entry W t v).src = (Graph.upper G t y).lo :=
    congrArg (t.vacuumInsertionContext X).fill (c.shift_high k)
  have cancel :
      D.transportId (Graph.upper G t y).symm * D.transportId (Graph.upper G t y) =
        C.idArrow (entry W t v).src :=
    route.symm ▸ D.transportId_cancel (Graph.upper G t y)
  have first :
      entry W s (enterBy D x u) =
        D.transportId (Graph.upper G s x) * entry W s u := by
    rw [entry, enterBy, W.applyContext_mul _ _ _ (c.shift_low h),
      ← D.transportId_fill]
  have last :
      entry W t (exitBy D y v) =
        entry W t v * D.transportId (Graph.upper G t y).symm := by
    rw [entry, exitBy, W.applyContext_mul _ _ _ (c.shift_high k),
      ← D.transportId_fill]
    rfl
  refine ⟨a', ta, ?_⟩
  rw [crossing,first,last,← mul_assoc,
    mul_assoc _ (D.transportId a'), balance, ← mul_assoc _ (D.transportId (Graph.upper G t y)),
    mul_assoc _ (D.transportId (Graph.upper G t y).symm), cancel, Interpretation.mul_idArrow]

end

variable {O : OrdinaryTheory} {T : TwistedTheory O} {W : CollisionTransport T}

lemma localize_enter (W : CollisionTransport T) (x : VacuumPath T.labels N)
    (u : Arrow T.integral (vac N)) (eq : x.lo = u.tgt) :
    T.localizedArrow (enterBy (T.transport false) x u) =
      enterBy W.toTransport x (T.localizedArrow u) := by
  rw [enterBy, T.localizedArrow_mul eq, enterBy, W.transportId_localizedArrow]
  rfl

lemma localize_exit (W : CollisionTransport T) (y : VacuumPath T.labels N)
    (v : Arrow T.integral (vac N)) (eq : v.src = y.lo) :
    T.localizedArrow (exitBy (T.transport false) y v) =
      exitBy W.toTransport y (T.localizedArrow v) := by
  rw [exitBy, T.localizedArrow_mul eq, exitBy]
  exact congrArg ((T.localizedArrow v) * ·) (W.transportId_localizedArrow y.symm).symm

variable [CompactSpace Y.X] [HasMovieOperations] {K : BallOperations}
    {B : Graph.MovieEvaluation K O} {g : FramedInsertion.Graph Y.toOpenManifold}
      {sg : AdmissibleGraph b g}
    {s : AvoidsMarks b e} {t : AvoidsMarks b f}

theorem BendHomotopy.adjust (m : BendHomotopy e f)
    (n : AdmitsTrace B W sg s t m.bottom) :
    AdmitsTrace B W sg s t m.top := by
  obtain ⟨u, v, k⟩ := n
  obtain ⟨⟨x, h⟩, ⟨y, j⟩⟩ := m.accents T.labels
  obtain ⟨a, ha, p⟩ := k.evaluate
  obtain ⟨a', ha', p'⟩ := k.evaluate_clean
  obtain ⟨z, l, r⟩ :=
    BendHomotopy.shift W.toTransport s t h j False.elim k.bendEndpoints.localize ha
  obtain ⟨z', l', r'⟩ :=
    BendHomotopy.shift (T.transport false) (avoidsMarks_vacuumSite e) (avoidsMarks_vacuumSite f)
    h j (fun _ _ => stack_vacuumSite_disjointColors Y _) k.bendEndpoints ha'
  refine ⟨_, _, k.bendEndpoints.shift (T.transport false) h j,
    (Arrow.horizontalDegreeZero_run ..).mul k.homDegreeZero,
    k.exitDegreeZero.mul (Arrow.horizontalDegreeZero_run ..),
    ⟨z, l, ?_⟩,
    ⟨z', l', (congrArg T.reducedArrow r').trans p'⟩⟩
  rw [weightedComposite, localize_enter W x u (k.bendEndpoints.shift_low h),
    localize_exit W y v (k.bendEndpoints.shift_high j), r]
  exact p

theorem TwoApertures.adjust {l r : OpenUnit} (h : TwoApertures g l r e f)
    (m : BendHomotopy e f) (lo : m.bottom = framePath g l r) :
    AdmitsTrace B W sg s t m.top :=
  m.adjust (lo.symm ▸ h.weigh B W sg s t)

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
