import OAI.Geometry.ExoticSphere.Sweep.BraidPictures
import OAI.Geometry.ExoticSphere.Sweep.NestedDuals
import OAI.Geometry.ExoticSphere.Sweep.ShiftedCopies

/-!
Derive the alternating identity for three crossing resolutions and the product rules for loop
traces.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.WeightedTangle.Crossing BraidBox
open FramedLink
open Skein.FramedCurve

variable {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S}
  {D : CollisionRetraction W V}
  {s : Skein.WeightedTangle.Boundary M} {a : DecoratedTangle s} {c : AnnularChart U M}

structure LocalIdentities (D : CollisionRetraction W V) : Prop where
  integralDuals : IntegralDuals T
  liftedDuals : IntegralDuals S
  liftsResolutions : SplitsCrossings D
  crossingRule : A.CrossingTriangles
  framingShift : A.TwistRelation
  tripleResolution : A.CrossingRelations

def occupiedRegion (c : AnnularChart U M) (a : DecoratedTangle s) : Set U.cylinder.inside.X :=
  Prod.fst ⁻¹' c.uncovered (frame a)

omit [Nonempty U.X] in
lemma occupiedRegion_eq (wk : GapExistence) (c : AnnularChart U M) (a : DecoratedTangle s) :
    IsOpen (occupiedRegion c a) ∧ Dense (occupiedRegion c a) := by
  have p := wk.dense c (regularFrameAt_tangle a.tangle)
  exact ⟨p.1.preimage continuous_fst, p.2.preimage isOpenMap_fst⟩

lemma reduced_monochrome (T : TwistedTheory A) {t : Skein.WeightedTangle.Site M} {k}
    (h : SingleWeight k t)
    (y : DecoratedTangle t.boundary) :
    T.underlyingObj (ClosedTerm.of _ (RegularTangle.withWeight h y)) = A.tangleObj y := by
  rw [reduction_of]
  change A.interpretation.eval (ClosedTerm.weightZero _ (RegularTangle.withWeight h y).all) = _
  rw [RegularTangle.all_withWeight]

namespace KnotTests

def crossing (p : Offset) (hp : p.val ≠ 0) : DecoratedTangle straightEnds.unitSite.boundary :=
  (Crossing.crossing standardFraming p hp).tangleAt (fun _ => straightEnds) (fun b => by
    rw [← crossing_foot]
    exact (endpoints_same b).symm)

lemma crossing_branch (p : Offset) (hp : p.val ≠ 0) :
    HasCrossing Bool 0 (some (Crossing.isPositive p.val)) (KnotTests.crossing p hp) :=
  ⟨_, .tangleAt _ _ _, crossing_standard p hp, crossingList_coloredCrossing standardFraming p hp⟩

lemma crossing_pair (p q : Offset) (n : p.val < 0) (h : 0 < q.val) :
    CrossingTriple Bool 0 (KnotTests.crossing p n.ne) (KnotTests.crossing q h.ne')
      straightEnds.through where
  neg := by
    rw [← show Crossing.isPositive p.val = false from decide_eq_false n.not_gt]
    exact crossing_branch p _
  pos := by
    rw [← show Crossing.isPositive q.val = true from decide_eq_true h]
    exact crossing_branch q _
  nil := .straight (endpoints_ready false) 0

variable (m : LocalIdentities D) (e : c.Gap (frame a))
variable {I : Type} [Finite I] {ρ : EndpointConfig I}
    {d : BoxChart U.cylinder (occupiedRegion c a)}
    {w v : Frame (Inner U.cylinder)}

include m e in
lemma traceRules {x : RegularTangle ρ.unitSite} (h : BraidPicture d x w) :
    TraceRules D (fun y => termTrace W c a ((h.coupon T.labels).fill y)) := by
  apply termTrace_traceRules D m.integralDuals m.liftedDuals e
  exact black_safe _ (fun _ k => h.safe _ k)

omit [Nonempty U.X] in
lemma crossing_picture (p : Offset) (hp : p.val ≠ 0)
    (k : CompactFraming (Inner U.cylinder) w)
    (z : StandardStrands U.cylinder.inside d.r d.f w (displacement.strands p.val)) :
    BraidPicture d (RegularTangle.withWeight straightEnds.singleWeight (KnotTests.crossing p hp))
      w := by
  refine ⟨k, RegularTangle.withWeight_supportedAt _ _, Crossing.crossing standardFraming p hp, ?_,
      ?_, ?_⟩
  · rw [RegularTangle.all_withWeight]
    exact .tangleAt _ _ _
  · intro b
    rw [← crossing_foot]
    exact (endpoints_same b).symm
  · rw [crossing_line, (crossing_standard p hp).coframe]
    exact z

include m e in
lemma cross_linkTrace (p q : Offset) (n : p.val < 0) (k : 0 < q.val)
    (h : BraidPicture d (RegularTangle.withWeight straightEnds.singleWeight
          (KnotTests.crossing p n.ne)) w)
    (j : BraidPicture d (RegularTangle.withWeight straightEnds.singleWeight
          (KnotTests.crossing q k.ne')) v)
    (out : EqOn w v (d.f '' cube 1)ᶜ) :
    linkTrace W c a w = linkTrace W c a v := by
  obtain ⟨y, ⟨tr⟩⟩ := m.crossingRule (fun _ => straightEnds) (fun _ => endpoints_ready false)
    (crossing_pair p q n k)
  rw [linkTrace, linkTrace, ← h.line, ← h.again j _ out]
  apply (traceRules m e h).crossing m.liftsResolutions _ _
    (.of _ (RegularTangle.withWeight straightEnds.singleWeight straightEnds.through)) y
  rw [reduced_monochrome, reduced_monochrome, reduced_monochrome]
  exact tr

include m e in
lemma turn_linkTrace {f} (t : FramingTwist f)
    (k : CompactFraming (Inner U.cylinder) w)
    (l : CompactFraming (Inner U.cylinder) v)
    (out : EqOn w v (d.f '' cube 1)ᶜ)
    (z : StandardStrands U.cylinder.inside d.r d.f w straightStrand)
    (y : FramedStrands U.cylinder.inside d.r d.f v straightStrand (fun _ => f)) :
    linkTrace W c a w = linkTrace W c a v := by
  have h :
      BraidPicture d (RegularTangle.withWeight SingleStrand.endpoints.singleWeight
          SingleStrand.endpoints.through) w := by
    refine ⟨k, RegularTangle.withWeight_supportedAt _ _, SingleStrand.endpoints.constantBraid, ?_,
        fun _ => rfl, z⟩
    rw [RegularTangle.all_withWeight]; exact .through _
  have j :
      BraidPicture d (RegularTangle.withWeight SingleStrand.endpoints.singleWeight
          (SingleStrand.twistedTangle t)) v := by
    refine ⟨l, RegularTangle.withWeight_supportedAt _ _, SingleStrand.twistedBraid t, ?_,
        fun b => ?_, y⟩
    · rw [RegularTangle.all_withWeight]; exact SingleStrand.realizes t
    · rw [← SingleStrand.foot]
  obtain ⟨q, ⟨tr⟩⟩ := m.framingShift.shiftedByTwist t
  rw [linkTrace, linkTrace, ← h.line, ← h.again j _ out]
  apply (traceRules m e h).additiveTrace.pure_shift (d := (0, q)) _ rfl
  · rw [reduced_monochrome, reduced_monochrome]; exact tr
  · rw [reduced_monochrome]; exact m.framingShift.through

end KnotTests

variable (m : LocalIdentities D) (e : c.Gap (frame a))
include m e

lemma LocalIdentities.tests :
    InvarianceLaws U.cylinder.inside (occupiedRegion c a) displacement (linkTrace W c a) where
  motion _ h := m.integralDuals.linkTrace_moves W e h
  framingTwist fit k l out t z y :=
    KnotTests.turn_linkTrace (d := ⟨_, _, fit⟩) m e t k l out z y
  cross {r f w v g} fit k l out p n z y := by
    have sm : |g| ≤ 1/4 := (abs_of_pos p).trans_le (n.le.trans displacement.low)
    exact (KnotTests.cross_linkTrace (d := ⟨_, _, fit⟩) m e ⟨_, (abs_neg _).trans_le sm⟩ ⟨_, sm⟩
      (neg_neg_of_pos p) p
      (KnotTests.crossing_picture _ _ l y)
      (KnotTests.crossing_picture _ _ k z)
      out.symm).symm

lemma LocalIdentities.linkTrace_eq (knot : LinkClassification) (wk : GapExistence)
    {w v l} (x : RepresentsLink U.cylinder.inside w l) (y : RepresentsLink U.cylinder.inside v l) :
    linkTrace W c a w = linkTrace W c a v :=
  knot.constant (occupiedRegion_eq wk c a).1 (occupiedRegion_eq wk c a).2 (m.tests e) x y

lemma LocalIdentities.triple_resolution_identity (knot : LinkClassification) (wk : GapExistence)
    {x} (g : Fin 3 → @PathClass U.cylinder.inside.X _ x x)
    (l : Bool → Bool → Bool → List (List (Fin 3)))
    (cy : ∀ a b d, Cycles (ThreeStrands.shuffle a b d) (l a b d)) :
    ∃ w : Bool → Bool → Bool → Frame (Inner U.cylinder),
      (∀ a b d, RepresentsLink U.cylinder.inside (w a b d)
        ((l a b d).map fun s => ⟨x, productLoop g s⟩)) ∧
      AlternatingRelation (fun i j k => linkTrace W c a (w i j k)) := by
  let K := Bool × Bool × Bool
  have v (p : K) := ThreeStrands.realizesPermutation_tripleStack p.1 p.2.1 p.2.2
  choose u showU play black using fun p => (v p).braid
  have warp (p : K) := (u p).framedBraid _ _ (fun i => congrArg FramedPoint.y ((play p).left i))
    (fun i => congrArg FramedPoint.y ((play p).right i))
  obtain ⟨o, d⟩ := occupiedRegion_eq wk c a
  obtain ⟨r, f, w, fit, card, out, tells⟩ := knot.close g o d warp
    (fun p => cy p.1 p.2.1 p.2.2)
  let s : BoxChart U.cylinder (occupiedRegion c a) := ⟨r, f, fit⟩
  have scene (p : K) : BraidPicture s (ThreeStrands.tripleStack p.1 p.2.1 p.2.2) (w p) := by
    refine ⟨(tells p).tidy, (v p).supportedAt, u p, showU p, ?_, ?_⟩
    · rintro (_|_)
      · exact EndpointConfig.same_spots (.refl _) (fun i => ((play p).left i).symm)
      exact EndpointConfig.same_spots _ (fun i => ((play p).right i).symm)
    rw [(black p).coframe]
    exact card p
  let h := scene (false, false, false)
  refine ⟨fun i j k => w (i, j, k), fun i j k => tells (i, j, k), ?_⟩
  have cost i j k :
      linkTrace W c a (w (i, j, k)) =
        termTrace W c a ((h.coupon T.labels).fill (.of _ (ThreeStrands.tripleStack i j k))) :=
    congrArg (termTrace W c a) (h.again (scene (i, j, k)) T.labels (out ..)).symm
  simp only [cost]
  exact CrossingTest.test_pass (KnotTests.traceRules m e h) m.crossingRule m.tripleResolution
    m.liftsResolutions

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open FramedLink (BasedLoopClass RepresentsLink Conjugate LinkClassification RepresentsPath)
open Skein.FramedCurve

variable {α β γ : Type} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

omit [Nonempty U.X] in
abbrev centerMap (U : Manifold.Collars.OrientedManifold 2) : C(U.X, U.cylinder.inside.X) :=
  ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩

lemma step_center (d : BasedLoopClass U.X) :
    Conjugate (centerLoop d)
      (FramedLink.sendBasedLoopClass (inside U k i).e (centerLoop d)) := by
  let b := (k⁻¹ * i).restrictToBand 0
  obtain ⟨x, g⟩ := d
  induction g using Path.Homotopic.Quotient.ind with
  | _ p =>
    have : PathConnectedSpace Band := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Ioo (-1 : ℝ) 1).isPathConnected ⟨_, (0 : Band).prop⟩)
    obtain ⟨q⟩ : Joined (0 : Band) b := PathConnectedSpace.joined _ _
    let f : unitInterval × unitInterval → U.X × Band := fun z => (p z.2, q z.1)
    let m : C(Band, U.X × Band) := ⟨fun y => (x, y), continuous_const.prodMk continuous_id⟩
    refine ⟨(Path.Homotopic.Quotient.mk q).map m, RepresentsPath.square (g := f)
      ((p.continuous.comp continuous_snd).prodMk (q.continuous.comp continuous_fst))
      ?_ ?_ ?_ ?_⟩
    · simp only [f, q.source]; exact (RepresentsPath.mk p).map (centerMap U)
    · simp only [f, p.target]; exact (RepresentsPath.mk q).map m
    · simp only [f, p.source]; exact (RepresentsPath.mk q).map m

    · simp only [f, q.target]; exact ((RepresentsPath.mk p).map (centerMap U)).map
        ⟨(inside U k i).e.f, (inside U k i).e.embedding.continuous⟩

abbrev RepresentsLoops (U : Manifold.Collars.OrientedManifold 2) (w : Frame (Inner U.cylinder))
    (l : List (BasedLoopClass U.X)) :=
  RepresentsLink U.cylinder.inside w (l.map centerLoop)

variable {w v : Frame (Inner U.cylinder)} {l r : List (BasedLoopClass U.X)}

lemma RepresentsLoops.slot (h : Sweep.RepresentsLoops U w l) (k i) :
    Sweep.RepresentsLoops U (pushFrame (inside U k i).e w) l := by
  refine (h.carry _).conj ?_
  clear h
  induction l with
  | nil => exact .nil
  | cons d l ih => exact .cons (step_center d).symm ih

def OrderedIntervals.pair (C : OrderedIntervals) (w v : Frame (Inner U.cylinder)) :=
  pushFrame (C.windowPair U).l.e w + pushFrame (C.windowPair U).r.e v

lemma RepresentsLoops.pair (h : Sweep.RepresentsLoops U w l) (g : Sweep.RepresentsLoops U v r)
    (C : OrderedIntervals) :
    Sweep.RepresentsLoops U (C.pair w v) (l ++ r) := by
  rw [Sweep.RepresentsLoops, List.map_append]
  refine (h.slot _ _).add (g.slot _ _) ?_
  rw [(PushesFrame.canonical ..).supp_eq, (PushesFrame.canonical ..).supp_eq]
  exact (C.windowPair U).separated.low.mono (image_subset_range ..) (image_subset_range ..)

lemma ColoredLink.stack {x y : ClosedTerm X True (vacuumStrip U)} {r : ℝ}
    (h : Sweep.ColoredLink x r w) (g : Sweep.ColoredLink y r v) (C : OrderedIntervals) :
    Sweep.ColoredLink (C.stack x y) r (C.pair w v) :=
  (C.windowPair U).coloredLink h g

lemma representsLoops_exists (kn : LinkClassification) (l : List (BasedLoopClass U.X)) :
    ∃ w, Sweep.RepresentsLoops U w l := by
  induction l with
  | nil => exact ⟨_,RepresentsLink.zero _⟩
  | cons d l ih =>
    obtain ⟨w, h⟩ : ∃ w, Sweep.RepresentsLoops U w [d] := kn.realize (centerLoop d)
    obtain ⟨v, g⟩ := ih
    exact ⟨_, h.pair g OrderedIntervals.has_pair.some⟩

open scoped Classical in
def linkRepresentative {U : Manifold.Collars.OrientedManifold 2} (d : BasedLoopClass U.X) :
    Frame (Inner U.cylinder) :=
  if h : ∃ w, Sweep.RepresentsLoops U w [d] then h.choose else 0

omit [Nonempty U.X] in
lemma linkRepresentative_representsLoops (kn : LinkClassification) (d : BasedLoopClass U.X) :
    Sweep.RepresentsLoops U (linkRepresentative d) [d] := by
  have h : ∃ w, Sweep.RepresentsLoops U w [d] := kn.realize (centerLoop d)
  rw [linkRepresentative, dite_eq_left h]
  exact h.choose_spec

variable {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S}
  {D : CollisionRetraction W V}
  {s : Skein.WeightedTangle.Boundary M} {a : DecoratedTangle s} {c : AnnularChart U M}

def loopTrace {U : Manifold.Collars.OrientedManifold 2} (W : CollisionTransport T)
    (c : AnnularChart U M) (a : DecoratedTangle s)
    (d : BasedLoopClass U.X) : Endomorphism T a :=
  letI : Nonempty U.X := ⟨d.1⟩
  linkTrace W c a (linkRepresentative d)

structure LinkIdentities (D : CollisionRetraction W V) : Prop extends LocalIdentities D where
  linkTools : LinkClassification
  gaps : GapExistence

namespace LinkIdentities

variable (p : LinkIdentities D) (e : c.Gap (frame a))
include p e

lemma equal (h : Sweep.RepresentsLoops U w l) (g : Sweep.RepresentsLoops U v l) :
    linkTrace W c a w = linkTrace W c a v :=
  p.toLocalIdentities.linkTrace_eq e p.linkTools p.gaps h g

lemma linkTrace_pair (h : Sweep.RepresentsLoops U w l) (g : Sweep.RepresentsLoops U v r)
    (C : OrderedIntervals) :
    linkTrace W c a (C.pair w v) = linkTrace W c a v * linkTrace W c a w := by
  have x := linkTerm_coloredLink T.labels h.tidy
  have y := linkTerm_coloredLink T.labels g.tidy
  rw [linkTrace_eq W c a (h.pair g C).tidy (x.stack y C)]
  exact (p.integralDuals.traceExists W e).stack (x.admissibleSweepTerm _ _ one_ne_zero)
    (y.admissibleSweepTerm _ _ one_ne_zero) C

lemma linkTrace_prod (h : Sweep.RepresentsLoops U w l) :
    linkTrace W c a w = (l.map (loopTrace W c a)).prod := by
  induction l generalizing w with
  | nil =>
    have z : Sweep.RepresentsLoops U 0 [] := RepresentsLink.zero _
    rw [p.equal e h z, linkTrace_eq W c a z.tidy (coloredLink_empty _ _ 1)]
    exact (p.integralDuals.traceExists W e).empty
  | cons d l ih =>
    have k := linkRepresentative_representsLoops p.linkTools d
    obtain ⟨v, g⟩ := representsLoops_exists p.linkTools l
    let C := OrderedIntervals.has_pair.some
    have pair : Sweep.RepresentsLoops U (C.pair v (linkRepresentative d)) (d :: l) :=
      (g.pair k C).perm ((List.perm_append_comm (l₁ := l) (l₂ := [d])).map centerLoop)
    rw [p.equal e h pair, p.linkTrace_pair e g k, ih g, List.map_cons, List.prod_cons]
    rfl

lemma loopTrace_linkTrace {d} (h : Sweep.RepresentsLoops U w [d]) :
    loopTrace W c a d = linkTrace W c a w :=
  p.equal e (linkRepresentative_representsLoops p.linkTools d) h

lemma loopTrace_coloredLink {d} (h : Sweep.RepresentsLoops U w [d])
    {z} (k : Sweep.ColoredLink z 1 w) :
    loopTrace W c a d = termTrace W c a z :=
  (p.loopTrace_linkTrace e h).trans (linkTrace_eq W c a h.tidy k)

lemma loopTrace_conj {d d' : BasedLoopClass U.X} (f : Conjugate d d') :
    loopTrace W c a d = loopTrace W c a d' :=
  (p.loopTrace_linkTrace e ((linkRepresentative_representsLoops p.linkTools d).conj
    (.cons (f.post (centerMap U)) .nil))).symm

end LinkIdentities

namespace TripleResolution
open FramedLink MapsPathClass

def table : Bool → Bool → Bool → List (List (Fin 3))
  | false,false,false => [[0],[1],[2]]
  | false,false,true => [[2],[0,1]]
  | false,true,false => [[0],[1,2]]
  | false,true,true => [[0,1,2]]
  | true,false,false => [[2],[0,1]]
  | true,false,true => [[0],[1],[2]]
  | true,true,false => [[0,2,1]]
  | true,true,true => [[1],[2,0]]

lemma table_cyclic (a b c : Bool) :
    Cycles (Crossing.ThreeStrands.shuffle a b c) (table a b c) := by
  cases a <;> cases b <;> cases c <;> simp [table, Cycles] <;> decide

variable {α : Type} [TopologicalSpace α]

def resolutions {x : α} (g : Fin 3 → PathClass x x) (a b c : Bool) :
    List (BasedLoopClass α) :=
  (table a b c).map fun w => ⟨_, productLoop g w⟩

lemma resolution_map {x : α} (g : Fin 3 → PathClass x x)
    {β : Type} [TopologicalSpace β] (u : C(α, β))
    (w : List (Fin 3)) :
    productLoop (fun i => (g i).map u) w = (productLoop g w).map u := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [productLoop,productLoop,ih,Conjugate.map_trans]

omit [Nonempty U.X] in
lemma script_center {x : U.X} (g : Fin 3 → PathClass x x) (a b c : Bool) :
    resolutions (fun i => (g i).map (centerMap U)) a b c =
      (resolutions g a b c).map centerLoop := by
  rw [resolutions, resolutions, List.map_map]
  exact List.map_congr_left (fun w _ => congrArg (Sigma.mk _) (resolution_map g (centerMap U) w))

open Path.Homotopic.Quotient in
lemma polarization {R : Type} [Ring R] (t : BasedLoopClass α → R)
    (cube : ∀ (x : α) (g : Fin 3 → PathClass x x),
      AlternatingRelation (fun a b c => ((resolutions g a b c).map t).prod)) :
    PolarizationLaw t := by
  intro x g h j
  let f (i : Fin 3) := if i = 0 then g else if i = 1 then h else j
  have c := (cube x f).alternating_sum
  simp only [resolutions, table, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    productLoop, trans_refl, mul_one, ← mul_assoc, ← trans_assoc] at c
  exact c

end TripleResolution

lemma LinkIdentities.polarization (p : LinkIdentities D) (e : c.Gap (frame a)) :
    PolarizationLaw (loopTrace W c a) := by
  apply TripleResolution.polarization
  intro x g
  obtain ⟨w, h, cube⟩ := p.toLocalIdentities.triple_resolution_identity e p.linkTools p.gaps
    (fun i => (g i).map (centerMap U)) TripleResolution.table TripleResolution.table_cyclic

  have hLoops (i j k : Bool) :
      Sweep.RepresentsLoops U (w i j k) (TripleResolution.resolutions g i j k) := by
    rw [Sweep.RepresentsLoops, ← TripleResolution.script_center]
    exact h ..
  simpa only [p.linkTrace_prod e (hLoops _ _ _)] using cube

lemma polarization_map {R L : Type} [Ring R] [Ring L] {t : BasedLoopClass α → R}
    (h : PolarizationLaw t) (f : R →+* L) :
    PolarizationLaw (fun d => f (t d)) := by
  intro x g j k
  have := congrArg f (h x g j k)
  simp only [map_add, map_sub, map_mul, map_zero] at this
  exact this

open FramedLink hiding MapsPathClass PathClass
open BraidBox
open Manifold.Cutting

lemma representsLoops_joined {L : Manifold.Collars.OrientedManifold 3} {w : Frame L.toOpenManifold}
    {d : BasedLoopClass L.X}
    (t : RepresentsLink L w [d]) {y} (m : y ∈ Skein.TangleCategory.support w) : Joined y d.1 := by
  obtain ⟨f, _, h, _, k⟩ := t
  obtain ⟨⟨i, u⟩, rfl⟩ := (Set.ext_iff.mp h y).mp m
  obtain rfl : i = (0 : Fin 1) := Fin.ext (by
    have q : i.val < 1 := i.prop
    change i.val = 0
    omega)
  obtain ⟨g, ⟨p, _⟩⟩ := k 0
  have j : Joined (f 0 (spin 0)) d.1 := by
    induction p using Path.Homotopic.Quotient.ind with
    | _ r => exact ⟨r⟩
  obtain ⟨q⟩ := PathConnectedSpace.joined u (spin 0)
  exact Joined.trans ⟨q.map g⟩ j

lemma avoidingBall {V : Set M.inside.X}
    (knot : LinkClassification) (o : IsOpen V) (d : Dense V)
    (x : Manifold.Collars.planeCylinder.inside.X) (z : M.inside.X) :
    ∃ A : Window Manifold.Collars.planeCylinder M, A.support.2 ⊆ V ∧ Joined (A.e.f x) z := by
  let p := BraidBox.cylinderInclusion x

  have k : Braid (fun _ : Unit => p.1) id (fun _ _ => p.1) :=
    ⟨fun _ => contDiff_const, fun _ _ => (cylinderInclusion_cube x).1,
     fun _ _ _ _ => Subsingleton.elim ..,
     fun _ _ _ => .of_forall fun _ => rfl, fun _ _ _ => .of_forall fun _ => rfl⟩
  obtain ⟨r, f, w, fit, card, _, tells⟩ := knot.close (fun _ => .refl z) o d
    (fun _ : Unit => k)
    (fun _ => show Cycles (id : Unit → Unit) [[()]] by simp [Cycles])
  let s : BoxChart M V := ⟨r, f, fit⟩
  refine ⟨⟨s.slot, ⟨x⟩⟩, ?_, representsLoops_joined (d := ⟨z, _⟩) (tells ()) ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact s.fit.into (s.cylinderInclusion_large y)
  change w () (f p) ≠ 0
  intro bad
  have n : clockwiseQuarterTurn = (0 : NormalEnd) := by
    apply ContinuousLinearMap.ext
    intro u
    have j := (card ()).through () p.2 (s.cylinderInclusion_large x).2 (u, 0)
    rw [pullFrame_eq, show w () (f (p.1, p.2)) = 0 from bad] at j
    rw [zero_smul, sub_zero] at j
    exact j.symm
  have h := congrArg (fun p : NormalEnd => p (Skein.FramedInsertion.pair (0, 1)) 0) n
  exact one_ne_zero (α := ℝ) h

/-- Tiny-circle decomposition. -/
structure DiskRank (A : OrdinaryTheory) : Prop where
  pure : Morita.BundledCategory.Crossing.SimpleDegreeZeroEnd (A.tangleObj (Skein.WeightedTangle.emptyTangle Manifold.Collars.planeCylinder))
  unknot : ∃ (b : DecoratedTangle (emptyBoundary Manifold.Collars.planeCylinder)) (y : Manifold.Collars.planeCylinder.inside.X),
    RepresentsLink Manifold.Collars.planeCylinder.inside (frame b) [⟨y, .refl y⟩] ∧
    Nonempty (ShiftedCopies Bool (A.tangleObj (Skein.WeightedTangle.emptyTangle Manifold.Collars.planeCylinder)) (A.tangleObj b))

open Path.Homotopic.Quotient in
lemma LinkIdentities.two (p : LinkIdentities D) (bit : DiskRank A) (e : c.Gap (frame a)) (x : U.X) :
    loopTrace W c a ⟨x, .refl x⟩ = 2 := by
  obtain ⟨b, y, ty, ⟨copies⟩⟩ := bit.unknot
  obtain ⟨o, d⟩ := occupiedRegion_eq p.gaps c a
  obtain ⟨R, m, ⟨q⟩⟩ := avoidingBall p.linkTools o d y (centerMap U x)
  have hLoops : Sweep.RepresentsLoops U (pushFrame R.e (frame b)) [⟨x, .refl x⟩] :=
    (ty.carry R.e).conj (.cons ⟨.mk q, by
      let loop := Path.Homotopic.Quotient.mk q
      change (Path.Homotopic.Quotient.refl _).trans loop = loop.trans (.refl _)
      rw [refl_trans, trans_refl]⟩ .nil)
  have ok : (bareRegion T c a).Allows False (R.hole T.labels True) :=
    black_safe c fun _ h => m (((allowedSupport_le ..).trans (R.hole_fullSupport T.labels True)).2 h)
  let z : ClosedTerm T.labels True (vac Manifold.Collars.planeCylinder) := weightedTerm _ 1 b
  let u := empty T.labels True Manifold.Collars.planeCylinder
  have zpay : T.underlyingObj z = A.tangleObj b :=
    reduced_monochrome T (vac_hue Manifold.Collars.planeCylinder 1) b
  have upay :
      T.underlyingObj u = A.tangleObj (Skein.WeightedTangle.emptyTangle
          Manifold.Collars.planeCylinder) := by
    exact reduced_monochrome T (vac_hue Manifold.Collars.planeCylinder 0)
      (Skein.WeightedTangle.emptyTangle Manifold.Collars.planeCylinder)
  have copies' : Nonempty (ShiftedCopies Bool (T.underlyingObj u) (T.underlyingObj z)) := by
    rw [zpay, upay]
    exact ⟨copies⟩
  have unit : termTrace W c a ((R.hole _ _).fill u) = 1 := by
    rw [R.fill, show R.up u = empty T.labels True _ from R.up_empty]
    exact (p.integralDuals.traceExists W e).empty
  have value :=
    (termTrace_traceRules D p.integralDuals p.liftedDuals e
        ok).additiveTrace.noNegativeHom_shiftedCopies
    copies'.some (.pure (by rw [upay]; exact bit.pure))
  rw [unit, R.fill, Fintype.card_bool, two_smul, one_add_one_eq_two] at value
  exact (p.loopTrace_coloredLink e hLoops ((coloredLink_weightedTerm T.labels 1 b).up R)).trans value

end Sweep

end

end OAI.Geometry.ExoticSphere
