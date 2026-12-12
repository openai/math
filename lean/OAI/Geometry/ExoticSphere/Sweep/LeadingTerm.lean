import OAI.Geometry.ExoticSphere.CrossingBounds.CyclicProduct
import OAI.Geometry.ExoticSphere.CrossingBounds.Enclosure
import OAI.Geometry.ExoticSphere.CrossingBounds.TransitionBounds
import OAI.Geometry.ExoticSphere.Sweep.WidthTwo
import OAI.Geometry.ExoticSphere.Width.PhaseLift
import OAI.Geometry.Skein.CupCap.CyclicTrace

/-!
Identify the leading coefficient of the torus sweep up to a nonzero scalar using the cup and cap of
a moving core. Its action is bijective when the width is positive and the module vanishes at smaller
widths.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.LeadingTerm
open Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Graph.FramedRing (ann tor)
open Graph.PosedTrace
set_option backward.isDefEq.lazyProjDelta false

namespace TraceComparison
open Graph.SideBends
open Sweep (blackTerm)
open Skein.CylinderReparam Skein.CupCap Skein.CupCap.CyclicTrace Skein.CupCap.CupSystem
  Skein.SpatialAlgebra
variable {O : OrdinaryTheory} {T : TwistedTheory O} {F : GlobalDiagram .bare} {r : Mirror F}
  {w : IsLocal F}
  (R : DenseEmbedding (bareTheory w) O) {p : Configuration tor}

section

variable {U : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary U}
  {x y : DecoratedTangle s}
  {u : Arrow O.interpretation (Site.weightZero s ⟨x⟩)}

include R in
lemma curve_nonzero
    (h : SimpleBend (blackTerm O.labels x) (blackTerm O.labels y) u) :
    ∃ g : CupSystem.Hom F x y, g ≠ 0 := by
  obtain ⟨g, rfl⟩ := R.mapArrow_exists h.route
  refine ⟨g, ?_⟩
  rintro rfl
  exact h.nz (map_zero R.map.toLinearMap)

lemma curve_coeff
    (h : SimpleBend (blackTerm O.labels x) (blackTerm O.labels y) u)
    (f : CupSystem.Hom F x y) (hf : Morita.Homogeneous 0 f) (hn : f ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ u = c • R.mapArrow f := by
  obtain ⟨g, rfl⟩ := R.mapArrow_exists h.route
  obtain ⟨c, hc⟩ := h.line _ (R.route_mapArrow f) (R.grade_mapArrow hf)
  have nz : c ≠ 0 := fun hz => hn <|
    (R.mapArrow_inj x y (hc.trans (R.mapArrow_smul c g).symm)).trans (by rw [hz, zero_smul])
  refine ⟨_, inv_ne_zero nz, ?_⟩
  rw [hc, ← Arrow.action_mul, inv_mul_cancel₀ nz, Arrow.one_action]

lemma realizeHom_mul {z} (g : CupSystem.Hom F y z) (f : CupSystem.Hom F x y) :
    R.mapArrow (g ⋄ f) = R.mapArrow g * R.mapArrow f :=
  R.mapArrow_mul g f

lemma realizeHom_reclip {x' y' : DecoratedTangle s} (hx : x = x') (hy : y = y')
    (f : CupSystem.Hom F x y) :
    R.mapArrow (CupSystem.castEndpoints hx hy f) = R.mapArrow f := by subst x' y'; rfl

lemma draw_send {V : Manifold.Collars.CollaredPiece 2} {t : WeightedTangle.Boundary V}
    (a : PhasedTangle.Unary s t)
    (big : NondegenerateInputs (fun _ : Unit => U) V)
    (f : CupSystem.Hom F x y) :
    O.action.applyContext
      (Term.weightZero O.labels (fun _ => ⟨x⟩) ⟨CylinderMovie.applyUnary a x⟩ a big)
      (R.mapArrow f) = R.mapArrow (CupSystem.mapHom a f) :=
  (R.mapArrow_send a big f).symm

end

local instance : Nonempty tor.X := ⟨(1,1)⟩
variable [IntervalOperations] (E : CupSystem r)

section
variable {z : EdgeWire p} {a b : Arrow O.interpretation (SideBends.throughSite p)}
  (k : CupCapRealization z a b)

/-- A drawn curve is a nonzero scalar times the horizontal surface. -/
lemma compare_placed
    {x y : DecoratedTangle vacuumEdge.signature} {x' y' : EdgeWire p}
    {u : Arrow O.interpretation (BlackSite vacuumDot)}
    (h : SimpleBend (blackTerm O.labels x) (blackTerm O.labels y) u)
    (hx : CylinderMovie.applyUnary k.op x = x') (hy : CylinderMovie.applyUnary k.op y = y')
    (f : CupSystem.Hom F x y) (g : CupSystem.Hom F x' y')
    (grade : Morita.Homogeneous 0 f) (nz : f ≠ 0)
    (flat : CupSystem.castEndpoints hx hy (CupSystem.mapHom k.op f) = g) :
    ∃ c : ℂ, c ≠ 0 ∧ O.action.applyContext (throughDiagram O k.op) u = c • R.mapArrow g := by
  obtain ⟨c, hc, e⟩ := curve_coeff R h f grade nz
  refine ⟨c, hc, ?_⟩
  rw [e, ContextAction.applyContext_smul, ← flat, realizeHom_reclip]
  exact congrArg (c • ·) (draw_send R k.op nondegenerate_annulus f)

include R in
lemma cup_ne_zero :
    E.cup k.x .half ≠ 0 := by
  obtain ⟨g, hg⟩ := curve_nonzero R k.cup
  obtain ⟨f, hf⟩ := (E.reprLeft k.x k.x).surjective g
  intro hz
  dsimp only at hf
  rw [hz, map_zero] at hf
  exact hg hf.symm

include R in
lemma cap_ne_zero :
    cap E k.x ≠ 0 := by
  rw [cap]
  intro h
  apply cup_ne_zero R E k
  apply reflect_inj r
  rw [reflect_zero]
  apply castEndpoints_inj (b := vacuumEdge.signature) (cupTarget_half_reflection k.x)
    (mirror_constantDecoration vacuumDot)
  exact h.trans (castEndpoints_zero _ _).symm

include k in
lemma creation_eq_smul :
    ∃ c : ℂ, c ≠ 0 ∧ a = c • R.mapArrow (coevaluation E z) :=
  let ⟨foot, hf⟩ := k.horiz
  let ⟨c, hc, e⟩ :=
    compare_placed R k k.cup k.sends k.sendsOfWire _ _
      (cup_gr E _) (cup_ne_zero R E k)
      (E.horizontal k.x z k.op foot hf k.sends k.sendsOfWire)
  ⟨c, hc, k.cup_draw.trans (by rw [coevaluation]; exact e)⟩

include k in
lemma contraction_eq_smul :
    ∃ c : ℂ, c ≠ 0 ∧ b = c • R.mapArrow (evaluation E z) :=
  let ⟨foot, hf⟩ := k.horiz
  let ⟨c, hc, e⟩ :=
    compare_placed R k k.cap k.sendsOfWire k.sends _ _
      (cap_gr E _) (cap_ne_zero R E k)
      (cap_horizontal E k.x z k.op foot hf k.sends k.sendsOfWire)
  ⟨c, hc, k.cap_draw.trans (by rw [evaluation]; exact e)⟩

lemma realizes_left_whisker (f : CupSystem.Hom F z z) :
    O.action.applyContext (leftTensor (edge p).src O.labels z.mirror) (R.mapArrow f) =
      R.mapArrow (mapFirst z f) := by
  rw [mapFirst]
  exact draw_send R (slotMapFirst z) nondegenerate_band f

include k in

lemma trace_eq_smul (f : CupSystem.Hom F z z) :
    ∃ c : ℂ, c ≠ 0 ∧
      b * O.action.applyContext (leftTensor (edge p).src O.labels z.mirror) (R.mapArrow f) * a =
      R.mapArrow (c • trace E f) := by
  obtain ⟨s, hs, ha⟩ := creation_eq_smul R E k
  obtain ⟨t, ht, hb⟩ := contraction_eq_smul R E k
  refine ⟨t*s, mul_ne_zero ht hs, ?_⟩
  rw [mul_assoc, hb, ha, realizes_left_whisker, Arrow.smul_left, Arrow.smul_right,
    Arrow.smul_right, R.mapArrow_smul, Arrow.action_mul,
    trace_eq, realizeHom_mul, realizeHom_mul]

end

omit [IntervalOperations] in
lemma bijective_smul {I : Type} {A : Morita.IndexedCategory I} (N : Morita.RightModule A) {x : I}
    {f : A.cohomHom x x}
    {c : ℂ} (hc : c ≠ 0) (h : Bijective (N.rightEndAction () f)) :
    Bijective (N.rightEndAction () (c • f)) := by
  have : N.rightEndAction () (c • f) = (Equiv.smulRight hc) ∘ (N.rightEndAction () f) := by
    funext x
    exact map_smul (N.rightAction x) c f
  rw [this]
  exact (Equiv.smulRight hc).bijective.comp h

variable {W : CollisionTransport T} {m : ℕ} [CrossingBounds.EvenSize m] {R}

/-- Leading test at canonical feet. -/
lemma leadingCoeff_bijective (mate : E.HasMate)
    (V : ReflectionEquivalence T) (shear : ReflectionScalar W V) (g : CrossingPoleOrders T)
      (H : LaurentExpansion R T)
    {t : CrossingBounds.CrossingCircuit AnnularWords.models m} (jack :
        CrossingBounds.LeadingTermCriterion O R t)
    {θ : T.laurentHom (throughWire (points m)) (throughWire (points m))}
    (a : RingSweepFactorization W (pose m) (T.arrow _ _ θ))
    (N : CyclicTrace.RightModule F (dot m)) (h : VanishesBelow (points m) N) :
    Bijective (N.rightEndAction () (H.expand θ ((m : ℤ)/2))) := by
  obtain ⟨u, hu, ⟨pay⟩, hTransport⟩ := reducedTransport_circuit W V g shear t a.followsPair
  obtain ⟨f, rfl⟩ := R.mapArrow_exists hu
  obtain ⟨k⟩ := SideBends.sideBends V a
  obtain ⟨c, hc, hb⟩ := trace_eq_smul R E k f
  have lead := (wave a hTransport.clearsPole H).2
  have eq := R.mapArrow_inj _ _ (lead.trans hb)
  rw [eq]
  exact bijective_smul N hc (trace_action_bijective E w mate (jack _ f pay) N h)

end TraceComparison

open Graph.SideBends Skein.CylinderReparam Skein.CupCap Skein.SpatialAlgebra Graph.WidthReduction
  Skein.SweepTrace

variable [IntervalOperations] {O : OrdinaryTheory} {T : TwistedTheory O} {S : PhasePair}
  {F : SweepTrace.Sweep S.places}
  {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O} {W : CollisionTransport T}
    {H : LaurentExpansion R T}
  {r : Mirror (S.globalDiagram .bare)}

theorem leadingCoeff_bijective (V : ReflectionEquivalence T) (shear : ReflectionScalar W V)
    (g : CrossingPoleOrders T)
    (E : CupSystem r) (mate : E.HasMate) (tune : PosedTrace.TraceComparison F H W)
    (jack : ∀ m, [CrossingBounds.EvenSize m] → ∃ t : CrossingBounds.CrossingCircuit
        AnnularWords.models m, CrossingBounds.LeadingTermCriterion O R t) :
    LeadingCoeffBijective F := by
  intro p canon posi N knock
  cases canon with
  | vac =>
    have e : WidthReduction.width (emptyConfig tor) = 0 := rfl
    exact False.elim (by omega)
  | pos m =>
    have hw : WidthReduction.width (points m) = m := CrossingBounds.feet_card ..
    have ha := tune.realizesTrace.loop (pose m)
    rw [pose_hand] at ha
    obtain ⟨a⟩ := ha
    obtain ⟨t, ht⟩ := jack m
    rw [hw, ← tune.coeff_eq]
    exact TraceComparison.leadingCoeff_bijective E mate V shear g H ht a N knock

end Sweep.LeadingTerm

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.LeadingTerm
open Graph Skein.SignedDisk.TangleCategory.Braid Skein.WeightedTangle CrossingBounds
open Skein.CylinderReparam Skein.SpatialAlgebra Skein.CupCap Skein.SweepTrace
set_option maxHeartbeats 50000

lemma smoothing_of_disk_rule {F : Skein.TangleOperad} {P : F.OperadLaws}
    (π : CrossingRealization F P) :
    CrossingModel π.toGradedRealization :=
  crossingModel _ (π.crossingTriple Crossing.standardEnds rfl
      Skein.SignedDisk.TangleCategory.standardCrossing_crossingTriple)

variable {S : PhasePair} {ρ : S.Reflection}

lemma leadingTermCriterion_crossingCircuit (H : CategoryTheory.BigradedDG.Morita.PerfectHulls)
    (π : CrossingRealization (ρ.hullComparison H).action (ρ.hullData H))
    (P : CrossingTheory ρ) (orchard : P.ordinary.CrossingTriangles)
    (M : AnnularWords.Models) (m : ℕ) [EvenSize m] :
    LeadingTermCriterion P.ordinary P.embedding (crossingCircuit M m) :=
  let R : MoritaComparison (ρ.hullComparison H).action P.ordinary :=
    MoritaComparison.fromMorita (ρ.hulls H) P.embedding
  leadingTermCriterion _ _ _ (initialAndTransitionBounds M m) orchard
    ((initialAndTransitionBounds M m).mixedReductionBounds π.toPlanarRealization R
        (smoothing_of_disk_rule π))

/-- The bare leading test in canonical coordinates. -/
theorem leadingCoeff_of_bends [IntervalOperations]
    (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (π : CrossingRealization
        (ρ.hullComparison H).action (ρ.hullData H))
    (E : CupSystem (ρ.mirror .bare)) (mate : E.HasMate)
    (P : CrossingTheory ρ) (orchard : P.ordinary.CrossingTriangles)
    {F : Skein.SweepTrace.Sweep S.places} (tune : PosedTrace.TraceComparison F P.expansion
        P.collisions) :
    WidthReduction.LeadingCoeffBijective F :=
  leadingCoeff_bijective P.reflection P.reflectionScalar P.crossingPoleOrders E mate tune
    (fun m _ => ⟨_, leadingTermCriterion_crossingCircuit H π P orchard _ m⟩)

end Sweep.LeadingTerm

end

end OAI.Geometry.ExoticSphere

/-! ## Reparametrizing a stack -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

namespace Sweep.LeadingTerm.Reparametrization
open Manifold.Gluing Manifold.Cutting Set Function Filter
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.Cylinder
  Skein.CylinderReparam
open Graph.Reparametrization Graph.PosedTrace
open Graph.FramedRing (tor)
open Skein.CylinderMovie (applyUnary nest)

private local instance : T2Space tor.X := tor.hausdorff
local instance : CompactSpace tor.X :=
  inferInstanceAs (CompactSpace (Circle × Circle))

abbrev BandAct (p q : Configuration tor) := DecoratedTangle (Boundary.bare p q).signature

variable {g : tor.X → tor.X}
  (hg : ∀ x, LocalDiffeoAt tor.toOpenManifold tor.toOpenManifold g x)
  {p q r p' q' r' : Configuration tor}

def Match (g : tor.X → tor.X) (p q : Configuration tor) : Prop :=
  pullFrame tor.toOpenManifold (B := tor.toOpenManifold) g q.w = p.w

lemma Match.pen (e : Match g p q) :
    PhasedTangle.pull tor.toOpenManifold g (unphasedBoundary q).field =
      (unphasedBoundary p).field :=
  Field.ext e rfl

include hg

lemma card_match (bi : Bijective g) (e : Match g p q) :
    p.sites.card = q.sites.card := by
  have h (x) : x ∈ p.sites ↔ g x ∈ q.sites := by
    change x ∈ (p.sites : Set tor.X) ↔ g x ∈ (q.sites : Set tor.X)
    rw [←spot_support, ←spot_support]
    exact (hg x).same (congrFun e x)
  refine Finset.card_bij (fun x _ => g x)
    (fun x hx => (h x).mp hx) (fun _ _ _ _ eq => bi.1 eq) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := bi.2 y
  exact ⟨x, (h x).mpr hy, rfl⟩

lemma pull_spots (q : Configuration tor) :
    ∃ p, Match g p q := by
  have h : ∀ x, RegularFrameAt tor.toOpenManifold (pullFrame tor.toOpenManifold g q.w) x :=
    fun x => (regularFrameAt_spot q _).pull_submersion (hg x).smoothAt (hg x).bij.2
  obtain ⟨p, hp⟩ := mk_spot h (closed_of_regularFrameAt h).isCompact
  exact ⟨p, hp.symm⟩

lemma spineHere (z) :
    LocalDiffeoAt (infiniteCylinder tor) (infiniteCylinder tor) (Prod.map g id) z :=
  (hg z.1).prod localDiffeoAt_id

lemma root (e : Match g p q) :
    PhasedTangle.pull (infiniteCylinder tor) (B := infiniteCylinder tor) (Prod.map g id)
      (PhasedTangle.pull (infiniteCylinder tor) (B := tor.toOpenManifold) Prod.fst
        (unphasedBoundary q).field) =
      PhasedTangle.pull (infiniteCylinder tor) (B := tor.toOpenManifold) Prod.fst
        (unphasedBoundary p).field := by
  rw [←e.pen]
  exact (pull_comp (fun z => (spineHere hg z).smoothAt) (fun _ => smoothAt_fst) _).trans
    (pull_comp (A := infiniteCylinder tor) (fun _ => smoothAt_fst) (fun x => (hg x).smoothAt) _).symm

def pullFlat (ep : Match g p p') (eq : Match g q q')
    (a : ExtendedDecoration (Boundary.bare p' q')) : ExtendedDecoration (Boundary.bare p q) where
  field := PhasedTangle.pull (infiniteCylinder tor) (B := infiniteCylinder tor) (Prod.map g id) a.field
  constantEnds := by
    obtain ⟨d, h₀, h₁, h⟩ := a.constantEnds
    refine ⟨d, h₀, h₁, ⟨?_, ?_⟩⟩
    · intro z hz
      have hw := h.west (Prod.map g id z) hz
      rw [gaugePull_one] at hw ⊢
      exact (pull_mono hw).trans (congrFun (root hg ep) z)
    · intro z hz
      have he := h.east (Prod.map g id z) hz
      rw [gaugePull_one] at he ⊢
      exact (pull_mono he).trans (congrFun (root hg eq) z)
  small := by rw [cocompact_eq_bot]; exact eventually_bot
  phaseCondition := by
    rw [←gaugePull_one]
    intro z
    exact (a.phaseCondition _).pull (spineHere hg z).smoothAt
      (.of_forall fun _ => trivial) .refl
      (fun y => ((a.phaseCondition _).regularFrame.surjective y).comp (spineHere hg z).bij.2)

variable (ep : Match g p p') (eq : Match g q q') (er : Match g r r')

def pull (ep : Match g p p') (eq : Match g q q')
    (a : BandAct p' q') : BandAct p q :=
  (pullFlat hg ep eq a.flat).act

lemma pull_defect (a : BandAct p' q') :
    defect (Reparametrization.pull hg ep eq a) =
      PhasedTangle.pull (infiniteCylinder tor) (B := infiniteCylinder tor) (Prod.map g id)
        (defect a) := by
  rw [defect, Reparametrization.pull, ExtendedDecoration.act_extendedDecoration, defect, map_sub]
  exact congrArg (_ - ·) (root hg ep).symm

lemma pull_pen (a : BandAct p' q') :
    (Reparametrization.pull hg ep eq a).field =
      PhasedTangle.pull (TangleCategory.cylinder tor) (B := TangleCategory.cylinder tor)
        (Prod.map g id) a.field := by
  have h (z) :
      LocalDiffeoAt (TangleCategory.cylinder tor) (TangleCategory.cylinder tor) (Prod.map g id) z :=
    (hg z.1).prod localDiffeoAt_id
  rw [← a.flat_decoratedTangle, Reparametrization.pull, ExtendedDecoration.act_extendedDecoration,
      ExtendedDecoration.act_field, ExtendedDecoration.act_field, gaugePull_one, gaugePull_one]
  exact (pull_comp (fun z => (bandIncl_here z).smoothAt) (fun z => (spineHere hg z).smoothAt)
      _).trans
    (pull_comp (fun z => (h z).smoothAt) (fun z => (bandIncl_here z).smoothAt) _).symm

lemma pull_pushMark (G : CylinderReparam.Interval) (p : Field (infiniteCylinder tor)) :
    PhasedTangle.pull (infiniteCylinder tor) (B := infiniteCylinder tor) (Prod.map g id)
      (G.pushMark p) =
      G.pushMark (PhasedTangle.pull (infiniteCylinder tor) (B := infiniteCylinder tor)
          (Prod.map g id) p) := by
  have hf (z) :
      SmoothAt (infiniteCylinder tor) (infiniteCylinder tor) (Prod.map id G.toHomothety⁻¹.f) z :=
    ((OpenInclusion.scale G.toHomothety⁻¹).prodId tor.toOpenManifold).smooth z
  rw [Interval.pushMark_def, Interval.pushMark_def]
  exact (pull_comp (fun z => (spineHere hg z).smoothAt) hf _).trans
    (pull_comp hf (fun z => (spineHere hg z).smoothAt) _).symm

lemma pull_stack [IntervalOperations] (a : BandAct p' q') (b : BandAct q' r') (f : OrderedPair) :
    Reparametrization.pull hg ep er (concat a b rfl f) =
      concat (Reparametrization.pull hg ep eq a) (Reparametrization.pull hg eq er b) rfl f := by
  have e : defect (Reparametrization.pull hg ep er (concat a b rfl f)) =
      defect (concat (Reparametrization.pull hg ep eq a) (Reparametrization.pull hg eq er b) rfl f) := by
    rw [pull_defect, concat_defect, concat_defect, pull_defect, pull_defect, map_add,
      pull_pushMark hg, pull_pushMark hg]
  exact defect_inj e

omit hg
variable {hand : Bool} (w : ConfigurationChange p q hand)

lemma ap_pen (a : BandAct p p) :
    (applyUnary w.op a).field = PhasedTangle.pull (TangleCategory.cylinder tor)
      (B := TangleCategory.cylinder tor) (Prod.map w.symm.f (time hand)) a.field := by
  have h : applyUnary w.symm.op (applyUnary w.op a) = a := by
    change applyUnary (nest w.symm.op w.op) a = a
    rw [w.nest_eq]
    rfl
  have rd :
      gaugePull (TangleCategory.cylinder tor) (B := TangleCategory.cylinder tor)
        (Prod.map w.symm.f (time hand)) (w.symm.op.gauges ())
      (applyUnary w.symm.op (applyUnary w.op a)).field = (applyUnary w.op a).field :=
    w.symm.op.pull_insert (fun _ => applyUnary w.op a) ()
  rw [h, w.symm.op.gauges_one, Pi.one_apply, gaugePull_one] at rd
  exact rd.symm

lemma ap_true (u : ConfigurationChange p q true) (a : BandAct p p) :
    applyUnary u.op a = Reparametrization.pull u.symm.here u.symm.frames u.symm.frames a :=
  DecoratedTangle.ext ((ap_pen u a).trans (pull_pen _ _ _ _).symm)

lemma ap_false (u : ConfigurationChange p q false) (a : BandAct p p) :
    applyUnary u.op a = (Reparametrization.pull u.symm.here u.symm.frames u.symm.frames
        a).mirror := by
  have h (z) :
      SmoothAt (TangleCategory.cylinder tor) (TangleCategory.cylinder tor)
        (Prod.map u.symm.f id) z :=
    ((u.symm.here z.1).prod localDiffeoAt_id).smoothAt
  apply DecoratedTangle.ext
  change (applyUnary u.op a).field = (Reparametrization.pull u.symm.here u.symm.frames u.symm.frames
      a).mirror.field
  rw [ap_pen, mirror_field, pull_pen, gaugePull_one]
  exact (pull_comp (fun z => (flipBand_here z).smoothAt) h _).symm

theorem stack_transport [IntervalOperations] (a : BandAct p r) (b : BandAct r p) :
    ∃ r' : Configuration tor, r'.sites.card = r.sites.card ∧
      ∃ (a' : BandAct q r') (b' : BandAct r' q),
        applyUnary w.op (concat a b rfl .half) = concat a' b' rfl .half := by
  obtain ⟨r', m⟩ := pull_spots w.symm.here r
  refine ⟨r', card_match w.symm.here w.symm.bi m, ?_⟩
  cases hand
  · refine ⟨(Reparametrization.pull w.symm.here m w.symm.frames b).mirror,
        (Reparametrization.pull w.symm.here w.symm.frames m a).mirror, ?_⟩
    rw [ap_false, pull_stack w.symm.here _ m]
    exact CupCap.mirror_halves ..
  · rw [ap_true]
    exact ⟨_, _, pull_stack w.symm.here _ m _ _ _ _⟩

end Sweep.LeadingTerm.Reparametrization

end

end OAI.Geometry.ExoticSphere

/-! ## Bare leading coefficient at arbitrary balanced feet -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep.LeadingTerm

open Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Skein.TangleCategory Skein.SpatialAlgebra Skein.SweepTrace
open Graph.PosedTrace Graph.WidthReduction Graph.Reparametrization
open Graph.FramedRing (tor)

section

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}

private lemma restricts (N : Morita.RightModule B)
    (f : Morita.DGFunctor A B) {i : I} {j : J} (e : f.obj i = j) (x : A.cohomHom i i)
    (h : Bijective ((N.resR f).rightEndAction () x)) :
    Bijective (N.rightEndAction () (Morita.castEnd (A := B) e (mapH (f.map i i) x))) := by
  subst j
  have l : (N.resR f).rightEndAction () x = N.rightEndAction () (mapH (f.map i i) x) := by
    funext y
    obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
    obtain ⟨_, _, rfl⟩ := ((N.resR f).c ..).surj y
    rfl
  rw [l] at h
  exact h

private lemma testProduct (N : Morita.RightModule A) {i} {x y : Morita.CohomologyEnd A i}
    (hx : Bijective (N.rightEndAction () x.val)) (hy : Bijective (N.rightEndAction () y.val)) :
    Bijective (N.rightEndAction () (x*y).val) := by
  have l : N.rightEndAction () (x*y).val = N.rightEndAction () y.val ∘ N.rightEndAction () x.val :=
    funext fun z => (Morita.rightAction_assoc z x.val y.val).symm
  rw [l]
  exact hy.comp hx

end

variable [Skein.CylinderReparam.IntervalOperations] {S : PhasePair}
  {F : Skein.SweepTrace.Sweep S.places}

lemma leadingCoeff_bijective_both (crest : LeadingCoeffBijective F) (chart : Chart F)
    (q : Configuration tor) (balanced : charge q = 0) (pos : 0 < Graph.WidthReduction.width q)
    (hand : Bool)
    (N : Morita.RightModule (raw S q)) (knock : KillsLowerWidth q N) :
    Bijective (N.rightEndAction () (theta F q hand ((Graph.WidthReduction.width q :
            ℤ)/2)).val) := by
  obtain ⟨p, hc, hw, h⟩ := dress q balanced
  obtain ⟨w⟩ := h hand
  let f : Morita.DGFunctor (raw S p) (raw S q) :=
    CategoryTheory.DG.toFun (push (S.globalDiagram .bare) w.op)
  have small : KillsLowerWidth p (N.resR f) := by
    intro r lt x y
    change Subsingleton (N.cohomology () (Skein.CylinderMovie.applyUnary w.op
          (Skein.CylinderReparam.concat x y rfl .half)))
    obtain ⟨r', sz, a, b, e⟩ := Reparametrization.stack_transport w x y
    have lt' : Graph.WidthReduction.width r' < Graph.WidthReduction.width q :=
      lt_of_eq_of_lt sz (hw ▸ lt)
    rw [e]
    exact knock r' lt' a b
  rw [←hw, ←w.port_theta chart, port_apply]
  exact restricts N f w.hit _ (crest p hc (hw.symm ▸ pos) _ small)

lemma leadingCoeff_bijective_product (crest : LeadingCoeffBijective F) (chart : Chart F)
    (bd : Bounded F)
    (q : Configuration tor) (balanced : charge q = 0) (pos : 0 < Graph.WidthReduction.width q)
    (N : Morita.RightModule (raw S q)) (knock : KillsLowerWidth q N) :
    Bijective (N.rightEndAction () (pairedSeries F q (Graph.WidthReduction.width q)).val) := by
  have h := bd.both chart q balanced
  have e :
      (Graph.WidthReduction.width q : ℤ) = (Graph.WidthReduction.width q : ℤ) / 2 +
        (Graph.WidthReduction.width q : ℤ) / 2 := by
    obtain ⟨_, h⟩ := width_even q balanced
    omega
  rw [pairedSeries, e, (h true).mul_add (h false)]
  exact testProduct N
    (leadingCoeff_bijective_both crest chart q balanced pos true N knock)
    (leadingCoeff_bijective_both crest chart q balanced pos false N knock)

theorem bare_leadingCoeff_bijective (chart : Chart F) (bd : Bounded F)
    (crest : LeadingCoeffBijective F) :
    BareLeadingCoeffBijective F :=
  fun b => leadingCoeff_bijective_product crest chart bd b.points
    (Tangle.FramedPoints.torus_charge_eq_zero AnnularWords.models b)

end Sweep.LeadingTerm

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Sweep

attribute [local instance] Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderMovie.hasMovieOperations Skein.CylinderReparam.intervalActions

attribute [local irreducible] Excision.Chamber.chamberExtension

namespace LeadingTerm

theorem canonical_leadingCoeff_bijective : Graph.WidthReduction.LeadingCoeffBijective bareSweep :=
  leadingCoeff_of_bends (ρ := Excision.Chamber.reflection) CategoryTheory.BigradedDG.perfectHulls
    Annulus.MixedDiagrams.diskResolutionRules _ (Excision.BandAdjunction.hasMate .bare)
    Passage.system sweepData.crossingRule Graph.traceComparison

end LeadingTerm

theorem leadingCoeff_bijective : WidthBound (cyclicSweep Annulus.parallelCores.models) :=
  Width.PhaseLift.leadingTerm_bijective (R := Excision.Chamber.reflection)
    (v := Excision.Phase.orbitAndCompression)
    (F := bareSweep) (T := cyclicSweep AnnularWords.models)
    Excision.Phase.liftDecomposition (agreesOnTorus AnnularWords.models)
    (LeadingTerm.bare_leadingCoeff_bijective (S := Excision.Chamber.chamberPair)
        (F := bareSweep) Graph.traceComparison.chart Graph.bounded
        LeadingTerm.canonical_leadingCoeff_bijective)

end Sweep

end

end OAI.Geometry.ExoticSphere
