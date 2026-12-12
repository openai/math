import OAI.Geometry.Skein.DiskEnhancement.ElementaryOperations
import OAI.Geometry.Skein.DiskEnhancement.OrderedCriterion

/-!
Binary juxtaposition supplies the basic horizontal lifts on pairs of boundaries.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open CouponArray SpatialAlgebra

variable [IntervalOperations]
variable {C : CylinderAlgebra .bare} {o : PrismExtension C} {X : VerticalEvaluation o}
variable {A : (point C).Lift} {E : FamilyEnhancement o A}
variable {v : ArrayAction}
variable {P Q : Topology.Prism} {m n k : ℕ}
open SignedDisk (OrderedPair OrderedConfig)
open TangleCategory (TangleOperations)
open OAI.CategoryTheory.DG.MarkedDG

local notation "U" => Topology.Prism.unit

abbrev VerticalIdentification.evaluatePoint (b : VerticalIdentification E X) {x y : VertexLabel U}
    (p : Feasible x y) :=
  b.evaluateOperand p Topology.Prism.unit.point

lemma stack_idle (x : FrameRow) (p : CylinderReparam.OrderedPair) :
    concat (e := boundaryPair x x) (d := boundaryPair x x) (DiskEnhancement.idle x)
      (DiskEnhancement.idle x) rfl p = DiskEnhancement.idle x :=
  (constantDecoration_concat (e := boundaryPair x x) (DiskEnhancement.idle x) p).trans
    (rescale_constantDecoration ..)

variable {d : ComposableRelation} {S : HorizontalSystem v}
namespace VerticalIdentification
variable (b : VerticalIdentification E X)

include b
lemma composeVertical_idle (x : FrameRow) (p : Feasible (constantBoundary x) (constantBoundary x))
    {i j k : ObjectFamily (familyColor p)}
    (h : i.get Topology.Prism.unit.point = DiskEnhancement.idle x)
      (l : j.get Topology.Prism.unit.point = DiskEnhancement.idle x)
    (w : k.get Topology.Prism.unit.point = DiskEnhancement.idle x) :
    (X.composeVertical p p).obj (i, j) = k := by
  have s :=
    congrArg (fun m => m.obj (i, j)) (b.composeVertical_evaluateOperand p p
        Topology.Prism.unit.point)
  rw [comp_obj, comp_obj, Function.comp_apply, Function.comp_apply, MarkedDG.tensor_obj,
      Prod.map_apply,
    b.evaluateOperand_obj, b.evaluateOperand_obj, b.evaluateOperand_obj, h, l] at s
  refine ObjectFamily.ext fun t => ?_
  obtain rfl : t = Topology.Prism.unit.point := Topology.Prism.unit_eq ..
  rw [s, A.mul_obj, w]
  exact stack_idle ..

lemma nullary_ff {x : FrameRow} {p : Feasible (constantBoundary x) (constantBoundary x)}
    {u : Fin 0 → EdgeColor U} (n : Operation u (familyColor p))
    (l : (emptyLabel n).get Topology.Prism.unit.point = DiskEnhancement.idle x)
    (h : QuasiFullyFaithful ((A.cat x x).point (DiskEnhancement.idle x))) :
    QuasiFullyFaithful (nullaryArrow X n).map := by
  change QuasiFullyFaithful ((X.tensorFamily u).diagram.unit.hom ≫
      state (X := X.cat (familyColor p)) (emptyLabel n))
  apply (qff_of_iso _).comp
  apply (b.dk p Topology.Prism.unit.point).qff.of_comp
  rw [state_map, b.evaluateOperand_obj, l]
  exact h

lemma nullaryHasOutputLifts (h : QuasiFullyFaithful ((A.cat emptyBoundary emptyBoundary).point
        (DiskEnhancement.idle _)))
    (l : HorizontalBoundaryLaws S) (a : DiskTuple U (Fin 0)) (u : InputTuple 0 d U) :
    HasOutputLifts S X a.horizontalBar u := by
  let w : InputTuple 1 d U :=
    fun _ => ⟨fun _ => constantBoundary emptyBoundary, fun _ => feasible_refl _⟩
  have e : S.TransportsDiagram a.horizontalBar u w := ⟨fun _ => l.push a _⟩
  refine ⟨w, e, ?_⟩
  intro i
  obtain rfl : i = 0 := Subsingleton.elim ..
  have val {x y} (p : d.Related x y) :
      (emptyLabel ((e.operationDiagram 0).relatedOperation p)).get Topology.Prism.unit.point = DiskEnhancement.idle _ :=
    l.pureGenerators a (u.horizontalRow p) (e.shifts p) Topology.Prism.unit.point _
  let g : OperationLift X (e.operationDiagram 0) := {
    supportedMap p := nullaryArrow X ((e.operationDiagram 0).relatedOperation p)
    realizes p := realizes_nullaryArrow X _
    doubles p q F x y := by
      erw [nullaryArrow, nullaryArrow, nullaryArrow, SupportedMap.constObj_evalLabels,
          SupportedMap.constObj_evalLabels, SupportedMap.constObj_evalLabels,
        F.pair_labelOfObj, F.map_labelOfObj]
      exact congrArg (F.labelOfObj (X := X.cat _))
        (b.composeVertical_idle emptyBoundary (feasible_refl _) (val p) (val q) (val _))
  }
  exact ⟨g, fun p => b.nullary_ff _ (val p) h⟩

end VerticalIdentification

variable {T : TangleOperations} {e : SplitPlacement} {a : DiskTuple U (Fin 2)}

abbrev mergedPair (T : TangleOperations) (e : SplitPlacement) (x : BoundaryPair) :=
  mergedBoundary T e (boundaries x)

abbrev leftOf (x : BoundaryPair) := x.1.config

abbrev rightOf (x : BoundaryPair) := x.2.config

structure HorizontalLift (A : (DiskEnhancement.point C).Lift) (T : TangleOperations)
    (e : SplitPlacement) where
  turn (x y : BoundaryPair) :
    A.cat (leftOf x) (leftOf y) ⊗ A.cat (rightOf x) (rightOf y) ⟶
      A.cat (mergedPair T e x) (mergedPair T e y)
  «over» (x y) :
    DGModel.Over ((A.cell _ _).box (A.cell _ _)) (A.cell _ _) (turn x y)
      (C.binary (besideOperation T e (boundaries x) (boundaries y)))
  ff (x y) : QuasiFullyFaithful (turn x y)
  follow (x y z : BoundaryPair) :
    pairComposition (pointComposition A) (boundaries x) (boundaries y) (boundaries z) ≫ turn x z =
      (turn x y ⊗ₘ turn y z) ≫ A.mul _ _ _

structure BoundaryPairDiagram (d : ComposableRelation) where
  dest : d.R → BoundaryPair
  ok {x y} (p : d.Related x y) :
    FeasibleFamily (pairedBoundaries (boundaries (dest x))) (pairedBoundaries (boundaries (dest y)))

namespace BoundaryPairDiagram
variable (c : BoundaryPairDiagram d) {x y z : d.R}

def inputTuple : InputTuple 2 d U :=
  fun i => ⟨fun x => pairedBoundaries (boundaries (c.dest x)) i, fun p => c.ok p i⟩

def mergedDiagram (T : TangleOperations) (e : SplitPlacement) : BoundaryDiagram d U where
  boundary x := constantBoundary (mergedPair T e (c.dest x))
  ok := by
    intro x y p t
    exact ⟨beside T e (boundaries (c.dest x)) (boundaries (c.dest y))
      (c.ok p 0 t).some (c.ok p 1 t).some⟩

omit [IntervalOperations] in
lemma sends (t : JuxtapositionLaw S T e a) :
    S.TransportsDiagram a.horizontalBar c.inputTuple (fun _ => c.mergedDiagram T e) :=
  ⟨fun x => t.push (boundaries (c.dest x))⟩

variable (f : HorizontalLift A T e) (b : VerticalIdentification E X)

def comparisonComposite (p : d.Related x y) :
    X.cat ((c.inputTuple 0).color p) ⊗ X.cat ((c.inputTuple 1).color p) ⟶
      X.cat ((c.mergedDiagram T e).color p) :=
  (b.evaluatePoint ((c.inputTuple 0).ok p) ⊗ₘ b.evaluatePoint ((c.inputTuple 1).ok p)) ≫
    f.turn (c.dest x) (c.dest y) ≫ inv (b.evaluatePoint ((c.mergedDiagram T e).ok p))

lemma comparisonComposite_gong (p : d.Related x y) :
    c.comparisonComposite f b p ≫ b.evaluatePoint ((c.mergedDiagram T e).ok p) =
      (b.evaluatePoint ((c.inputTuple 0).ok p) ⊗ₘ b.evaluatePoint ((c.inputTuple 1).ok p)) ≫
        f.turn (c.dest x) (c.dest y) := by
  erw [comparisonComposite, assoc, assoc, IsIso.inv_hom_id, comp_id]

abbrev compose (X : VerticalEvaluation o) (u : BoundaryDiagram d U)
    (p : d.Related x y) (q : d.Related y z) :=
  X.composeVertical (u.ok p) (u.ok q)

lemma comparisonComposite_follow (p : d.Related x y) (q : d.Related y z) :
    tensorCompose (BoundaryPairDiagram.compose X (c.inputTuple 0) p q)
      (BoundaryPairDiagram.compose X (c.inputTuple 1) p q) ≫
        c.comparisonComposite f b (d.seq p q) =
      (c.comparisonComposite f b p ⊗ₘ c.comparisonComposite f b q) ≫ BoundaryPairDiagram.compose X
        (c.mergedDiagram T e) p q := by
  have g (u : BoundaryDiagram d U) :=
    b.composeVertical_evaluateOperand (u.ok p) (u.ok q) Topology.Prism.unit.point
  apply (cancel_mono (b.evaluatePoint ((c.mergedDiagram T e).ok (d.seq p q)))).mp
  exact (transfer_iff (tensorCompose_compatibleMap (g (c.inputTuple 0)) (g (c.inputTuple 1)))
      (g (c.mergedDiagram T e))
    (c.comparisonComposite_gong f b p) (c.comparisonComposite_gong f b q) (c.comparisonComposite_gong f b (d.seq p q))).mpr
      (congrArg (_ ≫ ·) (f.follow (c.dest x) (c.dest y) (c.dest z)))

def operationLift (t : JuxtapositionLaw S T e a) :
    OperationLift X ((c.sends t).operationDiagram 0) where
  supportedMap p := DiskEnhancement.binaryArrow (fun i => X.cat ((c.inputTuple i).color p)) (c.comparisonComposite f b p)
  realizes := by
    intro x y p
    let l := (c.sends t).shifts p
    let h := besideOperation T e (boundaries (c.dest x)) (boundaries (c.dest y))
    refine realizes_binaryArrow X _ (S.horizontalTerm l 0) (c.comparisonComposite f b p)
      (fun _ => C.binary h)
      (fun _ => PlacementCompatibility.of_op C h)
      (t.binaryComparison (boundaries (c.dest x)) (boundaries (c.dest y)) l)
      (((rectangularOperations v U).horizontalOps S).atSet l 0) ?_
    intro r
    obtain rfl : r = Topology.Prism.unit.point := Topology.Prism.unit_eq ..
    exact b.evaluateAt_binary ((c.inputTuple 0).ok p) ((c.inputTuple 1).ok p)
      ((c.mergedDiagram T e).ok p) _
      (f.over (c.dest x) (c.dest y)) (c.comparisonComposite_gong f b p)

  doubles p q F u w := by
    rw [binaryArrow_evalLabels, binaryArrow_evalLabels, binaryArrow_evalLabels]
    have h := congrArg
      (fun m => F.map m (F.pair (F.pair (u 0) (u 1)) (F.pair (w 0) (w 1))))
      (c.comparisonComposite_follow f b p q)
    rw [F.map_comp, map_tensorCompose, F.map_comp, F.map_tensor] at h
    exact h.symm

include f b

lemma hasOutputLifts (t : JuxtapositionLaw S T e a) :
    HasOutputLifts S X a.horizontalBar c.inputTuple := by
  refine ⟨_, c.sends t, ?_⟩
  intro i
  obtain rfl : i = 0 := Subsingleton.elim ..
  refine ⟨c.operationLift f b t, fun p => ?_⟩
  change QuasiFullyFaithful (DiskEnhancement.binaryArrow (fun i => X.cat ((c.inputTuple i).color p))
      (c.comparisonComposite f b p)).map
  rw [binaryArrow_map, comparisonComposite]
  exact (qff_of_iso _).comp ((qff_of_iso _).comp ((f.ff _ _).comp (qff_of_iso _)))

end BoundaryPairDiagram

section
variable (o)
include o

lemma feasible_of_nonemptyFiber (x y : VertexLabel P) (p : P)
    (h : NonemptyFiber (x.conf p) (y.conf p)) :
    Feasible x y := by
  obtain ⟨i, -⟩ := (evalMap_fullyFaithful o p x y).cover h.some
  exact fun t => ⟨i.get t⟩

lemma routing1 {p q : P} (h : ConnectsTo P p q SignedDisk.OrderedConfig.config) (a : BoundaryDiagram d U) :
    ∃ g : d.R → SignedDisk.OrderedConfig, ∃ u : BoundaryDiagram d P, u.pull (Topology.Prism.const U p) = a ∧
      ∀ x, (u.boundary x).conf q = (g x).config := by
  choose y g start finish using fun x => h ((a.boundary x).conf Topology.Prism.unit.point)
  refine ⟨g, ⟨y, ?_⟩, BoundaryDiagram.ext (fun x => VertexLabel.ext fun t =>
    (start x).trans (congrArg _ (Topology.Prism.unit_eq ..))), finish⟩
  intro x z w
  refine feasible_of_nonemptyFiber o _ _ p ?_
  rw [start, start]
  exact a.ok w Topology.Prism.unit.point

lemma routing (h : ConnectsToOrdered) (a : InputTuple 2 d U) :
    ∃ P, ∃ i j : U ⟶ P, ∃ u : InputTuple 2 d P, ∃ c : BoundaryPairDiagram d,
      u.pull i = a ∧ u.pull j = c.inputTuple := by
  obtain ⟨P, p, q, h⟩ := h
  choose g u start finish using fun l => routing1 o h (a l)
  let i := Topology.Prism.const U p
  let j := Topology.Prism.const U q
  let r (x : d.R) : BoundaryPair := (g 0 x, g 1 x)

  have endeq (l : Fin 2) (x : d.R) :
      ((u l).pull j).boundary x = pairedBoundaries (boundaries (r x)) l := by
    apply VertexLabel.ext
    intro t
    fin_cases l
    · exact finish 0 x
    · exact finish 1 x
  let c : BoundaryPairDiagram d := {
    dest := r
    ok h l := by rw [← endeq,← endeq]; exact ((u l).pull j).ok h
  }
  exact ⟨P, i, j, u, c, funext start, funext fun l => BoundaryDiagram.ext (endeq l)⟩

end

lemma basicHorizontalLifts (h : ConnectsToOrdered) (l : HorizontalBoundaryLaws S)
    (b : VerticalIdentification E X) (T : TangleOperations)
    (fan : ∀ e : SignedDisk.OrderedPair, HorizontalLift A T e.toSplitPlace)
    (dust : QuasiFullyFaithful ((A.cat emptyBoundary emptyBoundary).point
          (DiskEnhancement.idle _))) :
    BasicHorizontalLifts S X where
  nullary a _ u := b.nullaryHasOutputLifts dust l a u
  binary := by
    obtain ⟨e, a, t⟩ := l.pairedBoundaries T
    refine ⟨a, fun _ w => ?_⟩
    obtain ⟨P, i, j, u, c, start, finish⟩ := routing o h w
    exact ⟨P, i, j, u, start, finish.symm ▸ c.hasOutputLifts (fan e) b t⟩

open SignedDisk TangleCategory Skein

variable [HasMovieOperations] {K : BallOperations} {kit : CylinderModels K}
  {films : FilmComposition K} {pl : Placements K}
variable {sect : Sector} {V : TangleAction K pl.toTangleOperations sect}
variable {cnt : BareComparison kit films pl} {M : TangleComparison films pl V}
variable {D : MapClass}

lemma OrderedCriterion.basicHorizontalLifts (test : OrderedCriterion cnt M D)
    (a : RigidEnhancement cnt M)
    (h : ConnectsToOrdered) (l : HorizontalBoundaryLaws S)
    {o : PrismExtension (kit.obj .bare)} {E : FamilyEnhancement o a.lift}
    {X : VerticalEvaluation o} (b : VerticalIdentification E X) :
    BasicHorizontalLifts S X := by
  refine DiskEnhancement.basicHorizontalLifts h l b pl.toTangleOperations (fun e => ?_)
    (test.generationLaws a.orderedEnhancement).nullary
  exact {
    turn := horizontalMap a.orderedEnhancement e
    «over» x y := (a.orderedEnhancement.gradedComparison.correct (besideMove V.juxtaposition e x y)).over
    ff := (test.generationLaws a.orderedEnhancement).horizontal e
    follow := (test.coherenceLaws a.orderedEnhancement).square e
  }

end

end OAI.Geometry.Skein.DiskEnhancement
