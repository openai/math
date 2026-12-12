import OAI.Geometry.ExoticSphere.ApertureAlgebra.MarkedCylinder
import OAI.Geometry.ExoticSphere.Detection.MarkedPairing
import OAI.Geometry.ExoticSphere.MarkedCylinder

/-!
Cutting sends the vacuum to the pairing of the distinguished vectors. The marked class inserts the
trace at slot ten in this pairing.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (orientation preservesIdentity grading markedBand cylinder)
open CylinderOperators

abbrev closedStage := MarkedPair.cut Skein.Khovanov.SignedOperations.operations

abbrev emptyDecoration := PhasedLink.empty closedStage

abbrev traceCylinder (a : SeamTori.TorusFactor) :
    Presentation.Cylinder emptyDecoration emptyDecoration Fixed.zero Fixed.late :=
  Action.atQuarter orientation preservesIdentity a

abbrev eastVacuum : UpperCap emptyDecoration Fixed.late := markedBand.above closedStage

abbrev westVacuum : LowerCap emptyDecoration Fixed.late := markedBand.fromBottom closedStage

variable {I : Type}

structure BoundaryCycles (A : Morita.IndexedCategory I) (obj : PhasedLink closedStage → I) where
  cylinder {a b i j} (P : Presentation.Cylinder a b i j) :
    Cycle (A.homComplex (obj a) (obj b)) (grading.deg P.rep)
  edit (a b : PhasedLink closedStage) (i j) (h : GeneratingRelation (a.color i) (b.color j)) :
    Presentation.Primitive (A.homComplex (obj a) (obj b)) (h.degree grading)
      (linearCombination (fun x : Presentation.Cylinder a b i j => (cylinder x).x) h.difference)
  comp {a b d i j p} (y : Presentation.Cylinder b d j p) (x : Presentation.Cylinder a b i j) :
    Presentation.Primitive (A.homComplex (obj a) (obj d)) (grading.deg y.rep + grading.deg x.rep)
      ((cylinder (y.glue x)).x - (A.compPair _ _ _).e (cylinder y).x (cylinder x).x)
  product (a : PhasedLink closedStage) {i j : Height} (h : i < j) :
    Presentation.Primitive (A.homComplex (obj a) (obj a)) 0 ((cylinder (a.identityRep h)).x - A.id _)

variable {A : Morita.IndexedCategory I} {obj : PhasedLink closedStage → I}
  (b : BoundaryCycles A obj)

def BoundaryCycles.traceClass (a : SeamTori.TorusFactor) :
    Morita.DegreeZeroClass A (obj emptyDecoration) where
  val := (b.cylinder (traceCylinder a)).classOf
  degree := by
    have hc :
        Morita.Homogeneous (grading.deg (traceCylinder a).rep)
          (b.cylinder (traceCylinder a)).classOf :=
      Cochain.cl_G _ (b.cylinder (traceCylinder a)).closed (b.cylinder (traceCylinder a)).homogeneous
    have p : grading.deg (traceCylinder a).rep = 0 :=
      Insertion.degree_atHeight orientation preservesIdentity a _ _ grading
    exact (congrArg (fun d => Morita.Homogeneous d (b.cylinder (traceCylinder a)).classOf) p).mp hc

def BoundaryCycles.traces : Traces A (obj emptyDecoration) where
  slot j := b.traceClass (.slot j)
  seam j := b.traceClass (.seam j)

structure EasternCycles (n : Morita.PointedRightModule A (obj emptyDecoration)) where
  cycle {a i} (p : UpperCap a i) : Cycle (n.bimodule.c () (obj a)) (grading.deg p.rep)
  edit (a : PhasedLink closedStage) i (h : GeneratingRelation (a.color i) (PhasedBoundary.high closedStage)) :
    Presentation.Primitive (n.bimodule.c () (obj a)) (h.degree grading) (linearCombination (fun x : UpperCap a i => (cycle x).x) h.difference)
  action {a a' i j} (y : UpperCap a' j) (x : Presentation.Cylinder a a' i j) :
    Presentation.Primitive (n.bimodule.c () (obj a)) (grading.deg y.rep + grading.deg x.rep)
      ((cycle (y.glue x)).x - (n.bimodule.pairRight _ _ _).e (cycle y).x (b.cylinder x).x)
  vacuum_eq : (cycle eastVacuum).classOf = n.point

structure WesternCycles (k : Morita.PointedLeftModule A (obj emptyDecoration)) where
  cycle {a i} (p : LowerCap a i) : Cycle (k.bimodule.c (obj a) ()) (grading.deg p.rep)
  edit (a : PhasedLink closedStage) i (h : GeneratingRelation (PhasedBoundary.low closedStage) (a.color i)) :
    Presentation.Primitive (k.bimodule.c (obj a) ()) (h.degree grading) (linearCombination (fun x : LowerCap a i => (cycle x).x) h.difference)
  action {a a' i j} (y : Presentation.Cylinder a a' i j) (x : LowerCap a i) :
    Presentation.Primitive (k.bimodule.c (obj a') ()) (grading.deg y.rep + grading.deg x.rep)
      ((cycle (y.glue x)).x - (k.bimodule.pairLeft _ _ _).e (b.cylinder y).x (cycle x).x)
  vacuum_eq : (cycle westVacuum).classOf = k.point

abbrev barStages (n : Morita.RightModule A) (k : Morita.LeftModule A) :=
  k.underlying.barData n.underlying () ()

variable {b} {n : Morita.PointedRightModule A (obj emptyDecoration)}
  {k : Morita.PointedLeftModule A (obj emptyDecoration)}
variable (e : EasternCycles b n) (w : WesternCycles b k)

def evaluationTable : ChainRealization grading (barStages n.bimodule k.bimodule) where
  obj := obj
  units := A.units
  right_unital := n.bimodule.unital.a _
  left_unital := k.bimodule.unital.b _
  cylinderCycle := b.cylinder
  upperCycle := e.cycle
  lowerCycle := w.cycle
  cylinderPrimitive := b.edit
  upperPrimitive := e.edit
  lowerPrimitive := w.edit
  compositionPrimitive := b.comp
  upperActionPrimitive := e.action
  lowerActionPrimitive := w.action
  unitPrimitive := b.product

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (orientation preservesIdentity grading markedBand cylinder)
open CylinderOperators

open WesternCollar

variable {I : Type} {A : Morita.IndexedCategory I} {obj : PhasedLink closedStage → I}
variable {b : BoundaryCycles A obj} {n : Morita.PointedRightModule A (obj emptyDecoration)}
  {k : Morita.PointedLeftModule A (obj emptyDecoration)}
variable (e : EasternCycles b n) (w : WesternCycles b k)

local notation "TB" => evaluationTable e w
local notation "T" => b.traces.markedPairing n k

lemma upper_eq_point :
    (show n.bimodule.cohomology () (obj emptyDecoration) from Evaluation.upperClass
        (TB).enhancement markedBand) = n.point :=
  ((TB).upper_cls eastVacuum).trans e.vacuum_eq

lemma lower_eq_point :
    (show k.bimodule.cohomology (obj emptyDecoration) () from Evaluation.lowerClass
        (TB).enhancement markedBand) = k.point :=
  ((TB).lower_cls westVacuum).trans w.vacuum_eq

lemma evaluate_trace (a : SeamTori.TorusFactor) :
    (show A.cohomHom (obj emptyDecoration) (obj emptyDecoration) from (TB).cylinderClass markedBand
        (traceCylinder a)) = (b.traceClass a).val :=
  (TB).band_cls (traceCylinder a)

lemma marked_eq_trace :
    (show A.cohomHom (obj emptyDecoration) (obj emptyDecoration) from (TB).cylinderClass markedBand
        cylinder) = (T).trace.val :=
  by
    refine Eq.trans ?_ (evaluate_trace e w (.slot 10))
    exact congrArg ((TB).band (a := emptyDecoration) (b := emptyDecoration) (i := Fixed.zero)
        (j := Fixed.late))
        (ApertureAlgebra.MarkedCylinder.cls_eq_torusFactor preservesIdentity Action.quarter
          (by change (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1/2; norm_num))

/-- Map from closed to the pairing, tracking both values. -/
structure CutMap {J : Type} {C : Morita.IndexedCategory J} {i : J} (t : MarkedPairing C i) where
  map : ClosedSkein.SkeinModule →ₗ[ℂ] Morita.Cohomology t.total
  map_vacuum : map ClosedSkein.vacuum = t.vacuum
  map_marked : map ClosedSkein.marked = t.marked

def cut : CutMap (T) where
  map := Evaluation.compare (TB).enhancement
  map_vacuum := by
    rw [← MarkedCylinder.closedClasses_eq_vacuum_marked.1]
    refine (Evaluation.compare_empty (TB).enhancement).trans ?_
    have h := congrArg₂ (fun x y => Morita.barPairing x y) (upper_eq_point e w) (lower_eq_point e w)
    exact h
  map_marked := by
    rw [← MarkedCylinder.closedClasses_eq_vacuum_marked.2]
    have hx :
        Evaluation.RepresentsMarkedCylinder (TB).enhancement
          ((TB).cylinderClass markedBand cylinder) :=
      ⟨cylinder, rfl, (TB).represents_cylinderClass _ _⟩
    refine (Evaluation.compare_marked (TB).enhancement hx).trans ?_
    have h := congrArg₂ (fun x y => Morita.barPairing x y)
      (congrArg₂ (fun x y => x ◁ y) (upper_eq_point e w) (marked_eq_trace e w)) (lower_eq_point e w)
    exact h

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.Cutting
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option maxRecDepth 8192

open Skein.SeparatingCut Skein.RelativeFilling Skein.RelativeFilling.Presentation
  Skein.RelativeFilling.FreeModule Skein.Retiming
open MarkedCylinder (orientation preservesIdentity grading markedBand cylinder)
open CylinderOperators

open WesternCollar

variable {I : Type} {A : Morita.IndexedCategory I} {obj : PhasedLink closedStage → I}
variable {b : BoundaryCycles A obj} {n : Morita.PointedRightModule A (obj emptyDecoration)}
  {k : Morita.PointedLeftModule A (obj emptyDecoration)}
variable (e : EasternCycles b n) (w : WesternCycles b k)

local notation "TB" => evaluationTable e w

private theorem word {R U : Type} [Monoid R] [Monoid U] {L : Type}
    (xs : List L) (ne : xs ≠ []) (f : L → R) (g : L → U)
    (φ : R → U) (mul : ∀ a b, φ (a*b) = φ a * φ b)
    (p : ∀ i, φ (f i) = g i) :
    φ (OrderedProduct.word xs f) = OrderedProduct.word xs g := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simpa only [OrderedProduct.word_singleton] using p x
    | cons => rw [OrderedProduct.word_cons,OrderedProduct.word_cons _ _ g,mul,ih (by simp),p]

open Incidence
local notation "SC" => Action.insertionSystem orientation preservesIdentity (TB)
local notation "CY" => Action.endComplex orientation preservesIdentity (TB)

private abbrev mapEnd (x : (Action.algebra orientation preservesIdentity (TB)).DegreeZero) :
    Morita.CohomologyEnd A (obj emptyDecoration) :=
  (CY).includeDegree 0 x

private lemma mapEnd_mul (x y) : mapEnd e w (x*y) = mapEnd e w x * mapEnd e w y :=
  EndAlgebra.includeDegreeZero_mul (V := Action.category orientation preservesIdentity (TB))
    (v := Action.emptyObj orientation preservesIdentity (TB)) x y

private lemma mapEnd_trace (a : SeamTori.TorusFactor) :
    mapEnd e w (Action.insertionClass orientation preservesIdentity (TB) a) =
      (b.traceClass a).toEnd :=
  (Action.insertionClass_eq_eval orientation preservesIdentity (TB) markedBand a Action.quarter
    (by change (0:ℝ) < 1/4 ∧ (1:ℝ)/4 < 1/2; norm_num)).symm.trans
      (evaluate_trace e w a)

private lemma mapEnd_seamProduct : mapEnd e w (SC).seamProduct = b.traces.seamProduct :=
  word seams (by decide) (SC).seam (fun j => (b.traces.seam j).toEnd) (mapEnd e w) (mapEnd_mul e w)
    (fun j => mapEnd_trace e w (.seam j))

private lemma mapEnd_slotProduct : mapEnd e w (SC).slotProduct = b.traces.slotProduct :=
  word slots (by decide) (SC).slot (fun j => (b.traces.slot j).toEnd) (mapEnd e w) (mapEnd_mul e w)
    (fun j => mapEnd_trace e w (.slot j))

include e w in
theorem trace_relations : b.traces.EastRelation n ∧ b.traces.WestRelation k := by
  have h := Action.vacuum_volume_eq orientation preservesIdentity (TB)
  erw [Action.right_action orientation preservesIdentity (TB),
      Action.right_action orientation preservesIdentity (TB),
      Action.left_action orientation preservesIdentity (TB), Action.left_action orientation preservesIdentity (TB)] at h
  let v : n.bimodule.cohomology () (obj emptyDecoration) :=
    (Action.rightModule orientation preservesIdentity (TB)).includeDegree 0 (Action.rightVacuum orientation preservesIdentity (TB))
  let u : k.bimodule.cohomology (obj emptyDecoration) () :=
    (Action.leftModule orientation preservesIdentity (TB)).includeDegree 0 (Action.leftVacuum orientation preservesIdentity (TB))
  have p : v = n.point :=
    (Action.rightVacuum_eq orientation preservesIdentity (TB) Fixed.late).trans (upper_eq_point e w)
  have q : u = k.point :=
    (Action.leftVacuum_eq orientation preservesIdentity (TB) Fixed.late).trans (lower_eq_point e w)
  unfold Traces.EastRelation Traces.WestRelation
  rw [← p, ← q, ← mapEnd_seamProduct e w, ← mapEnd_slotProduct e w]
  exact h

end Detection.Cutting

end

end OAI.Geometry.ExoticSphere
