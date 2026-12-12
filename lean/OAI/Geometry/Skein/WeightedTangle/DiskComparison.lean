import OAI.Geometry.ExoticSphere.Disk.DiskComparison
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair
import OAI.Geometry.Skein.WeightedTangle.DiskEquivalence
import OAI.Geometry.Skein.WeightedTangle.EnhancedComparison

/-!
The ordinary theory on unweighted disks admits an equivalence comparing its unary and binary
operations with those of the weighted theory.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {F : GlobalDiagram .bare}

section
variable {h : EnhancedSewing.PhaseMode} {s : P → Background h M}

def stageColor (hs : BackgroundPlot s) : Color (allSignatures h) P where
  i := M
  signature := s
  allowed _ := trivial
  pp := hs

end

section
variable {a : Color (allSignatures .bare) P}

def stepMap {x y : ObjectFamily a} (p : P) :
    Morita.CohomologyMap ((fiber F a).homComplex x y) ((actual F (a.signature p)).homComplex
        (x.get p) (y.get p)) :=
  Morita.CohomologyMap.ofMap ((sample F a p).map x y)

lemma stepMap_bij (w : IsLocal F) (x y : ObjectFamily a) (p : P) :
    Bijective (stepMap (F := F) (x := x) (y := y) p) :=
  (quasi_iff_total _).mp ((w.sample _ _).1 _ _)

def stepMove (w : IsLocal F) (x y : ObjectFamily a) (p q : P) :
    Morita.CohomologyMap ((actual F (a.signature p)).homComplex (x.get p) (y.get p))
      ((actual F (a.signature q)).homComplex (x.get q) (y.get q)) :=
  (stepMap q).comp ((stepMap p).inv (stepMap_bij w x y p))

lemma stepMove_apply (w : IsLocal F) {x y : ObjectFamily a} (p q : P)
    (u : (fiber F a).cohomHom x y) :
    stepMove w x y p q (stepMap p u) = stepMap q u :=
  congrArg (stepMap q) ((stepMap p).inv_apply (stepMap_bij w x y p) u)

end

def bareTheory (w : IsLocal F) : BareTheory where
  dg := actual F
  unary f := fieldGraph (push F f)
  binary f := toArrowWithObjects (w.pair f) _ (fun _ => w.pair_obj ..)
  move a b := stepMove (a := stageColor a.background) w ⟨_, a⟩ ⟨_, b⟩

lemma bareTheory_one (w : IsLocal F) {s : WeightedTangle.Boundary M} {t : WeightedTangle.Boundary N}
    (p : PhasedTangle.Unary t s) :
    ((bareTheory w).unary p).markedMap = CategoryTheory.DG.MarkedDG.strict (push F p) := rfl

lemma bareTheory_two (w : IsLocal F) {L : Bool → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Boundary M} {t : ∀ i, WeightedTangle.Boundary (L i)}
    (p : Insertion t s) : ((bareTheory w).binary p).markedMap = w.pair p :=
  toArrowWithObjects_named (w.pair p) (fun xy => p.insert (both xy.1 xy.2)) (fun _ => w.pair_obj ..)

lemma bareTheory_move (w : IsLocal F) {a : Color (allSignatures .bare) P}
    {x y : ObjectFamily a} (p q : P) (u : (fiber F a).cohomHom x y) :
    (bareTheory w).move x.pp y.pp p q (stepMap p u) = stepMap q u :=
  stepMove_apply w p q u

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra

def forgetEnhancement (S : PhasePair) :
    EnhancedComparison.ForgetfulTheory (bareTheory (S.isLocal .bare)) where
  dg := S.on
  map {_ s x y} := CategoryTheory.BigradedDG.Morita.CohomologyMap.ofMap ((S.forgetPhaseBackground s).map x y)

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing SignedDisk TangleCategory PhasedTangle Skein
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory (Equivalent Bifunctor MoritaEquivalence)
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology
local infixr:78 " ≫ₛ " => fun F G => Morita.BundledCategory.QuasiFunctor.after G F

variable {K : BallOperations} {T : TangleOperations} {S : Sector}
    {V : TangleAction K T S} {A : OrdinaryTheory}
    {p q r s i j : OrderedConfig}

open SpatialAlgebra
open DiskComparison
namespace DiskComparison

variable {F : GlobalDiagram .bare} {g : IsLocal F}
    (x : DenseEmbedding (bareTheory g) A) (y : ExoticSphere.Disk.Matching.DiskComparison V g.places)

abbrev sourceCategory (F : GlobalDiagram .bare) (p q : OrderedConfig) :=
  (bareFiber F (BoundarySite p q)).bundled

abbrev raw (g : IsLocal F) (p q : OrderedConfig) :=
  ((bareTheory g).dg (BoundaryData p q)).bundled

abbrev forget (g : IsLocal F) (p q : OrderedConfig) :
    sourceCategory F p q ⥤ₕ raw g p q :=
  ⟨_, fieldGraph (enterBareFiber F (BoundarySite p q))⟩

abbrev embedding (h : HasTangle p q) :
    raw g p q ⥤ₕ targetCategory A h :=
  ⟨_, x.enter _ h⟩

abbrev left (h : HasTangle p q) : sourceCategory F p q ⥤ₕ targetCategory A h :=
  forget g p q ≫ₛ embedding x h

abbrev right (p q : OrderedConfig) : sourceCategory F p q ⥤ₕ S.field p q :=
  ⟨_, y.embed p q⟩

theorem closedPath (p q : OrderedConfig) : MoritaEquivalence (right y p q) :=
  ⟨y.fullyFaithful _ _, V.gen _ _⟩

abbrev comparison (h : HasTangle p q) : S.field p q ⥤ₕ targetCategory A h :=
  ((closedPath y p q).extend (left x h) (A.complete _)).lift

theorem liftingAxioms (h : HasTangle p q) :
    Equivalent (left x h) (right y p q ≫ₛ comparison x y h) :=
  ⟨((closedPath y p q).extend (left x h) (A.complete _)).comparison⟩

theorem actual (a : DiskTangle p q) :
    (targetCategory A (Ok a)).Isomorphic ((comparison x y (Ok a)).obj (V.obj a))
      (A.interpretation.eval (tangleTerm A a)) :=
  (liftingAxioms x y (Ok a)).symm.isomorphic a

theorem comparison_closedPath (h : HasTangle p q) : MoritaEquivalence (comparison x y h) where
  fullyFaithful := (closedPath y p q).extend_fullyFaithful (liftingAxioms x y h)
    ((fieldGraph_ff (enterBareFiber F (BoundarySite p q))).compose (x.ff _ h))
  generates := by
    rw [OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.generates_iff]
    intro z
    refine ((x.gen _ h).builtFrom z).bind ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := (bareAct_bijective _).surjective i
    obtain ⟨e⟩ := DiskComparison.actual x y a
    exact .split e.inv e.val e.inverse_laws.1 (.of ⟨_, rfl⟩)

abbrev rawDuo (g : IsLocal F) (d : DiskComparison.BinaryPlacement p q r s i j) :
    Bifunctor (raw g p q) (raw g r s) (raw g i j) :=
  ⟨_, (bareTheory g).binary (ordinaryBinary d)⟩

abbrev sourceCategoryDuo (g : IsLocal F) (d : DiskComparison.BinaryPlacement p q r s i j) :
    Bifunctor (sourceCategory F p q) (sourceCategory F r s) (sourceCategory F i j) :=
  ⟨_, g.places.binaryOp d⟩

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG in
theorem forget_duo (g : IsLocal F) (d : DiskComparison.BinaryPlacement p q r s i j) :
    Equivalent (sourceCategoryDuo g d ≫ₛ forget g i j)
      ((forget g p q).tensor (forget g r s) ≫ₛ rawDuo g d) := by
  have h :
      ((g.places.binaryOp d).compose (forget g i j).underlying).markedMap =
      (((forget g p q).underlying.tensor (forget g r s).underlying).compose
        ((bareTheory g).binary (ordinaryBinary d))).markedMap := by
    rw [marked_comp, marked_comp, marked_box,
      g.places_two, bareTheory_two]
    exact g.bareBinary_enter d
  exact ⟨(marked_eq.mp h).some.eqv⟩

theorem left_duo (l : HasTangle p q) (r' : HasTangle r s) (t : HasTangle i j)
    (d : DiskComparison.BinaryPlacement p q r s i j) :
    Equivalent (sourceCategoryDuo g d ≫ₛ left x t)
      ((left x l).tensor (left x r') ≫ₛ couple A l r' t d) := by
  have h : Equivalent (rawDuo g d ≫ₛ embedding x t)
      ((embedding x l).tensor (embedding x r') ≫ₛ couple A l r' t d) :=
    x.binary _ boundaryDataNondegenerateInputs (pairOk l r') t
  unfold left
  apply (Equivalent.assoc ..).symm.trans
  apply ((forget_duo g d).post (embedding x t)).trans
  apply (Equivalent.assoc ..).trans
  apply (h.pre _).trans
  exact (Equivalent.assoc ..).symm.trans ((Equivalent.sequence_tensor ..).post _)

theorem right_duo (m : Composition V.juxtaposition p q r s i j) :
    Equivalent (sourceCategoryDuo g m.actual ≫ₛ right y i j)
      ((right y p q).tensor (right y r s) ≫ₛ OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.toQuasiFunctor (m.functor S)) :=
  ⟨(y.respectsLayout m).eqv.symm⟩

end DiskComparison

variable {F : GlobalDiagram .bare} {g : IsLocal F}

def diskEquivalence (x : DenseEmbedding (bareTheory g) A)
    (y : ExoticSphere.Disk.Matching.DiskComparison V g.places) :
    DiskEquivalence V A where
  comparison := comparison x y
  closedPath := comparison_closedPath x y
  actual := DiskComparison.actual x y
  layout m l r' t :=
    ((closedPath y _ _).tensor (closedPath y _ _)).extend_square
      ((liftingAxioms x y l).tensor_square (liftingAxioms x y r')) (liftingAxioms x y t)
      (right_duo y m)
      (left_duo x l r' t m.actual)

end

end OAI.Geometry.Skein.WeightedTangle
