import OAI.Geometry.Skein.SpatialAlgebra.ActionOnObjects
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair
import OAI.Geometry.Skein.VacuumPlacement.Categories
import OAI.Geometry.Skein.VacuumPlacement.Operations

/-!
The spatial action on simultaneous placements induces the vacuum action for any finite chamber
family.
-/

namespace OAI.Geometry.Skein.VacuumPlacement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.BigradedDG.Morita.Pointed EnhancedSewing SpatialAlgebra
open scoped OAI.CategoryTheory.BigradedDG.Morita
  ExoticSphere.Holonomy PhasedTangle OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory
open Placement

variable {h : PhaseMode} {X Y : ChamberFamily} {P Q : Topology.Prism}

namespace Placement

open FramedFamily Cylinder

lemma Isotopic.curve {p q : Placement X Y} (s : p.Isotopic q) :
    ∃ f : Topology.Prism.interval → Placement X Y, PP f ∧ f 0 = p ∧ f 1 = q := by
  obtain ⟨f, h0, h1, k⟩ := s
  refine ⟨fun t => f t.val, ?_, h0, h1⟩
  intro i
  obtain ⟨j, e, w, m⟩ := k i
  refine ⟨j, fun t => e t.val, fun _ => w _, ?_⟩
  have g : PlacementFamily (vec ℝ) Set.univ e :=
    fun z _ => (smoothAt_of_global (A := (vec ℝ).prod (X.interior i).toOpenManifold)
      (B := (Y.interior j).toOpenManifold) m z).smoothGermWithin
  exact plotFilter_iff.mpr (.of_forall (fun _ _ a =>
    g.reparam ⟨fun _ _ => trivial, a.smooth⟩))

end Placement

namespace Realization

abbrev mark (B : OAI.CategoryTheory.DG.MarkedDG) (b : B.Obj) : PointedCategory := atObject B.dg b

variable (A : SpatialAlgebra.Algebra (allSignatures h))

abbrev familyObjectP (P : Topology.Prism) (X : ChamberFamily) : PointedCategory :=
  mark _ (canonical A P X)

abbrev familyObject (X : ChamberFamily) := familyObjectP A Topology.Prism.unit X

def mapFamilyP {f : P → Placement X Y} (a : PP f) :
    PointedFunctor (familyObjectP A P X) (familyObjectP A P Y) :=
  .marked _ _ (comparisonP A a) (canonical_comparisonP A a)

abbrev mapFamily (p : Placement X Y) : PointedFunctor (familyObject A X) (familyObject A Y) :=
  mapFamilyP A (pp_const Topology.Prism.unit p)

def restrictionMap (X : ChamberFamily) (r : Q ⟶ P) :
    PointedFunctor (familyObjectP A P X) (familyObjectP A Q X) :=
  .marked _ _ (pull A X r) (canonical_pull A r)

def divide (X Y : ChamberFamily) :
    PointedFunctor (familyObject A (X.pair Y)) ((familyObject A X).tensor (familyObject A Y)) :=
  .marked _ _ (cut A X Y).hom (canonical_cut A X Y)

def zero : PointedFunctor (familyObject A .none) atObjectUnit :=
  .marked _ _ (unitIso A).hom (canonical_void A)

lemma realizesFamilyComparison {f : P → Placement X Y} (a : PP f) :
    (mapFamilyP A a).Presents (comparisonP A a) :=
  ⟨canonical_comparisonP A a, rfl⟩

lemma realizesComparison (p : Placement X Y) : (mapFamily A p).Presents (comparison A p) :=
  realizesFamilyComparison ..

lemma realizesRestriction (X : ChamberFamily) (r : Q ⟶ P) :
    (restrictionMap A X r).Presents (pull A X r) :=
  ⟨canonical_pull A r, rfl⟩

lemma divide_realizes_cut (X Y : ChamberFamily) : (divide A X Y).Presents (cut A X Y).hom :=
  ⟨canonical_cut A X Y, rfl⟩

lemma realizesUnit : (zero A).Presents (unitIso A).hom := ⟨canonical_void A, rfl⟩

variable {F : GlobalDiagram h}

lemma step_eq_at (s : IsLocal F) (X : ChamberFamily) (t t' : P) :
    restrictionMap s.algebra X (Topology.Prism.const Topology.Prism.unit t) =
      restrictionMap s.algebra X (Topology.Prism.const Topology.Prism.unit t') := by
  let r := Topology.Prism.const P Topology.Prism.unit.point
  apply ((realizesRestriction s.algebra X r).iso (dk_pull s X r)).morita.precancel
  apply ((realizesRestriction ..).compose (realizesRestriction ..)).eq
    ((realizesRestriction ..).compose (realizesRestriction ..))
  erw [← pull_comp, ← pull_comp]
  rfl

lemma mapFamily_at {f : P → Placement X Y} (a : PP f) (t : P) :
    mapFamilyP A a ≫ᵥ restrictionMap A Y (Topology.Prism.const Topology.Prism.unit t) =
      restrictionMap A X (Topology.Prism.const Topology.Prism.unit t) ≫ᵥ mapFamily A (f t) :=
  ((realizesFamilyComparison A a).compose (realizesRestriction ..)).eq
    ((realizesRestriction ..).compose (realizesComparison ..)) (comparison_at A a t)

lemma mapFamily_along (s : IsLocal F) {f : P → Placement X Y} (a : PP f) (t t' : P) :
    mapFamily s.algebra (f t) = mapFamily s.algebra (f t') := by
  let r := Topology.Prism.const Topology.Prism.unit t
  apply ((realizesRestriction s.algebra X r).iso (dk_pull s X r)).morita.precancel
  rw [← mapFamily_at s.algebra a t, step_eq_at s X t t', step_eq_at s Y t t', mapFamily_at]

lemma mapFamily_isotopic (s : IsLocal F) {p q : Placement X Y} (k : p.Isotopic q) :
    mapFamily s.algebra p = mapFamily s.algebra q := by
  obtain ⟨_, a, rfl, rfl⟩ := k.curve
  exact mapFamily_along s a _ _

end Realization

namespace Realization

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)

variable {S : PhasePair} (R : S.Reflection) (h : PhaseMode)
variable (M N K : Manifold.Collars.CollaredPiece 2)

open ExoticSphere.Holonomy (plainColor vacuumLabel)

def identify :
    (componentData R.diskAction h M).marked ≅ (S.isLocal h).algebra.cat
      (plainColor h Topology.Prism.unit M) :=
  asIso (strict (enterPhasedFiber (S.globalDiagram _) _)) ≪≫ asIso
    (strict (toVertexFiber (S.globalDiagram _) _))

lemma identify_hom : (identify R h M).hom =
    strict (enterPhasedFiber (S.globalDiagram _) (nil h M)) ≫
      strict (toVertexFiber (S.globalDiagram _) _) :=
  rfl

lemma identify_emptyColor :
    (identify R h M).inv.obj (vacuumLabel h Topology.Prism.unit M) = emptyTangle := by
  exact congrArg (fun f => f.obj emptyTangle) (identify R h M).hom_inv_id

def identifyCut :
    realization (S.isLocal h).algebra (.one M) ≅ (componentData R.diskAction h M).marked :=
  singleComponent _ _ ≪≫ (identify R h M).symm

lemma identifyCut_canonical :
    (identifyCut R h M).hom.obj (canonical _ _ _) = emptyTangle :=
  (congrArg (identify R h M).inv.obj (canonical_singleComponent _ M)).trans
    (identify_emptyColor R h M)

def singletonMap :
    PointedFunctor (familyObject (S.isLocal h).algebra (.one M)) (componentData R.diskAction h M) :=
  .marked _ _ _ (identifyCut_canonical R h M)

lemma realizesSingleton :
    (singletonMap R h M).Presents (identifyCut R h M).hom :=
  ⟨identifyCut_canonical R h M, rfl⟩

lemma identify_uno (u : UnaryOp (nil h M) (nil h N)) :
    (R.diskAction.one u).markedMap ≫ (identify R h N).hom =
      (identify R h M).hom ≫ (S.isLocal h).algebra.unary
        (vertexUnary (PhasedTangle.phasedUnary u)) := by
  erw [R.diskAction_unary_markedMap, identify_hom, identify_hom, (S.isLocal h).unary]
  erw [← strict_comp, ← strict_comp, ← strict_comp, ← strict_comp,
    ← Category.assoc, phasedUnary_enter, Category.assoc, push_enter]

lemma identify_two (u : BinaryOp (nil h M) (nil h N) (nil h K)) :
    (R.diskAction.binaryOp u).markedMap ≫ (identify R h K).hom =
      ((identify R h M).hom ⊗ₘ (identify R h N).hom) ≫
        (S.isLocal h).algebra.binaryAction (binaryAtVertex (PhasedTangle.phasedBinary u)) := by
  erw [R.diskAction_binary_markedMap, identify_hom, identify_hom, identify_hom, (S.isLocal h).binaryAction]
  erw [(S.isLocal h).phasedBinary_enter_assoc, (S.isLocal h).pair_enter,
    ← Category.assoc, tensorHom_comp_tensorHom]
  rfl

lemma identifyCut_cancel :
    (identifyCut R h M).hom ≫ (identify R h M).hom =
      (singleComponent (S.isLocal h).algebra M).hom :=
  by simp [identifyCut]

lemma identify_one_eq (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    comparison (S.isLocal h).algebra (.one M N p) ≫ (identifyCut R h N).hom =
      (identifyCut R h M).hom ≫
        (R.diskAction.one (PhasedTangle.emptyInsertions.one h M N p)).markedMap := by
  apply (cancel_mono (identify R h N).hom).mp
  erw [Category.assoc, identifyCut_cancel, Realization.comparison_one,
    Category.assoc (identifyCut R h M).hom, identify_uno,
    ← Category.assoc (identifyCut R h M).hom, identifyCut_cancel]

lemma identify_two_eq (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    comparison (S.isLocal h).algebra (.two M N K p) ≫ (identifyCut R h K).hom =
      (cut (S.isLocal h).algebra (.one M) (.one N)).hom ≫
        ((identifyCut R h M).hom ⊗ₘ (identifyCut R h N).hom) ≫
        (R.diskAction.binaryOp (PhasedTangle.emptyInsertions.binaryOp h M N K p)).markedMap := by
  apply (cancel_mono (identify R h K).hom).mp
  erw [Category.assoc, identifyCut_cancel, comparison_two,
    Category.assoc _ _ (identify R h K).hom,
    Category.assoc _ _ (identify R h K).hom,
    identify_two,
    tensorHom_comp_tensorHom_assoc (identifyCut R h M).hom,
    identifyCut_cancel, identifyCut_cancel]

lemma realizesUnary (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (unaryMap R.diskAction h M N p).Presents (R.diskAction.one
        (PhasedTangle.emptyInsertions.one h M N p)).markedMap :=
  ⟨R.diskAction.emptyBoundaryOps.unary_empty .., PointedFunctor.marked_arrow _ _⟩

lemma realizesBinary (p : TangleCategory.SplitPlace M.inside N.inside K.inside) :
    (binaryMap R.diskAction h M N K p).Presents (R.diskAction.binaryOp
        (PhasedTangle.emptyInsertions.binaryOp h M N K p)).markedMap :=
  ⟨R.diskAction.emptyBoundaryOps.binary_empty .., PointedFunctor.marked_arrow _ _⟩

end Realization

open Realization

variable {S : PhasePair} (R : S.Reflection) (k : S.Covered) (h : PhaseMode)

def familyAction : FamilyAction R.diskAction h where
  familyObject := familyObject (S.isLocal h).algebra
  mapFamily := mapFamily (S.isLocal h).algebra
  cut := divide (S.isLocal h).algebra
  nil := Realization.zero (S.isLocal h).algebra
  singleComponent := singletonMap R h
  isoCut X Y := (divide_realizes_cut _ X Y).iso (OAI.CategoryTheory.DG.MarkedDG.dk_of_iso (Realization.cut _ X Y).hom)
  isoNil := (realizesUnit _).iso (OAI.CategoryTheory.DG.MarkedDG.dk_of_iso (unitIso _).hom)
  isoSingleComponent M := (realizesSingleton R h M).iso (OAI.CategoryTheory.DG.MarkedDG.dk_of_iso (identifyCut R h M).hom)
  surjective _ hp := (realizesComparison ..).iso (surjective (S.isLocal h) (k h) hp)
  isotopic _ _ := mapFamily_isotopic (S.isLocal h)
  ident X := (realizesComparison ..).eq (PointedFunctor.Presents.id _) (comparison_id _ X)
  seq p q := (realizesComparison ..).eq ((realizesComparison ..).compose (realizesComparison ..)) (comparison_seq _ p q)
  pair p q :=
    ((realizesComparison ..).compose (divide_realizes_cut ..)).eq ((divide_realizes_cut ..).compose ((realizesComparison ..).tensor (realizesComparison ..)))
      (comparison_pair _ p q)
  ru X :=
    ((realizesComparison ..).compose ((divide_realizes_cut ..).compose ((PointedFunctor.Presents.id _).tensor (realizesUnit _)))).eq
      (PointedFunctor.presents_runit _) (comparison_ru _ X)
  lu X :=
    ((realizesComparison ..).compose ((divide_realizes_cut ..).compose ((realizesUnit _).tensor (PointedFunctor.Presents.id _)))).eq
      (PointedFunctor.presents_lunit _) (comparison_lu _ X)
  braid X Y :=
    ((realizesComparison ..).compose (divide_realizes_cut ..)).eq ((divide_realizes_cut ..).compose (PointedFunctor.presents_braid ..))
      (comparison_braid _ X Y)
  twist X Y Z :=
    ((realizesComparison ..).compose ((divide_realizes_cut ..).compose ((PointedFunctor.Presents.id _).tensor (divide_realizes_cut ..)))).eq
      ((divide_realizes_cut ..).compose (((divide_realizes_cut ..).tensor (PointedFunctor.Presents.id _)).compose (PointedFunctor.presents_rassociate ..)))
      (comparison_assoc _ X Y Z)
  one M N p :=
    ((realizesComparison ..).compose (realizesSingleton ..)).eq
      ((realizesSingleton ..).compose (realizesUnary ..)) (identify_one_eq R h M N p)
  two M N K p :=
    ((realizesComparison ..).compose (realizesSingleton ..)).eq
      ((divide_realizes_cut ..).compose (((realizesSingleton ..).tensor (realizesSingleton ..)).compose (realizesBinary ..)))
      (identify_two_eq R h M N K p)

def vacuumAction : CategoryAction R.diskAction h := (familyAction R k h).categoryAction

end

end OAI.Geometry.Skein.VacuumPlacement
