import OAI.Geometry.Skein.Cylinder.Generation
import OAI.Geometry.Skein.SpatialAlgebra.BinaryArrow

/-!
Two tagged inputs form a binary context whose projections recover the vertical composition
operation.
-/

/-! The stage note of a finite binary stack, as the boolean chord with the two slot variables. -/

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG

namespace SplitIndices
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.CylinderReparam

variable {h : PhaseMode} {P : Topology.Prism} {Y : Geometry.Manifold.Collars.OrientedManifold 2}

variable (a b : BoundaryPrism h Y P)

def boundary (i : Bool) : BoundaryPrism h Y P where
  get p := Geometry.Skein.Cylinder.both (a.get p) (b.get p) i
  piecewiseSmooth := by cases i; exact a.piecewiseSmooth; exact b.piecewiseSmooth

abbrev colors (i : Bool) := (boundary a b i).color

abbrev levels (P : Topology.Prism) (g : OrderedPair) (i : Bool) :=
  Geometry.Skein.CouponArray.PlacementFamily.stationary P (Geometry.Skein.Cylinder.both g.l g.r i)

variable {a b} in
lemma bow (e : a.tgt = b.src) (g : OrderedPair) :
    StackFamily (boundary a b) (a.seq b e) [false, true] (levels P g) :=
  ⟨by decide, by decide,
   by simp only [List.pairwise_cons]; simp; exact fun _ => g.le,
   ⟨rfl, e, rfl⟩⟩

def projections : ∀ i, Composition .spaced (couple a b) (boundary a b i)
  | false => Composition.var (couple a b) 0
  | true => Composition.var (couple a b) 1

def pairIndex : Bool → Fin 2
  | false => 0
  | true => 1

lemma used_projections (i) : (projections a b i).used = {pairIndex i} := by
    cases i <;> exact Composition.used_var ..

lemma pairIndex_inj : Function.Injective pairIndex := by
  rintro (_ | _) (_ | _) <;> simp [pairIndex]

lemma projections_separate : DisjointSupports (fun i => (projections a b i).used) := by
  simp only [DisjointSupports, used_projections, Set.mem_singleton_iff]
  exact fun _ _ _ h k => pairIndex_inj (h.symm.trans k)

abbrev finPair (i : Fin 2) := (couple a b i).color

abbrev projectionTerm (i : Bool) :
    Geometry.Skein.SpatialAlgebra.Operation (finPair a b) (colors a b i) :=
  (projections a b i).operation

lemma used_projectionTerm (i : Bool) : (projectionTerm a b i).used = {pairIndex i} :=
  used_projections ..

lemma projectionTerm_l : projectionTerm a b false = Operation.var (finPair a b) 0 :=
  Composition.operation_var ..

lemma projectionTerm_r : projectionTerm a b true = Operation.var (finPair a b) 1 :=
  Composition.operation_var ..

variable {a b} (e : a.tgt = b.src) (g : OrderedPair)

abbrev binaryOperation :
    Geometry.Skein.SpatialAlgebra.OperationFamily (colors a b) (a.seq b e).color :=
  (bow e g).operationFamily

lemma substitute_projections :
    (bow e g).term.sub (projections a b) (projections_separate a b) =
      (StackFamily.join e g).term := by
  refine OAI.Geometry.Skein.Cylinder.Composition.ext ?_ ?_
  · change InputRect.sub _ (fun i => (projections a b i).tiles) = _
    rw [show (fun i => (projections a b i).tiles) = (fun i => [InputRect.arg _ (pairIndex i)]) from
      funext (fun i => by cases i <;> rfl)]
    exact InputRect.sub_pre (X := fun _ => Y) pairIndex _
  · change 0 + InputRect.sumLogs _ (fun i => (projections a b i).phaseLog) = 0
    rw [show (fun i => (projections a b i).phaseLog) = (fun _ => 0) from
      funext (fun i => by cases i <;> rfl),InputRect.sumLogs_zero,zero_add]

lemma pairedOperation : (StackFamily.join e g).term.operation =
    (binaryOperation e g).total.sub (projectionTerm a b) (projections_separate a b) := by
  rw [← substitute_projections, Composition.operation_sub, StackFamily.operation]

end SplitIndices

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation

namespace OAI.CategoryTheory.BigradedDG.MarkedRepresentation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory DG
namespace SplitIndices
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle OAI.Geometry.Skein.Cylinder
  OAI.Geometry.Skein.SpatialAlgebra OAI.Geometry.Skein.CylinderReparam
open OAI.Geometry.Skein.SpatialAlgebra.Index hiding colors

variable {h : PhaseMode} {P : Topology.Prism} {Y : Geometry.Manifold.Collars.OrientedManifold 2}
  (a b : BoundaryPrism h Y P)

abbrev binaryContext : Index (allSignatures h) := atCell ⟨2, finPair a b⟩

abbrev projectionTerms (i : Fin 2) := projectionTerm a b (i == 1)

lemma used_projectionTerms (i : Fin 2) : (projectionTerms a b i).used = {i} :=
  (used_projectionTerm a b _).trans (congrArg _ (by fin_cases i <;> rfl))

lemma separated : DisjointUses (projectionTerms a b) := by
  intro i j k h g
  rw [used_projectionTerms, Set.mem_singleton_iff] at h g
  exact h.symm.trans g

def pairMap : binaryContext a b ⟶ binaryArrow (SplitIndices.colors a b) :=
  event (𝟙 P) _ (separated a b)

lemma active_pairMap : Active (pairMap a b) :=
  (Index.active_iff _).mpr fun i =>
    ⟨i, (used_projectionTerms a b i).symm ▸ Set.mem_singleton i⟩

lemma pairMap_l :
    pairMap a b ≫ BinaryArrow.lhs (SplitIndices.colors a b) =
      projectComponent (binaryContext a b) (0 : Fin 2) :=
  Index.ext rfl fun _ =>
    (Operation.var_sub (0 : Fin 2) _ (separated a b)).trans (projectionTerm_l a b)

lemma pairMap_r :
    pairMap a b ≫ BinaryArrow.rhs (SplitIndices.colors a b) =
      projectComponent (binaryContext a b) (1 : Fin 2) :=
  Index.ext rfl fun _ =>
    (Operation.var_sub (1 : Fin 2) _ (separated a b)).trans (projectionTerm_r a b)

section

variable {ι κ μ : Type} [Finite ι] [Finite κ]
  {c : Color (allSignatures h) P} {x : ι → Color (allSignatures h) P}
  {y : κ → Color (allSignatures h) P} {z : μ → Color (allSignatures h) P}

private lemma collapse (m : Geometry.Skein.SpatialAlgebra.Operation x c)
    {i : ∀ a, Geometry.Skein.SpatialAlgebra.Operation y (x a)} (ai : DisjointUses i)
    {j : ∀ b, Geometry.Skein.SpatialAlgebra.Operation z (y b)} (aj : DisjointUses j)
    {k : ∀ a, Geometry.Skein.SpatialAlgebra.Operation z (x a)} (ak : DisjointUses k)
    (h : ∀ a, (i a).sub j aj = k a) :
    (m.sub i ai).sub j aj = m.sub k ak := by
  cases funext h
  exact m.sub_sub i ai j aj ak

end

variable {a b}

lemma verticalComposition (e : a.tgt = b.src) (g : OrderedPair) :
    (BinaryArrow.binaryOp (binaryOperation e g)).sub _ (separated a b) =
      (StackFamily.join e g).term.operation := by
  rw [pairedOperation]
  refine collapse _ _ _ _ ?_
  rintro (_|_)
  · exact Operation.var_sub (0 : Fin 2) _ (separated a b)
  · exact Operation.var_sub (1 : Fin 2) _ (separated a b)

end SplitIndices

end

end OAI.CategoryTheory.BigradedDG.MarkedRepresentation
