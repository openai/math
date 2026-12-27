module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Chart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Homology.Functor


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

/-- Formal complex of twists indexed by ι (for use with finite ι). -/
structure Formal (ι T : Type*) [Preorder ι] [Preorder T] where
  cell : Cell ι
  weight : ι → T
  mono : Monotone weight

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type u} [Category.{v} C]

namespace Formal

variable {ι : Type w} [Preorder ι] (F : Formal ι T)

/-- Weights translated by the input twist. -/
def shifts : T ⥤ (ι ⥤ T) where
  obj t := (show Monotone (fun i => t + F.weight i) from
    fun _ _ h => add_le_add_right (F.mono h) t).functor
  map f := { app := fun i => homOfLE (add_le_add_left f.le _) }

open Functor

/-- Diagram pulled back by translated weights. -/
def corners : (T ⥤ C) ⥤ (T ⥤ ι ⥤ C) :=
  whiskeringRight ι T C ⋙ (whiskeringLeft _ _ _).obj F.shifts

variable [Finite ι] [Preadditive C] [HasFiniteBiproducts C]

/-- Evaluation by translations (input objects). -/
def cochain : (T ⥤ C) ⥤ ChDiagram T C :=
  F.corners ⋙ (whiskeringRight _ _ _).obj F.cell.cochainFunctor

/-- Evaluation by translations (input complexes). -/
def act : ChDiagram T C ⥤ ChDiagram T C :=
  F.corners ⋙ (whiskeringRight _ _ _).obj F.cell.totalFunctor

end Formal

/-- Formal slot, with negative cellular degrees (signs count earlier indices). -/
def slotFormal (ps : List (Cut T)) : Formal (Finset (Fin ps.length))ᵒᵈ T where
  cell := (cubeLess _).dual
  weight s := -(∑ i ∈ OrderDual.ofDual s, (ps.get i).1)
  mono := by
    intro s t h
    apply neg_le_neg_iff.mpr
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (ps.get i).2)

variable [Preadditive C] [HasFiniteBiproducts C]

def slot (ps : List (Cut T)) : ChDiagram T C ⥤ ChDiagram T C :=
  (slotFormal ps).act

/-- Slot with input objects instead of complexes. -/
def slotObj (ps : List (Cut T)) : (T ⥤ C) ⥤ ChDiagram T C :=
  (slotFormal ps).cochain

noncomputable def Patch.toFinset (p : Patch) : Finset Bool := (Set.toFinite p.1).toFinset

@[simp] lemma Patch.mem_toFinset (p : Patch) (b : Bool) : b ∈ p.toFinset ↔ b ∈ p.1 := by
  simp [Patch.toFinset]

lemma Patch.toFinset_mono : Monotone Patch.toFinset := by
  intro p q hp b hb
  exact (q.mem_toFinset b).mpr (hp ((p.mem_toFinset b).mp hb))

/-- Formal finite Čech procedure; the input cuts are left (false) and right (true)
increments on each axis. -/
def finiteCechFormal {I : Type*} [Fintype I] [LinearOrder I]
    (P : I → Bool → Cut T) : Formal (Chart I) T where
  cell := cech I
  weight c := ∑ i, ∑ b ∈ (c i).toFinset, (P i b).1
  mono := by
    intro c d h
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Patch.toFinset_mono (h i)) (fun b _ _ => (P i b).2)

def finiteCech {I : Type*} [Fintype I] [LinearOrder I] (P : I → Bool → Cut T) :
    ChDiagram T C ⥤ ChDiagram T C := (finiteCechFormal P).act

def finiteCechObj {I : Type*} [Fintype I] [LinearOrder I] (P : I → Bool → Cut T) :
    (T ⥤ C) ⥤ ChDiagram T C := (finiteCechFormal P).cochain

section

variable (J : Type*) [Category* J] (I : Type*) [LinearOrder I] [Finite I]

/-- Global Čech cochain complex of a chart diagram. -/
def globalComplex : (J ⥤ Chart I ⥤ C) ⥤ ChDiagram J C :=
  (Functor.whiskeringRight _ _ _).obj (cech I).cochainFunctor

/-- Global Čech complex of complexes on the charts. -/
def globalTotal : ChDiagram J (Chart I ⥤ C) ⥤ ChDiagram J C :=
  (Functor.whiskeringRight _ _ _).obj
    (HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙ (cech I).totalFunctor)

end
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
