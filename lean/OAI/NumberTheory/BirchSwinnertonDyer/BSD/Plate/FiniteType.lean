module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bouquet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CircleMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.FiniteType

/-!
Finite type for bouquets and marked circles.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Sing TopologicalSpace Set

public section

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : X → B}



lemma IsBeaded.finiteType {s : Set X} (hs : IsBeaded s) : FiniteType s := by
  obtain ⟨I,_,u,h,d,rfl⟩ := hs
  refine .iUnion_disjoint u (fun i ↦ (h i).1) d (fun i ↦ ?_)
  have := (h i).2
  exact .contractible _

lemma IsBouquet.finiteType (h : IsBouquet X) : FiniteType X := by
  obtain ⟨s,t,hs,ht,hi,e⟩ := h
  exact (MV.opens hs.isOpen ht.isOpen e).finiteType
    hi.finiteType hs.finiteType ht.finiteType

lemma PlaneLike.finiteType (h : PlaneLike X) : FiniteType X :=
  h.isBouquet.finiteType

lemma PlaneLike.cover_finiteType (h : PlaneLike B) (hp : IsFiniteCover p) :
    FiniteType X :=
  (h.isBouquet.of_cover hp).finiteType

lemma CircleMark.finiteType (c : CircleMark X) : FiniteType X := by
  have h : PlaneLike {z : ℂ // z ≠ 0} := by
    exact ⟨{0},Set.finite_singleton _,⟨.refl _⟩⟩
  exact h.finiteType.homotopyEquiv (puncturedPlane.equiv.symm.trans c.equiv)

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
