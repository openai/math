module

public import OAI.NumberTheory.Langlands.FRep.RootsClass
public import OAI.NumberTheory.Langlands.FRep.RootsMap

/-! Characteristic polynomials after extending scalars. -/

public section

open Polynomial

namespace OAI.NumberTheory.Langlands.FRep.Class

variable {k : Type} [Field k] {G : Type*} [Group G] (x : Class k G)

section

variable (l : Type) [Field l] [Algebra k l] (g : G)

@[simp] theorem charpoly_baseChange :
    (x.baseChange l).charpoly g = (x.charpoly g).map (algebraMap k l) := by
  rw [baseChange, charpoly_cl]
  exact x.out.charpoly_baseChange _ _

@[simp] theorem euler_baseChange :
    (x.baseChange l).euler g = (x.euler g).map (algebraMap k l) := by
  rw [baseChange, euler_cl]
  exact x.out.euler_baseChange _ _

theorem roots_baseChange_of_splits (hs : (x.charpoly g).Splits) :
    (x.baseChange l).roots g = (x.roots g).map (algebraMap k l) := by
  rw [baseChange, roots_cl]
  exact x.out.roots_baseChange_of_splits _ _ hs

@[simp] theorem roots_baseChange [IsAlgClosed k] :
    (x.baseChange l).roots g = (x.roots g).map (algebraMap k l) := by
  rw [baseChange, roots_cl]
  exact x.out.roots_baseChange _ _

end

variable {l : Type} [Field l] (σ : k →+* l) (g : G)

@[simp] theorem charpoly_map :
    (x.map σ).charpoly g = (x.charpoly g).map σ := by
  rw [map, charpoly_cl]
  exact x.out.charpoly_map _ _

@[simp] theorem euler_map :
    (x.map σ).euler g = (x.euler g).map σ := by
  rw [map, euler_cl]
  exact x.out.euler_map _ _

theorem roots_map_of_splits (hs : (x.charpoly g).Splits) :
    (x.map σ).roots g = (x.roots g).map σ := by
  rw [map, roots_cl]
  exact x.out.roots_map_of_splits _ _ hs

@[simp] theorem roots_map [IsAlgClosed k] :
    (x.map σ).roots g = (x.roots g).map σ := by
  rw [map, roots_cl]
  exact x.out.roots_map _ _

end OAI.NumberTheory.Langlands.FRep.Class
