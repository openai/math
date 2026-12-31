module

public import OAI.NumberTheory.Langlands.RootsBase

import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! Characteristic polynomials after extending scalars. -/

public section

open Polynomial

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G] (X : FRep k G)

section

variable (l : Type) [Field l] [Algebra k l] (g : G)

@[simp] theorem charpoly_baseChange :
    (X.baseChange l).charpoly g = (X.charpoly g).map (algebraMap k l) :=
  LinearMap.charpoly_baseChange ..

@[simp] theorem euler_baseChange :
    (X.baseChange l).euler g = (X.euler g).map (algebraMap k l) := by
  ext
  rw [euler, euler, coeff_map, charpoly_baseChange, coeff_reverse, coeff_map,
      coeff_reverse, natDegree_map]

theorem roots_baseChange_of_splits (hs : (X.charpoly g).Splits) :
    (X.baseChange l).roots g = (X.roots g).map (algebraMap k l) := by
  rw [roots, roots, charpoly_baseChange, hs.roots_map]

@[simp] theorem roots_baseChange [IsAlgClosed k] :
    (X.baseChange l).roots g = (X.roots g).map (algebraMap k l) :=
  roots_baseChange_of_splits _ _ _ (X.splits_charpoly g)

end

variable {l : Type} [Field l] (σ : k →+* l) (g : G)

@[simp] theorem charpoly_map :
    (X.map σ).charpoly g = (X.charpoly g).map σ :=
  letI := σ.toAlgebra
  X.charpoly_baseChange l g

@[simp] theorem euler_map :
    (X.map σ).euler g = (X.euler g).map σ :=
  letI := σ.toAlgebra
  X.euler_baseChange l g

theorem roots_map_of_splits (hs : (X.charpoly g).Splits) :
    (X.map σ).roots g = (X.roots g).map σ := by
  rw [roots, roots, charpoly_map, hs.roots_map]

@[simp] theorem roots_map [IsAlgClosed k] :
    (X.map σ).roots g = (X.roots g).map σ :=
  roots_map_of_splits _ _ _ (X.splits_charpoly g)

end OAI.NumberTheory.Langlands.FRep
