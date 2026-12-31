module

public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import OAI.NumberTheory.Langlands.CompoundRoots
import OAI.NumberTheory.Langlands.LinearMap.Triangular

/-!
# Spectra of exterior powers
-/

public section

namespace OAI.NumberTheory.Langlands.exteriorPower
open _root_.exteriorPower
open Langlands

open _root_.LinearMap Langlands.LinearMap Polynomial

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] (n : ℕ) (f : M →ₗ[K] M)

/-- Eigenvalues on the exterior power of an endomorphism, with algebraic multiplicity. -/
lemma roots_charpoly_map (hs : f.charpoly.Splits) :
    (exteriorPower.map n f).charpoly.roots = (f.charpoly.roots.powersetCard n).map Multiset.prod := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hs
  rw [← charpoly_toMatrix _ (b.exteriorPower n), ← charpoly_toMatrix f b,
    toMatrix_exteriorPower_map, Matrix.roots_compound_of_upperTriangular n _ hb]

lemma splits_charpoly_map (hs : f.charpoly.Splits) : (exteriorPower.map n f).charpoly.Splits := by
  obtain ⟨b, hb⟩ := f.exists_basis_upperTriangular hs
  rw [← charpoly_toMatrix _ (b.exteriorPower n), toMatrix_exteriorPower_map,
    Matrix.charpoly_compound_of_upperTriangular n _ hb]
  exact Splits.prod fun _ _ ↦ Splits.X_sub_C _

end OAI.NumberTheory.Langlands.exteriorPower

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X : FRep k G) (n : ℕ) (g : G)

lemma roots_exterior_of_splits (hs : (X.charpoly g).Splits) :
    (X.exterior n).roots g = ((X.roots g).powersetCard n).map Multiset.prod :=
  exteriorPower.roots_charpoly_map n (X.ρ g) hs

lemma roots_exterior [IsAlgClosed k] :
    (X.exterior n).roots g = ((X.roots g).powersetCard n).map Multiset.prod :=
  X.roots_exterior_of_splits _ _ (IsAlgClosed.splits _)

lemma splits_exterior (hs : (X.charpoly g).Splits) :
    ((X.exterior n).charpoly g).Splits :=
  exteriorPower.splits_charpoly_map n (X.ρ g) hs

end OAI.NumberTheory.Langlands.FRep
