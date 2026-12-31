module

public import OAI.NumberTheory.Langlands.CompactURep
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.UOpsMatrix
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Unitarity under operations

Small-dependency proofs (avoid averaging).
-/

public section

namespace OAI.NumberTheory.Langlands.FRep

open Module Matrix
open LinearMap (toMatrix)

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {X Y : FRep ℂ G}

private lemma cont (h : X.UNITARY) : X.IsContinuous := by
  obtain ⟨Z, he⟩ := h
  exact he.isContinuous_iff.mpr Z.isContinuous_rep

theorem unitary_trivial (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] :
    (trivial ℂ G M).UNITARY := by
  let b := finBasis ℂ M
  refine unitary_of_matrix b (isContinuous_trivial M) fun g ↦ ?_
  change toMatrix b b 1 = (toMatrix b b 1)ᴴ
  rw [LinearMap.toMatrix_one, conjTranspose_one]

@[simp] theorem unitary_zero : (0 : FRep ℂ G).UNITARY := unitary_trivial Unit

@[simp] theorem unitary_one : (1 : FRep ℂ G).UNITARY := unitary_trivial ℂ

theorem UNITARY.comp (hx : X.UNITARY) (f : H →* G) (hf : Continuous f) :
    (X.comp f).UNITARY := by
  obtain ⟨n, b, hb⟩ := hx.exists_basis
  refine unitary_of_matrix b ((cont hx).comp _ hf) fun g ↦ ?_
  rw [ρ_comp, ρ_comp, map_inv]
  exact hb _

theorem UNITARY.prod (hx : X.UNITARY) (hy : Y.UNITARY) : (X.prod Y).UNITARY := by
  obtain ⟨m, b, hb⟩ := hx.exists_basis
  obtain ⟨n, c, hc⟩ := hy.exists_basis
  refine unitary_of_matrix (b.prod c) ((cont hx).prod (cont hy)) fun g ↦ ?_
  rw [ρ_prod, ρ_prod, LinearMap.toMatrix_prodMap, LinearMap.toMatrix_prodMap,
    fromBlocks_conjTranspose, hb, hc, conjTranspose_zero, conjTranspose_zero]

theorem UNITARY.tensor (hx : X.UNITARY) (hy : Y.UNITARY) : (X.tensor Y).UNITARY := by
  obtain ⟨m, b, hb⟩ := hx.exists_basis
  obtain ⟨n, c, hc⟩ := hy.exists_basis
  refine unitary_of_matrix (b.tensorProduct c) ((cont hx).tensor (cont hy)) fun g ↦ ?_
  rw [ρ_tensor, ρ_tensor, TensorProduct.toMatrix_map, TensorProduct.toMatrix_map,
    conjTranspose_kronecker, hb, hc]

theorem UNITARY.dual (hx : X.UNITARY) : X.dual.UNITARY := by
  obtain ⟨m, b, hb⟩ := hx.exists_basis
  refine unitary_of_matrix b.dualBasis ?_ fun g ↦ ?_
  · rw [isContinuous_iff_matrix b.dualBasis]
    convert ((cont hx).matrix b).matrix_conjTranspose.matrix_transpose using 1
    ext g : 1
    rw [ρ_dual, LinearMap.toMatrix_transpose, hb]
  · rw [ρ_dual, ρ_dual, LinearMap.toMatrix_transpose, LinearMap.toMatrix_transpose,
      conjTranspose_transpose_eq_transpose_conjTranspose, ← hb]

theorem UNITARY.twist (hx : X.UNITARY) (χ : G →* ℂ) (hc : Continuous χ)
    (hu : ∀ g, ‖χ g‖ = 1) : (X.twist χ).UNITARY := by
  obtain ⟨m, b, hb⟩ := hx.exists_basis
  refine unitary_of_matrix b ((cont hx).twist _ hc) fun g ↦ ?_
  rw [ρ_twist, ρ_twist, map_smul, map_smul, map_inv, Complex.inv_eq_conj (hu _),
    hb, conjTranspose_smul]
  rfl

theorem unitary_line (χ : G →* ℂ) (hc : Continuous χ) (hu : ∀ g, ‖χ g‖ = 1) :
    (line χ).UNITARY := unitary_one.twist _ hc hu

namespace Class

@[simp] theorem unitary_cl : X.cl.UNITARY ↔ X.UNITARY := X.out_cl.unitary

@[simp] theorem unitary_zero : (0 : Class ℂ G).UNITARY :=
  unitary_cl.mpr FRep.unitary_zero

@[simp] theorem unitary_one : (1 : Class ℂ G).UNITARY :=
  unitary_cl.mpr FRep.unitary_one

variable {x y : Class ℂ G}

theorem UNITARY.out (hx : x.UNITARY) : x.out.UNITARY := hx

theorem UNITARY.comp (hx : x.UNITARY) (f : H →* G) (hf : Continuous f) :
    (x.comp f).UNITARY :=
  unitary_cl.mpr (hx.out.comp _ hf)

theorem UNITARY.add (hx : x.UNITARY) (hy : y.UNITARY) : (x + y).UNITARY :=
  unitary_cl.mpr (hx.out.prod hy.out)

theorem UNITARY.mul (hx : x.UNITARY) (hy : y.UNITARY) : (x * y).UNITARY :=
  unitary_cl.mpr (hx.out.tensor hy.out)

theorem UNITARY.dual (hx : x.UNITARY) : x.dual.UNITARY :=
  unitary_cl.mpr hx.out.dual

end Class

end OAI.NumberTheory.Langlands.FRep
