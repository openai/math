module
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Plus lattices

The conjugation invariants on a coefficient, and their base change
under flat coefficients, e.g. extension to the p-adic integers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix Module

variable (X : Coeff) (R : Type*) [CommRing R]

/-- Integral plus lattice. -/
def plus : Submodule ℤ (X.ι → ℤ) :=
  LinearMap.ker (X.conj.mulVecLin - LinearMap.id)

/-- Invariants on the coefficients extended to R. -/
def plusOver : Submodule R (X.ι → R) :=
  LinearMap.ker ((X.conj.castInt R).mulVecLin - LinearMap.id)

theorem mem_plus (x : X.ι → ℤ) :
    x ∈ X.plus ↔ X.conj *ᵥ x = x :=
  sub_eq_zero

theorem mem_plusOver (x : X.ι → R) :
    x ∈ X.plusOver R ↔ X.conj.castInt R *ᵥ x = x :=
  sub_eq_zero

/-- Scalar inclusion on Betti coordinates. -/
def inc : (X.ι → ℤ) →ₗ[ℤ] (X.ι → R) :=
  (Algebra.linearMap ℤ R).compLeft X.ι

theorem inc_conj (x : X.ι → ℤ) :
    X.inc R (X.conj *ᵥ x) = X.conj.castInt R *ᵥ X.inc R x :=
  funext ((Int.castRingHom R).map_mulVec X.conj x)

def plusInc : X.plus →ₗ[ℤ] X.plusOver R :=
  (X.inc R).restrict (q := (X.plusOver R).restrictScalars ℤ) (fun _ hx =>
    (X.mem_plusOver _ _).mpr (by rw [← inc_conj, (X.mem_plus _).mp hx]))

theorem plusInc_apply (x : X.plus) (i : X.ι) :
    (X.plusInc R x).val i = (x.val i : R) :=
  rfl

variable [Flat ℤ R]

theorem isBaseChange_plusInc : IsBaseChange R (X.plusInc R) := by
  have h : IsBaseChange R (X.inc R) :=
    IsBaseChange.finitePow X.ι (IsBaseChange.linearMap ℤ R)
  refine IsBaseChange.of_left_exact R (X.plusInc R) _ _
    (f := X.plus.subtype) (g := X.conj.mulVecLin - LinearMap.id)
    (f' := (X.plusOver R).subtype) (g' := (X.conj.castInt R).mulVecLin - LinearMap.id)
    ?_ ?_ h h (LinearMap.exact_subtype_ker_map _) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_ker_map _) (Submodule.injective_subtype _)
  · rfl
  · apply LinearMap.ext; intro x
    change X.inc R (X.conj *ᵥ x - x) = X.conj.castInt R *ᵥ X.inc R x - X.inc R x
    rw [map_sub, inc_conj]

variable {ι : Type*}

/-- Base-change of a plus basis. -/
def plusBasisOver (b : Basis ι ℤ X.plus) : Basis ι R (X.plusOver R) :=
  (b.baseChange R).map (X.isBaseChange_plusInc R).equiv

theorem plusBasisOver_apply (b : Basis ι ℤ X.plus) (i : ι) :
    X.plusBasisOver R b i = X.plusInc R (b i) := by
  rw [plusBasisOver, Basis.map_apply, Basis.baseChange_apply, IsBaseChange.equiv_tmul, one_smul]

theorem plusBasisOver_val (b : Basis ι ℤ X.plus) (i : ι) (j : X.ι) :
    (X.plusBasisOver R b i).val j = ((b i).val j : R) := by
  rw [plusBasisOver_apply, plusInc_apply]

theorem mem_plusOver_padic (p : Nat.Primes) (x : X.ι → ℤ_[p]) :
    x ∈ X.plusOver ℤ_[p] ↔ X.act p qbarConj *ᵥ x = x := by
  rw [mem_plusOver, act_conj]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
