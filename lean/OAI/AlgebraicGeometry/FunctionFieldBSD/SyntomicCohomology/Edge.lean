module

public import OAI.RingTheory.AbsoluteDerivation.Basic
public import Mathlib.RingTheory.Derivation.Basic

/-! # Absolute derivations and dual numbers -/

@[expose] public section

open DualNumber OAI.RingTheory

namespace Derivation

variable {R : Type*} [CommRing R]

/-- Absolute derivations vs the `AbsoluteDerivation` presentation. -/
def equivDer : Derivation ℤ R R ≃ AbsoluteDerivation (.id R) where
  toFun D := ⟨D, map_add D, fun x y => by simpa only [RingHom.id_apply, smul_eq_mul, mul_comm (D x)] using D.leibniz x y⟩
  invFun d :=
    ⟨AddMonoidHom.toIntLinearMap d, d.map_one_eq_zero, fun x y => by
      change d (x * y) = x * d y + y * d x
      simp [d.leibniz, mul_comm]⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivDer_apply (D : Derivation ℤ R R) (x : R) :
    equivDer D x = D x := rfl

@[simp] lemma equivDer_symm_apply (D : AbsoluteDerivation (.id R)) (x : R) :
    equivDer.symm D x = D x := rfl

/-- Square-zero infinitesimal moved by an absolute derivation. -/
def edge (D : Derivation ℤ R R) : R →+* R[ε] := (equivDer D).dual

@[simp] lemma fst_edge (D : Derivation ℤ R R) (x : R) : (D.edge x).fst = x := rfl

@[simp] lemma snd_edge (D : Derivation ℤ R R) (x : R) : (D.edge x).snd = D x := rfl

lemma edge_zero : edge (0 : Derivation ℤ R R) = algebraMap R _ := by
  rfl

lemma exists_edge (f : R →+* R[ε]) (h : ∀ x, (f x).fst = x) :
    ∃ D : Derivation ℤ R R, D.edge = f := by
  refine ⟨equivDer.symm (AbsoluteDerivation.ofDual f h), RingHom.ext fun x => TrivSqZeroExt.ext ?_ rfl⟩
  rw [fst_edge, h]

end Derivation
