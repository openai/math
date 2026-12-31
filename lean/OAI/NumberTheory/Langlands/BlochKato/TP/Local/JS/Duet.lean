module

public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Operator ring for a pair of scalars in residue characteristic
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open scoped TensorProduct

/-- Two copies of a commutative ring, modulo p. -/
def Duet (p : ℕ) (A : Type*) [CommRing A] : Type _ :=
  (A ⊗[ℤ] A) ⧸ Ideal.span {(p : A ⊗[ℤ] A)}

namespace Duet

variable {p : ℕ} {A : Type*} [CommRing A]

@[no_expose] instance : CommRing (Duet p A) := inferInstanceAs (CommRing (_ ⧸ _))

private def proj : A ⊗[ℤ] A →+* Duet p A := Ideal.Quotient.mk _

def x : A →+* Duet p A :=
  proj.comp Algebra.TensorProduct.includeLeftRingHom

def y : A →+* Duet p A :=
  proj.comp Algebra.TensorProduct.includeRight.toRingHom

theorem p_zero : (p : Duet p A) = 0 := by
  rw [← map_natCast (@proj p A _)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))


theorem induction {P : Duet p A → Prop}
    (hx : ∀ a, P (x a)) (hy : ∀ a, P (y a))
    (add : ∀ a b, P a → P b → P (a+b)) (mul : ∀ a b, P a → P b → P (a*b))
    (a : Duet p A) : P a := by
  have sur : Function.Surjective (@proj p A _) := Ideal.Quotient.mk_surjective
  obtain ⟨b,rfl⟩ := sur a
  induction b using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb
  | tmul a b =>
    suffices proj (a ⊗ₜ[ℤ] b) = (x a * y b : Duet p A) by
      rw [this]
      exact mul _ _ (hx _) (hy _)
    change _ = proj (a ⊗ₜ[ℤ] 1) * proj (1 ⊗ₜ[ℤ] b)
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {R : Type*} [Ring R] (hp : (p : R) = 0)
    (f g : A →+* R) (comm : ∀ a b, Commute (f a) (g b))

private def eval₀ (comm : ∀ a b, Commute (f a) (g b)) :
    A ⊗[ℤ] A →+* R :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom comm).toRingHom

def eval : Duet p A →+* R :=
  Ideal.Quotient.lift _ (eval₀ f g comm)
    (by
      have : Ideal.span {(p : A ⊗[ℤ] A)} ≤ RingHom.ker (eval₀ f g comm) := by
        simpa [Ideal.span_le] using hp
      exact fun a ha => this ha)

@[simp] lemma eval_x (a : A) : eval hp f g comm (x a) = f a := by
  change Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom comm (a ⊗ₜ[ℤ] 1) = _
  erw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

@[simp] lemma eval_y (a : A) : eval hp f g comm (y a) = g a := by
  change Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom comm (1 ⊗ₜ[ℤ] a) = _
  erw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end Duet
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
