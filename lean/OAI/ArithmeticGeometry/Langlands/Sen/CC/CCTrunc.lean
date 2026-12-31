module

public import OAI.NumberTheory.Langlands.PeriodRings
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Truncated periods

Small algebraic interface to the quotient mod t^J; parameter count and
import footprint independent of the period realization theory.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

variable [PeriodRings] (p : ℕ) [Fact p.Prime] (J : ℕ)

/-- A model of the quotient. -/
structure TruncData where
  carrier : Type
  [ring : CommRing carrier]
  [plus : Algebra (BdRPlus p) carrier]
  surjective : Function.Surjective (algebraMap (BdRPlus p) carrier)
  kernel (x : BdRPlus p) : algebraMap _ carrier x = 0 ↔ BdRPlus.t p ^ J ∣ x

/-- Use opacity for inexpensive type comparisons. -/
opaque truncData : TruncData p J := {
  carrier := BdRPlus p ⧸ Ideal.span {BdRPlus.t p ^ J}
  surjective := Ideal.Quotient.mk_surjective
  kernel _ := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
}

/-- Truncated positive period ring. -/
def Trunc : Type := (truncData p J).carrier

namespace Trunc

instance : CommRing (Trunc p J) := (truncData p J).ring

instance : Algebra (BdRPlus p) (Trunc p J) := (truncData p J).plus

instance : Algebra ℚ_[p] (Trunc p J) :=
  Algebra.compHom _ (algebraMap ℚ_[p] (BdRPlus p))

instance : Algebra (QpBar p) (Trunc p J) :=
  Algebra.compHom _ (algebraMap (QpBar p) (BdRPlus p))

instance : IsScalarTower ℚ_[p] (BdRPlus p) (Trunc p J) :=
  .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower (QpBar p) (BdRPlus p) (Trunc p J) :=
  .of_algebraMap_eq fun _ => rfl

instance : IsScalarTower ℚ_[p] (QpBar p) (Trunc p J) :=
  .to₁₂₄ _ _ (BdRPlus p) _

/-- Truncation over ℚp. -/
def proj : BdRPlus p →ₐ[ℚ_[p]] Trunc p J :=
  IsScalarTower.toAlgHom _ _ _

theorem proj_surjective : Function.Surjective (proj p J) :=
  (truncData p J).surjective

theorem proj_eq_zero {x : BdRPlus p} :
    proj p J x = 0 ↔ BdRPlus.t p ^ J ∣ x :=
  (truncData p J).kernel x

def t : Trunc p J := proj p J (BdRPlus.t p)

theorem t_pow : t p J ^ J = 0 := by rw [t, ← map_pow, proj_eq_zero]

variable {p J} {R : Type} [CommRing R] [Algebra ℚ_[p] R]

def lift (f : BdRPlus p →ₐ[ℚ_[p]] R) (h : f (BdRPlus.t p ^ J) = 0) :
    Trunc p J →ₐ[ℚ_[p]] R :=
  AlgHom.liftOfSurjective (proj p J) (proj_surjective p J) f (by
    intro x hx
    change f x = 0
    obtain ⟨y, rfl⟩ := (proj_eq_zero p J).mp hx
    rw [map_mul, h, zero_mul])

@[simp] theorem lift_proj (f : BdRPlus p →ₐ[ℚ_[p]] R) (h : f (BdRPlus.t p ^ J) = 0)
    (x : BdRPlus p) :
    lift f h (proj p J x) = f x :=
  AlgHom.liftOfSurjective_apply ..

variable (p) {I : ℕ}

/-- Transition to a shorter truncation. -/
def res (h : I ≤ J) : Trunc p J →ₐ[BdRPlus p] Trunc p I :=
  { lift (proj p I) ((proj_eq_zero p I).mpr (pow_dvd_pow _ h)) with
    commutes' x := lift_proj _ _ x }

/-- Transition on projected elements. -/
@[simp] theorem res_proj (h : I ≤ J) (x) :
    res p h (proj p J x) = proj p I x :=
  (res p h).commutes x

@[simp] theorem res_t (h : I ≤ J) : res p h (t p J) = t p I :=
  res_proj _ _ _

end Trunc

end OAI.ArithmeticGeometry.Langlands.Sen.CC
