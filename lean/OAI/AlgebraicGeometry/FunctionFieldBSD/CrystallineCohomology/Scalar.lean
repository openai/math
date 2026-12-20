module

public import OAI.NumberTheory.Transcendence.Shared.ModPower
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Scalar conventions for the crystal and Dwork calculations
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence Function

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal

variable {R k l : Type} [CommRing R] [CommRing k] [CommRing l] {p : ℕ}

/-- A presentation of the quotient by `(p)`. -/
structure Reduction (p : ℕ) (π : R →+* k) : Prop where
  surjective : Surjective π
  eq_zero {x : R} : π x = 0 ↔ (p : R) ∣ x

lemma Reduction.mk_modPower (p : ℕ) (R : Type) [CommRing R] :
    Reduction p (ModPower.mk p (R := R) 1) :=
  ⟨ModPower.mk_surjective p 1, fun {x} => by rw [ModPower.mk_eq_zero, pow_one]⟩

lemma Reduction.id (hp : (p : R) = 0) : Reduction p (.id R) :=
  ⟨surjective_id, fun {_} => by simp [hp]⟩

namespace Reduction
variable {π : R →+* k}

lemma kill (h : Reduction p π) : (p : k) = 0 := by rw [← map_natCast π,h.eq_zero]

lemma eq_iff (h : Reduction p π) {x y : R} : π x = π y ↔ (p : R) ∣ x-y := by
  rw [← sub_eq_zero, ← map_sub, h.eq_zero]

lemma ext (h : Reduction p π) {i j : k →+* l} (e : i.comp π = j.comp π) : i = j :=
  RingHom.ext (by rintro x; obtain ⟨a,rfl⟩ := h.surjective x; exact DFunLike.congr_fun e a)

def lift (h : Reduction p π) (φ : R →+* l) (e : (p : l) = 0) : k →+* l :=
  π.liftOfSurjective h.surjective ⟨φ, fun _ hx => by
    have := map_dvd φ (h.eq_zero.mp hx)
    rw [map_natCast,e,zero_dvd_iff] at this
    exact this⟩

@[simp] lemma lift_π (h : Reduction p π) (φ : R →+* l) (e : (p : l) = 0) (x : R) :
    h.lift φ e (π x) = φ x := by rw [lift, RingHom.liftOfSurjective_comp_apply]

@[simp] lemma lift_comp (h : Reduction p π) (φ : R →+* l) (e : (p : l) = 0) :
    (h.lift φ e).comp π = φ := RingHom.ext fun _ => h.lift_π φ e _

end Reduction

/-- A Frobenius lift mod `p`. -/
def FrobLift (p : ℕ) (σ : R →+* R) : Prop :=
  ∀ x, (p : R) ∣ σ x - x^p

lemma FrobLift.π {σ : R →+* R} (h : FrobLift p σ)
    (π : R →+* k) (hp : (p : k) = 0) (x : R) :
    π (σ x) = π x ^ p := by
  have := map_dvd π (h x)
  rwa [map_natCast,hp,map_sub,map_pow,zero_dvd_iff,sub_eq_zero] at this

section Diagonal
variable {i : Type} [DecidableEq i]

/-- N→M diagonal inclusion, p on the Lie (left) block. -/
def D (p : ℕ) : Matrix (i ⊕ i) (i ⊕ i) R :=
  Matrix.diagonal (Sum.elim (fun _ => p) (fun _ => 1))

/-- M→N such that composition both ways is p. -/
def E (p : ℕ) : Matrix (i ⊕ i) (i ⊕ i) R :=
  Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => p))

@[simp] lemma map_D (φ : R →+* k) : (D (i := i) p).map φ = D p := by
  ext a b; by_cases h : a = b
  · subst b; cases a <;> simp [D]
  · simp [D,h]

@[simp] lemma map_E (φ : R →+* k) : (E (i := i) p).map φ = E p := by
  ext a b; by_cases h : a = b
  · subst b; cases a <;> simp [E]
  · simp [E,h]

variable [Fintype i]
open scoped Matrix

@[simp] lemma D_mul_E : D (i := i) (R := R) p * E (i := i) (R := R) p = p := by
  simp only [D,E, Matrix.diagonal_mul_diagonal]
  ext a b; by_cases h : a = b
  · subst b; cases a <;> simp [Matrix.natCast_apply]
  · simp [Matrix.natCast_apply,h]

@[simp] lemma D_mulVec_inl (x : i ⊕ i → R) (a : i) :
    (D p *ᵥ x) (.inl a) = p * x (.inl a) := by simp [D, Matrix.mulVec_diagonal]

@[simp] lemma E_mul_D : E (i := i) (R := R) p * D (i := i) (R := R) p = p := by
  simpa [E,D, Matrix.diagonal_mul_diagonal, mul_comm] using D_mul_E (i := i) (R := R) (p := p)

@[simp] lemma D_mulVec_inr (x : i ⊕ i → R) (a : i) :
    (D p *ᵥ x) (.inr a) = x (.inr a) := by simp [D, Matrix.mulVec_diagonal]

@[simp] lemma E_mulVec_inl (x : i ⊕ i → R) (a : i) :
    (E p *ᵥ x) (.inl a) = x (.inl a) := by simp [E, Matrix.mulVec_diagonal]

@[simp] lemma E_mulVec_inr (x : i ⊕ i → R) (a : i) :
    (E p *ᵥ x) (.inr a) = p * x (.inr a) := by simp [E, Matrix.mulVec_diagonal]

lemma D_mulVec_injective (h : IsRegular (p : R)) :
    Injective (D (i := i) (R := R) p).mulVec := by
  intro x y e
  funext a
  have := congrFun e a
  cases a with
  | inl => apply h.1; simpa using this
  | inr => simpa using this

end Diagonal

end OAI.AlgebraicGeometry.FunctionFieldBSD.Crystal
