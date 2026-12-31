module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import OAI.NumberTheory.Langlands.GaloisBasic

/-!
# Support in two modes
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter Complex

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

private lemma trichotomy : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = -1 := by decide

def chi3 : DirichletCharacter ℂ 3 where
  toFun a := if a = 0 then 0 else if a = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    have h : (-1 : ZMod 3) ≠ 1 := by decide
    rcases trichotomy a with rfl|rfl|rfl <;> rcases trichotomy b with rfl|rfl|rfl <;>
      simp [h]
  map_nonunit' a ha := by simp [show a = 0 by simpa using ha]

lemma chi3_odd : chi3.Odd := by rfl

lemma chi3_two : chi3 2 = -1 := by rfl

lemma chi3_quadratic : MulChar.IsQuadratic chi3 := by
  intro a
  simp [chi3]
  split_ifs <;> simp_all

lemma chi3_ne_one : chi3 ≠ 1 := by
  intro e
  have := chi3_odd
  rw [e, DirichletCharacter.Odd, MulChar.one_apply] at this
  · norm_num at this
  · simp

lemma chi3_primitive : chi3.IsPrimitive :=
  ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp chi3.conductor_dvd_level).resolve_left
    (fun e ↦ chi3_ne_one (chi3.eq_one_iff_conductor_eq_one.mpr e))

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

def CubeFrob (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (φ : G →* AbsGal ℚ) : Prop :=
  ∃ T : Set Nat.Primes, Summable (fun p : T ↦ primeWeight (p,1)) ∧
    ∀ᶠ p in cofinite, p ∉ S → p ∉ T →
      ∀ᵐ g ∂h p, ∀ z : AlgClosure ℚ, z^3 = 1 → φ g z = z ^ p.val

class SignAPI : Prop where
  zeros {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [IsTopologicalGroup G] [BorelSpace G] {S} {h} (hs : IsSpectrum S h)
    {φ : G →* AbsGal ℚ} (hf : CubeFrob S h φ) (ρ : UDual G)
    (hρ : ∀ g, (∀ z : AlgClosure ℚ, z^3 = 1 → φ g z = z) → ρ.ρ g = 1)
    {t} (ht : t ∈ (modeMeasure S h ρ).support) :
    completedRiemannZeta (1/2 + I*t) = 0 ∨ chi3.completedLFunction (1/2 + I*t) = 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections
