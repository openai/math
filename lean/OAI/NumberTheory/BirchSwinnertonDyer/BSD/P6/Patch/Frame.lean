module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Base
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
Arithmetic input criteria for cyclotomic patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open Common Polynomial

variable {p : Primes} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cyclotomic character into ℤp. -/
def κ (p : Primes) : Γ →* ℤ_[p] :=
  (Units.coeHom _).comp (cyc ℚ p)

def arithDual (ρ : RepMat Γ ι ℤ_[p]) : RepMat Γ ι ℤ_[p] :=
  starM (κ p) ρ

/-- Unramified Euler at q: this takes the **Tate dual** of V as argument. -/
def unEuler {A : Type*} [CommRing A] (σ : RepMat Γ ι A) (q : Primes) : A :=
  (1 - σ ((ratPlace q).arithFrob⁻¹)).det

/-- Invariants under a distinguished inertia subgroup. -/
def Held {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M]
    (σ : RepMat Γ ι A) (q : Primes) (v : ι → M) : Prop :=
  ∀ g ∈ (ratPlace q).inertia, act (σ g) v = v

/-- Criterion for local polynomial via a projection onto inertia invariants,
with no condition on the projection in the kernel direction. -/
def Label (σ : RepMat Γ ι ℤ_[p]) (q : Primes) (P : Polynomial ℤ_[p]) : Prop :=
  let i := algebraMap ℤ_[p] ℚ_[p]
  let τ := pushM i σ
  ∃ L : Matrix ι ι ℚ_[p],
    (∀ v : ι → ℚ_[p], Held τ q v → act L v = v) ∧
    (∀ v : ι → ℚ_[p], Held τ q (act L v)) ∧
    P.map i = (τ ((ratPlace q).arithFrob⁻¹) * L).charpolyRev

structure Bright (ρ : RepMat Γ ι ℤ_[p]) (q : Primes) (P : Polynomial ℤ_[p]) : Prop where
  coeff : P.coeff 0 = 1
  coprime : let Q := P.map (algebraMap ℤ_[p] ℚ_[p]); IsCoprime Q Q.reverse
  label : Label ρ q P
  dual : Label (arithDual ρ) q P

structure Spread {A : Type*} [CommRing A]
    (ρ : RepMat Γ ι ℤ_[p]) (a : ℤ_[p]) (i : ℤ_[p] →+* A) : Prop where
  span : Submodule.span A (Set.range (pushM i ρ)) = ⊤
  arch : i a • pushM i ρ qbarConj ≠ 1

/-- Generic arithmetic input at a branch multiplying the complex
conjugation by the scalar a. -/
structure Frame (S : Finset Primes) (ρ : RepMat Γ ι ℤ_[p])
    (P : Primes → Polynomial ℤ_[p]) (a : ℤ_[p]) : Prop where
  pos : 0 < Fintype.card ι
  le : Fintype.card ι ≤ 2
  mem : p ∈ S
  ready : Ready S ρ
  bright (q) : q ∈ S → q ≠ p → Bright ρ q (P q)
  spread : Spread ρ a (algebraMap ℤ_[p] ℚ_[p])

abbrev Vertical (ρ : RepMat Γ ι ℤ_[p]) (a : ℤ_[p]) : Prop :=
  Spread ρ a PadicInt.toZMod

def Latch (ρ : RepMat Γ ι ℤ_[p]) : Prop :=
  ∃ g : Γ, κ p g = 1 ∧ (1 - ρ g).det ≠ 0

/-! ## Euler product -/

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B]

def product (S : Finset Primes) (P : Primes → Polynomial ℤ_[p])
    (i : ℤ_[p] →+* A) (χ : Γ →* A) : A :=
  ∏ q ∈ S.erase p, (P q).eval₂ i (χ (ratPlace q).arithFrob)

/-- Euler factor at a prime unramified in the twist; expression from the untwisted
dual, using full Frobenius. -/
def wheel (ρ : RepMat Γ ι ℤ_[p]) (q : Primes)
    (i : ℤ_[p] →+* A) (χ : Γ →* A) : A :=
  (1 - χ (ratPlace q).arithFrob • pushM i (arithDual ρ) ((ratPlace q).arithFrob⁻¹)).det

theorem charpolyRev_map (M : Matrix ι ι A) (f : A →+* B) :
    M.charpolyRev.map f = (M.map f).charpolyRev := by
  change mapRingHom f M.charpolyRev = _
  rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one, Matrix.charpolyRev]
  congr 2
  ext i j : 1
  simp

theorem eval₂_charpolyRev (M : Matrix ι ι A) (f : A →+* B) (x : B) :
    M.charpolyRev.eval₂ f x = (1 - x • M.map f).det := by
  change eval₂RingHom f x M.charpolyRev = _
  rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
  congr 2
  ext i j : 1
  simp
  exact mul_comm ..

theorem Label.full {σ : RepMat Γ ι ℤ_[p]} {q : Primes} {P : Polynomial ℤ_[p]}
    (h : Label σ q P) (hq : ∀ g ∈ (ratPlace q).inertia, σ g = 1) :
    P = (σ ((ratPlace q).arithFrob⁻¹)).charpolyRev := by
  obtain ⟨L, hL, -, hp⟩ := h
  have h1 : L = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [Matrix.one_mulVec]
    apply hL
    intro g hg
    rw [pushM_apply, hq g hg, show Matrix.map 1 _ = 1 from
      (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.map_one, one_act]
  apply Polynomial.map_injective _ (IsFractionRing.injective ℤ_[p] ℚ_[p])
  rw [hp, h1, mul_one, charpolyRev_map]
  rfl

theorem Label.wheel {ρ : RepMat Γ ι ℤ_[p]} {q : Primes} {P : Polynomial ℤ_[p]}
    (h : Label (arithDual ρ) q P) (hq : ∀ g ∈ (ratPlace q).inertia, arithDual ρ g = 1)
    (i : ℤ_[p] →+* A) (χ : Γ →* A) :
    wheel ρ q i χ = P.eval₂ i (χ (ratPlace q).arithFrob) := by
  rw [h.full hq, eval₂_charpolyRev]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
