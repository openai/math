module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Menu
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Positive samples: atlas, profiles and marks

Shared definitions for the arithmetic and comparison statements.
A *profile* gives the chosen integral coordinates on the lattice,
its conjugation, and the Galois action on its p-adic completion(s).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec

set_option autoImplicit false

open Ports Laurent SAC
open scoped Matrix

namespace Samples

abbrev localGal (p : Nat.Primes) :=
  Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])

/-- Prolongations for the places of ℚ, with some accompanying conventions. -/
structure Atlas where
  j : Qbar →ₐ[ℚ] ℂ
  c : G
  j_c (x) : j (c x) = starRingEnd ℂ (j x)
  root : ℕ → Qbar
  j_root (n) : j (root n) = Complex.exp (2 * Real.pi * Complex.I / n)
  prolong (p : Nat.Primes) : Qbar →ₐ[ℚ] AlgebraicClosure ℚ_[p]
  loc (p : Nat.Primes) : localGal p →ₜ* G
  prolong_loc (p g x) : prolong p (loc p g x) = g (prolong p x)

/-- Cyclotomic character. -/
def cyclo (p : Nat.Primes) (g : G) : ℤ_[p] :=
  (cyclotomicCharacter Qbar p g.toRingEquiv).val

end Samples

namespace Ports.Profile

variable (V : Profile)

def actQ (p : Nat.Primes) (g : G) : Matrix V.ι V.ι ℚ_[p] :=
  (V.act p g).map (algebraMap _ _)

/-- Conjugation matrix, viewed as a matrix over R. -/
def conjOver (R : Type*) [Ring R] : Matrix V.ι V.ι R :=
  V.conj.map (Int.castRingHom _)

/-- The conjugation is indeed complex conjugation via this atlas. -/
def Aligned (a : Samples.Atlas) : Prop :=
  ∀ p, V.act p a.c = V.conjOver ℤ_[p]

/-- W realizes a positive Tate displacement of V. We will always require
alignment for both profiles, so the invertible matrix here
will also intertwine the conjugations up to `(-1)^n`. -/
def Shift (W : Profile) (n : ℕ) : Prop :=
  ∃ (f : Matrix W.ι V.ι ℤ) (r : Matrix V.ι W.ι ℤ),
    r * f = 1 ∧ f * r = 1 ∧
    ∀ p g, W.act p g * atPrime p f = atPrime p f * (Samples.cyclo p g ^ n • V.act p g)

def Plus (x : V.ι → ℚ) : Prop :=
  V.conjOver ℚ *ᵥ x = x

def cob (p : Nat.Primes) (x : V.ι → ℚ_[p]) (g : G) : V.ι → ℚ_[p] :=
  V.actQ p g *ᵥ x - x

end Ports.Profile

namespace Samples

/-- The archimedean period and p-adic cocycle of a mark.
Initially only data. -/
structure Mark (V : Profile) where
  arch : V.ι → ℂ
  z (p : Nat.Primes) : G → V.ι → ℚ_[p]


/-- The elementary loop mark of a rational vector
(to give real strict data, use a plus vector). -/
def loop (V : Profile) (x : V.ι → ℚ) : Mark V where
  arch i := x i
  z p := V.cob p (fun i => x i)

namespace Mark

variable {V : Profile}

instance : Add (Mark V) := ⟨fun s t => ⟨s.arch + t.arch, s.z + t.z⟩⟩

instance : SMul ℚ (Mark V) := ⟨fun q s => ⟨q • s.arch, q • s.z⟩⟩

/-- Semilinearly real archimedean component. -/
def IsReal (s : Mark V) : Prop :=
  V.conjOver ℂ *ᵥ s.arch = star s.arch

end Mark

end Samples

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec
