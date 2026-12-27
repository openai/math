module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Core

/-!
# Positive samples: local exponential columns

A short criterion in terms of Fontaine periods (`OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine`).
We spell out the determinant normalization, avoiding choices of a rational de Rham model.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples

open Ports Laurent SAC

/-- p-adic primitive roots oriented by the complex embedding. -/
def Atlas.zeta (a : Atlas) (p : Nat.Primes) (n : ℕ) : PadicAlgCl p :=
  a.prolong p (a.root (p^n : ℕ))

variable (a : Atlas) (V : Profile)

open scoped Matrix

def diagonal {p : Nat.Primes} (B : Fontaine p (a.zeta p))
    (g : localGal p) (d : V.ι → B.D) : V.ι → B.D :=
  (V.actQ p (a.loc p g)).map B.scalar *ᵥ (B.gal g ∘ d)

/-- A representative cocycle of the BK exponential, on the given
de Rham column d. Negative boundary convention. -/
def ExpColumn {p : Nat.Primes} (B : Fontaine p (a.zeta p))
    (d : V.ι → B.D) (z : localGal p → V.ι → ℚ_[p]) : Prop :=
  Continuous z ∧
  (∀ g, diagonal a V B g d = d) ∧
  ∃ b : V.ι → B.D,
    (∀ i, b i ∈ B.cris ∧ B.φ (b i) = b i ∧ b i + d i ∈ B.plus) ∧
    ∀ g, diagonal a V B g b - b = B.scalar ∘ z g

/-- In the image of the exponential. -/
def InExp (p : Nat.Primes) (z : localGal p → V.ι → ℚ_[p]) : Prop :=
  ∃ B d, ExpColumn a V B d z

/-- Exponential columns for a de Rham basis
normalized by det times t^w a fourth root of unity. -/
def Exp (w : ℕ) (p : Nat.Primes) (u : V.ι → localGal p → V.ι → ℚ_[p]) : Prop :=
  ∃ (B : Fontaine p (a.zeta p)) (d : Matrix V.ι V.ι B.D),
    (B.t ^ w * d.det) ^ 4 = 1 ∧
    ∀ i, ExpColumn a V B (d.col i) (u i)

/-- Full-dimensional crystalline periods; prescribed determinant
of one minus (crystalline) Frobenius. -/
def CrisDet (p : Nat.Primes) (δ : ℚ) : Prop :=
  ∃ (B : Fontaine p (a.zeta p)) (d : Matrix V.ι V.ι B.D)
      (M : Matrix V.ι V.ι ℚ_[p]),
    d.det ≠ 0 ∧
    (∀ i g, diagonal a V B g (d.col i) = d.col i) ∧
    (∀ i j, d i j ∈ B.cris) ∧
    d.map B.φ = d * M.map B.scalar ∧
    (1 - M).det = (δ : ℚ_[p])

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Samples
