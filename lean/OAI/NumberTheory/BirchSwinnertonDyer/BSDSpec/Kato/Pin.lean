module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine

/-!
# Pinning the de Rham period

Intrinsic normalization of the line and exact criterion for the dual exponential.
The positive Tate basis uses the compatible roots corresponding
to exp(+2πi/pⁿ) under the chosen places.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open Filter Topology
open scoped Matrix

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Diagonal action on V ⊗ B_dR. -/
def diagonal (P : Places) (ρ : Γ →* Matrix ι ι ℤ_[p])
    {ζ : ℕ → PadicAlgCl p} (B : Fontaine p ζ)
    (g : Galois ℚ_[p]) (a : ι → B.D) : ι → B.D :=
  ((ρ (P.loc p g)).map (fun c => B.scalar c)) *ᵥ (B.gal g ∘ a)

/-- The period vector ω in Fil⁰, normalized by Kummer and the pairing.
* `x` is the D_dR tangent unit (mod Fil⁰) via positive-boundary exp,
  calibrated by one Kummer cocycle v of a point with nonzero logarithm s.
* ζ is the compatible system of roots corresponding to positive 2πi.
* J is the matrix of the alternating pairing (columns; Tate generator ζ).
* κ is cyclotomic. -/
structure Pin (P : Places) (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p])
    (J : Matrix ι ι ℤ) (ζ : ℕ → PadicAlgCl p)
    (v : Galois ℚ_[p] → ι → ℤ_[p]) (s : ℚ_[p]) where
  B : Fontaine p ζ
  x : ι → B.D
  inv_x (g) : diagonal P ρ B g x = x
  exp : ∃ b : ι → B.D,
    (∀ i, b i ∈ B.cris ∧ B.φ (b i) = b i ∧ b i - B.scalar s * x i ∈ B.plus) ∧
    ∀ g i, diagonal P ρ B g b i - b i = B.scalar (v g i)
  ω : ι → B.D
  inv_ω (g) : diagonal P ρ B g ω = ω
  plus_ω (i) : ω i ∈ B.plus
  pair : B.t * (x ⬝ᵥ ((J.map (Int.castRingHom B.D)) *ᵥ ω)) = 1
  log : Galois ℚ_[p] → ℚ_[p]
  log_spec (g) :
    let a : ℚ_[p] := ((κ (P.loc p g)) : ℤ_[p])
    Tendsto (fun n : ℕ => (a ^ n.factorial - 1) / n.factorial) atTop (𝓝 (log g))

variable {P : Places} {κ : Γ → ℤ_[p]ˣ} {ρ : Γ →* Matrix ι ι ℤ_[p]}
    {J : Matrix ι ι ℤ} {ζ : ℕ → PadicAlgCl p}
    {v : Galois ℚ_[p] → ι → ℤ_[p]} {s : ℚ_[p]}

/-- Dual exponential of z equals a • ω (a defined over ℚp(ζ n)).
Uses the coboundary criterion via the logarithm of cyclotomic,
in B_dR^+. Values of z off the subgroup don't matter. -/
def Pin.Read (d : Pin P κ ρ J ζ v s)
    (n : ℕ) (z : Galois ℚ_[p] → ι → ℚ_[p]) (a : PadicAlgCl p) : Prop :=
  ∃ b : ι → d.B.D, (∀ i, b i ∈ d.B.plus) ∧
    ∀ g : Galois ℚ_[p], g (ζ n) = ζ n → ∀ i,
      d.B.scalar (z g i) =
        d.B.scalar (d.log g) * (d.B.ι a * d.ω i) + (diagonal P ρ d.B g b i - b i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
