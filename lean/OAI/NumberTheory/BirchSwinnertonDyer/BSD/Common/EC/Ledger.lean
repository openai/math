module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns

/-!
# Ledger

Account a determinant coordinate as h/b with h integral in Λ and
b a nonzero scalar in ℤp. We aim for such accounting with denominator
even 1 for almost all p (`Current`).

The model and the representing cocycle are allowed to vary.
See Crosslink for comparing choices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Function Filter

variable {p : Primes}

structure Ledger (E : EC ℚ) (S : Finset Primes) (τ : Branch p) (y : E.cofShape → ℤ)
    (D : Screen (Λ p) (Γ × E.cofShape)) (b : ℤ_[p]) (z : Γ → E.cofShape → Λ p)
    (h : Λ p) : Prop where
  model : Model S (E.gear p (wind τ)) D
  kato : E.Kato S τ y b z
  credit : D.Credit (E.columns S τ y z) h

variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ}
variable {D : Screen (Λ p) (Γ × E.cofShape)}
variable {a b : ℤ_[p]} {z : Γ → E.cofShape → Λ p} {h : Λ p}

lemma wedge_scale (c : Λ p) (u : Fin 2 → Γ × E.cofShape) :
    wedge (E.columns S τ y (c • z)) u = c * wedge (E.columns S τ y z) u := by
  simp [wedge_fin_two, columns, Function.uncurry]; ring

lemma Ledger.scale (g : E.Ledger S τ y D b z h) (ha : a ≠ 0) :
    E.Ledger S τ y D (a * b) (algebraMap _ (Λ p) a • z) (algebraMap _ (Λ p) a * h) where
  model := g.model
  kato := g.kato.scale ha
  credit u := by rw [wedge_scale, g.credit, mul_assoc]

lemma map_ne_series (ha : a ≠ 0) : algebraMap _ (Λ p) a ≠ 0 :=
  (map_ne_zero_iff _ PowerSeries.C_injective).mpr ha

def Current (E : EC ℚ) (p : Primes) : Prop :=
  ∀ (S : Finset Primes) (τ : Branch p) y D,
    E.Eligible p S → E.Vane (sign τ) y → Model S (E.gear p (wind τ)) D →
      ∃ z h, E.Ledger S τ y D 1 z h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
