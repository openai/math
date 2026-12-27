module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger

/-!
# Accounting on open sets

A Window with nonzero c accounts the determinant coordinate as
h/(c*b); c cuts out a possible polar locus. We also allow c=0.

On the open where rank is expected (a Plücker coordinate of the
model nonzero), some Window is regular (c nonzero there): use
that coordinate as c.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

structure Window (E : EC ℚ) (S : Finset Primes) (τ : Branch p) (y : E.cofShape → ℤ)
    (D : Screen (Λ p) (Γ × E.cofShape)) (b : ℤ_[p]) (z : Γ → E.cofShape → Λ p)
    (c h : Λ p) : Prop where
  model : Model S (E.gear p (wind τ)) D
  kato : E.Kato S τ y b z
  equation (u : Fin 2 → Γ × E.cofShape) : c * wedge (E.columns S τ y z) u = h * D.psi u

variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ}
variable {D : Screen (Λ p) (Γ × E.cofShape)}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}
variable {c h : Λ p}

lemma Window.credit (g : E.Window S τ y D b z c h) :
    D.Credit (E.columns S τ y (c • z)) h :=
  fun u => by rw [wedge_scale, g.equation]

lemma Ledger.window (g : E.Ledger S τ y D b z h) :
    E.Window S τ y D b z 1 h :=
  ⟨g.model, g.kato, fun _ => by rw [one_mul, g.credit]⟩

lemma Window.cancel {d : Λ p} (g : E.Window S τ y D b z (d*c) (d*h)) (hd : d ≠ 0) :
    E.Window S τ y D b z c h :=
  ⟨g.model, g.kato, fun _ => mul_left_cancel₀ hd (by rw [← mul_assoc, g.equation, mul_assoc])⟩

lemma Kato.accepts (hz : E.Kato S τ y b z) (hd : Model S (E.gear p (wind τ)) D) (i : Fin 2) :
    D.Accepts (E.columns S τ y z i) := by
  fin_cases i
  · exact (hd.rel _).mpr hz.mast
  · exact (hd.rel _).mpr (hz.relative.smul _)

lemma Kato.window (hz : E.Kato S τ y b z) (hd : Model S (E.gear p (wind τ)) D)
    (u : Fin 2 → Γ × E.cofShape) :
    E.Window S τ y D b z (D.psi u) (wedge (E.columns S τ y z) u) :=
  ⟨hd, hz, fun v => (D.exchange (hz.accepts hd) u v).trans (mul_comm ..)⟩

lemma Window.zero (g : E.Window S τ y D b z c h) {A : Type*} [CommRing A] [IsDomain A]
    (π : Λ p →+* A) (hd : ∃ u : Fin 2 → _, π (D.psi u) ≠ 0) (hc : π c = 0) :
    π h = 0 := by
  obtain ⟨u,hu⟩ := hd
  apply mul_right_cancel₀ hu
  rw [← map_mul, ← g.equation, map_mul, hc, zero_mul, zero_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
