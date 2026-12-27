module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.TwillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PassBK
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Measure

/-!
# Tensor magnitude
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill

open Nat (Primes)
open Patch Common _root_.Matrix Matrix
open Module hiding Finite

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
variable {ρ : RepMat Γ I ℤ} {y : E.cofShape → ℤ} {e : ℤ}
variable {v : Basis I ℂ (I → ℂ)} {ν : I → Γ →* ℂ}
variable {z : I → Γ → I × E.cofShape → ℤ_[p]}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "Ω" => AlgebraicClosure ℚ

open scoped LocalNorm

/-- Magnitude formula, using P7. -/
theorem Loom.yield (h : Loom E p S ρ y e v ν)
    {b : R} (hb : b ≠ 0)
    (ne : ∀ i, E.twS S (fun q => ν i (ratPlace q).arithFrob) ≠ 0)
    (rel : ∀ i, Relative S (tensor E p ρ) (z i))
    (M : Port p) (splits : ∀ σ, ρ (M.res σ) = 1) (q : Matrix I I Ω)
    (eig : ∀ i, E.readingPeriod y • (q.map qbarComplex *ᵥ v i) =
      E.twS S (fun t => ν i (ratPlace t).arithFrob) • v i)
    (readD : ∀ i k (w : E.wire M), (∀ σ a, w σ a = z i (M.res σ) (k,a)) →
      (E.bdReading M w : AlgebraicClosure K) =
        algebraMap K _ b * (ratPlace p).prolong (q k i))
    (x₂ : E.cofShape → ℤ) (hx : E.brace y x₂ = 2)
    (cx : E.cof.conj *ᵥ x₂ = (-e) • x₂) :
    Yield S ρ y z ((b.valuation : ℤ) * Fintype.card I) := by
  exact Weave.yieldImpl h hb ne M q ⟨rel,splits,eig,readD⟩ x₂ hx cx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill
