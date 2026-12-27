module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Steps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub.Column.Tally

/-!
# Tower interface: matching lower breaks gives Artin–Schreier completeness
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub

open Cyc
variable {p : Nat.Primes}

namespace Column
variable {H : Level p} {C : Column p} {σ : J p} {t : C.F}
variable {ψ : J p → ZMod p}

variable {D : Column p} {m : ℕ}

/-- In matching columns, if C is Artin–Schreier closed then D is as well. -/
theorem Closed.transfer (hc : C.Closed) (h : C.Match D) : D.Closed :=
  closed_right h hc

/-- Detection criterion: having σ-fixed solutions at the negative powers
implies all invariant characters kill σ. -/
theorem vanish
    (hs : Stable H (anchor p ^ m)) (ht : t ∈ C.fixed H m) (hnt : ‖t‖ = ρ H)
    (hσ : σ ∈ H)
    (h : ∀ n : ℕ, ¬ (p : ℕ) ∣ n → ∃ y, y ^ (p : ℕ) ^ m - y = t⁻¹ ^ n ∧ σ • y = y)
    (hψ : Psi H ψ) (hi : ∀ τ ∈ H, ψ (adj (anchor p ^ m) τ) = ψ τ) :
    ψ σ = 0 :=
  vanish_trace hs ht hnt hσ h hψ hi

end Column

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Hub
