module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Roster
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Goals
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker

/-!
# Main conjecture assertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Patch Brand Function
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {p : Primes} {E : EC ℚ} {S : Finset Primes} {τ : Branch p}
    {y : E.cofShape → ℤ} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

local notation "Z" => ℤ_[p]
local notation "R" => Λ p


/-- Twisted coefficient module on the branch (standard lattice). -/
abbrev Crew (hs : E.Eligible p S) (τ : Branch p) :=
  roster (hs.ready_wind τ) R

/-- Applying the same twist to a varying lattice. -/
abbrev Berth.float (L : Berth (E.cof.act p)) (τ : Branch p) :
    Berth (E.gear p (wind τ)) :=
  L.twist (algebraMap Z R) PowerSeries.C_injective (wind τ)

/-- The input multiplier on a varying lattice: change to standard coordinates
and project to the quotient by the real line, using the alternating pairing. -/
def Berth.input (L : Berth (E.cof.act p)) (y : E.cofShape → ℤ)
    (v : E.cofShape → Z) : R :=
  algebraMap Z R (E.brace (fun i => (y i : Z)) (L.mat.mulVec v))

/-- The determinant conclusion on screens. -/
def Backed (_ : E.Kato S τ y b z) : Prop :=
    ∀ D : Screen R (Γ × E.cofShape),
      Model S (E.gear p (wind τ)) D →
        let cols := ![uncurry (E.mast y τ), uncurry (E.fare p (wind τ) S • z)]
        (∃ u, wedge cols u ≠ 0) ∧
          ∃ c : Rˣ, D.Credit cols (algebraMap Z R b * c)

/-- The two assertions on a Kato class. -/
def Claim (h : E.Kato S τ y b z) : Prop :=
  ∃ Y W : (Crew h.eligible τ).Pr,
    (∀ g, Y.val (GalS.proj ℚ S g) = E.mast y τ g) ∧
    (∀ g, W.val (GalS.proj ℚ S g) = z g) ∧
    Backed h ∧
    ∀ L : Berth (E.cof.act p),
      Settlement p ((L.float τ).includeMap (h.eligible.ready_wind τ))
        (forgetPr _ W) (algebraMap Z R b) (L.input y)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
