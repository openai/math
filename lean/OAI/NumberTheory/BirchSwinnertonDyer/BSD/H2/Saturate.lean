module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Dyadic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Ornament
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Shelter

/-!
# Gaussian saturation theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

open CategoryTheory MonoidalCategory
open P2.Count (Scale)

variable {P : Places} {G : Rig} {σ : Scale}

/-- Saturation of an anchored system, with old centered states selected.
The new system has dyadic Gaussian spreads for the selected generic states
and still carries the ornament. -/
theorem saturate (o : Ornament P) (X : Anchored P G σ) (h : o.On X.toHSystem) :
    ∃ (H : Rig) (Y : Anchored P H σ), o.On Y.toHSystem ∧
      ∃ q : Bouquet Y,
        (∀ A, HasDyadic (q.set none A)) ∧
        ∃ f : Step X Y, ∀ j A (x : X.st j A), Centered x → f.map j x ∈ q.set j A := by
  exact Sat.dispatch h (Sat.splits o σ) (Sat.turning o σ) (Sat.compact o X)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
