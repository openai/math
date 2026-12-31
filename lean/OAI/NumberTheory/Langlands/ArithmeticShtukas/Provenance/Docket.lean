module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Via
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise

/-!
The preferred roll in year geography. Approval by campaign.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {I : Type} {S : Theme I} {U : UFrame I}

/-- Desks for the given campaign, palette, tempo band. -/
def docket (A : S.Patch) (β : TempoBand U) (F : Face) : Roll S U :=
  fun d m => β.Over d F ∧ A.OK d m

variable {K : Ac.{0}} [Tensor K] {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {A : S.Patch} {F : Face}

theorem validDocket (h : x.Sunrise β p s A F) :
    ValidRoll (docket A β F) x p s F :=
  fun a => ⟨a.1.toUnder, h.age a.1 a.2⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
