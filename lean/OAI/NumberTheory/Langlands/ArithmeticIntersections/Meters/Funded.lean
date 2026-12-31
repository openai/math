module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Orchestra.BoilOff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Finance
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Payout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Funded.GalaInputs

/-!
# Comparison input to the Gala
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements
open scoped PF.PrimeCentral

lemma funded [VerticalSystem] [EvalRank] [BT.AptAPI.{0}] [HaveSun]
    [TestAPI] [PF.SourceTheorem] [Decks.StereoAPI]
    (sing : ∀ C : Ac.{0}, ∀ [Abel C] [TauDepth C], BFSingAPI C)
    (loc : ∀ R, LocalSingAPI R)
    (ent : ∃ S, Entropy.Comparison.Theorem S) :
    Funded := by
  constructor
  intro _
  obtain ⟨S,T⟩ := ent
  refine ⟨S,?_⟩
  intro B _ _ _ _ _ _ d rd E two
  have : ∀ p, BFSingAPI (B.prime p).Tors := fun _ => sing _
  have := loc B.R
  have b : Office.Boiler d := fun _ _ _ g => Office.Orchestra.boiling g rd
  intro s x
  exact (b.returns rd).comparison T rd two x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
