module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Layout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Packet.BlockProof

/-! # Paired differential: identities and estimates -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
open CategoryTheory

theorem Recipe.bounds (s : Scale) : Bounds s := by
  exact bounds_impl s

theorem Packet.blockLaws {C : Type*} [Category* C] [Preadditive C]
    (R : Packet C) {s : Scale} (h : R.FitsRange s) : R.BlockLaws s := by
  exact R.blockLaws_impl h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
