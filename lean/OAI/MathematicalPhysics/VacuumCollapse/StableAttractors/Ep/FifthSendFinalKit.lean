module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFinalKitDefs
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPass
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Check
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

-- end internal

/-! # Identification of the sender-zone gates -/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

open Fifth
open scoped Accelerate

namespace WireStation

variable [Epoch]

lemma block {i : ℋ Fibre} (hi : Ev (i ∈ fibres)) : Installed (fibreBlock i) := by
  have h : Installed senderBuild := installed_sender.sub (by
    evt [Wire.layout] with e
    exact e.ge)
  exact Installed.item (L := fibreBlock) h hi

lemma law [Ladder] {i : ℋ Fibre} (hi : Ev (i ∈ fibres)) : FinalLaw i where
  screen := Wire.screen i
  signal := Ev.all (Wire.signal i)
  out := Ev.all (Wire.out i)
  valid _ := Wire.token_valid i _
  installed hj := Installed.item (L := fun j => (senderToken i j).layout)
    (Installed.left (block hi)) hj

lemma final [Assembled] [Ladder] (hp : ∀ t : ℋ Token, Token.Valid t → Token.Pass t) :
    FinalKit where
  layout := Wire.layout
  law := law
  sender_cases := by
    intro g b hg hz
    have h : Ev (g ∈ senderBuild) := by
      evt [Wire.layout, in_sender hg hz] with e h
      rwa [← e]
    simp only [senderBuild, fibreBlock, Multiset.mem_sum, Multiset.mem_add,
      Multiset.mem_singleton, Ev.exists_iff, Ev.and_iff, Ev.or_iff] at h
    obtain ⟨i, hi, (⟨j, hj, h⟩ | h)⟩ := h
    · have a : Ev (∃ n < (senderToken i j).line.count,
          g = ((senderToken i j).line.hop n).gate) := by
        evt [hz, h, (hp _ (Wire.token_valid i j)).hops] with hz h k
        exact k _ h (by simp [hz, Zone.Supply])
      simp only [Ev.exists_iff, Ev.and_iff] at a
      obtain ⟨n, hn, e⟩ := a
      refine ⟨i, hi, ?_, .inr ⟨j, hj, n, hn, e⟩⟩
      evt [hz, e] with hz e
      rw [e, Relay.Hop.zone] at hz
      exact Zone.send.inj
        (((senderToken i j).line.station_zone (Nat.succ_pos n)).symm.trans hz)
    · refine ⟨i, hi, ?_, .inl h⟩
      evt [hz, h] with hz h
      rw [h] at hz
      exact Zone.send.inj hz

end WireStation

-- end internal

/-- Final gate geometry, token installation, and enumeration of sender gates. -/
public theorem finalKit : Usually FinalKit := /-impl-/ by
  generic e =>
    have : Assembled := demand% assembled
    have : Ladder := demand% ladder
    exact WireStation.final (demand% Token.pass)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
