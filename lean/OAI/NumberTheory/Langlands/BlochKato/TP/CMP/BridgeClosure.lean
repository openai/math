module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.BridgeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.SysAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.GapProof
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Bridge.Play.Laminate

/-!
# Closure: the bridge laws
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC


open Bridge

lemma bridgeAPI [SysAPI] : BridgeAPI := by
  constructor
  intro K _ _ _ _ _ _ _ _ E W B F A M b ν cred pos nn pos' elite tr reg rc rates bite room
  obtain ⟨r,valid⟩ := rates
  have l : Lights (F M) := Play.lights pos' (gaps r elite rc) reg bite
  constructor
  · intro L S h s α ha
    exact ⟨compact_local cred l L s ha, laurent_local cred l L s ha, disk_local cred l L s ha⟩
  · intro L book cubes bk S h s α ha
    have o := cubes.opens s ha
    let p : Play A α b S h :=
      ⟨L,s,ha,cred,book,
        Sys.palm_extend _ (book.chapter s ha).compact o.compactTrims pos o.compactInserts,
        blanket S, fun _ _ hv => by simp [hv], fun _ _ hv => by simp [hv]⟩
    exact ⟨p.scope,p.brittle pos' tr nn bite l bk room⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
