module
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeLens
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.MakeBatch
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CloseBatch
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Joint
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterLinear

/-! Slot assembly: choose the joint system where the lens and
all finite programs are realized, then apply cursor closure. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag

theorem slotTheory
    [Coh.Limit.Theory.{0}] [OuterTheorem.{0}]
    [MakeLens] [MakeBatch] [CloseBatches] : SlotTheory where
  provides := by
    intro _ W V _ _ _ _ _ Uj _ J _ δ _ _ G hG a r _ _ _ _ _
    obtain ⟨D, hd, ld, L, sL, lL⟩ := exists_joint_exp NW.ul V KB
    obtain ⟨o⟩ := OuterTheorem.exists_outer δ.toStrong L
    obtain ⟨N⟩ := (inferInstance : Nonempty (Rig δ.toStrong L r.Φ))
    obtain ⟨lens⟩ := MakeLens.make δ hG r o N
    exact CloseBatches.close lens.exterior (MakeBatch.make lens)

end OAI.NumberTheory.BSD.RADCOM.C10
