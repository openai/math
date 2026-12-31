module
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Gear
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Power
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Teeth
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Press
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Wheel.MomentProof
import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch.Thin

/-! # Star cube assembly -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

theorem gear : Gear := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ g
    exact ⟨g.power, g.poly, bite_of_power (fun {_} => g.loom.reg) g.power⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ L b good book all
  constructor
  · intro _ _ M _ c t
    obtain ⟨_, _, g⟩ := all M
    exact opens good book c t g.power (fun {_} => g.loom.reg) g.loom.pos
  intro M a _
  obtain ⟨P, _, g⟩ := all M
  exact ⟨_, _, thin P, fun c t =>
    pressure good L c t g.power (fun {_} => g.loom.reg) g.loom.pos g.moment⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
