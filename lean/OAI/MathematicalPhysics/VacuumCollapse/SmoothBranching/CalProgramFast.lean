module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DialBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastSeq

/-!
# Limiting readings: returning to ordinary parameters

We will use the following generic argument at assembly. The calibration runs
with widely separated scales. We can do the part after script input with a
script *also in the ultrapower*, but only need scripts standard at the level
of the generic station. To recover the prescription result with ordinary
parameters – still letting the script depend on the firmware – it suffices
that the firmware itself is fixed up to that level.

See Cal.Program for the parameters. Here we also impose the effectiveness
condition (`FastSeq`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

section
namespace Cal

open Ultra Param

class ProgramFast [Program] : Prop where
  a : Ev (FastSeq Program.script.a)
  b : Ev (FastSeq Program.script.b)

lemma prescribe [Device] [DeviceOK] (R : Firmware → Script → Prop)
    (h : ∀ [Program] [ProgramOK] [ProgramFast], Ev (R Device.fw Program.script)) :
    Ev (Device.fw.Valid ∧ ∀ s, Device.fw.Allows s → FastSeq s.a → FastSeq s.b →
      R Device.fw s) := by
  let P (f : Firmware) (s : Script) := f.Allows s → FastSeq s.a → FastSeq s.b → R f s
  -- Transfer through script universal quantifier.
  have run : Ev (∀ s, P Device.fw s) := by
    apply (DeviceOK.std_fw.map P).ev_forall.mpr
    intro s hs
    simp only [P, ev_imp]
    exact fun hr ha hb =>
      letI : Program := ⟨s⟩
      @h _ ⟨hs, hr⟩ ⟨ha, hb⟩
  exact DeviceOK.valid.and run

end Cal
end

lemma Firmware.Valid.exists_script {f : Firmware} (h : f.Valid) :
    ∃ s, f.Allows s ∧ FastSeq s.a ∧ FastSeq s.b := by
  refine ⟨⟨fun _ => f.lo, fun _ => 1, f.lo⟩, ?_, .const _, .const _⟩
  exact ⟨fun _ => ⟨le_rfl, h.width.le⟩, fun _ => ⟨by norm_num, by norm_num⟩, tendsto_const_nhds⟩

/-! ## Also allowing a band of κ's -/

namespace Cal

open Ultra

/-- What we want to achieve at each firmware. -/
class Prize where
  goal : Firmware → Prop

/-- To achieve a band, it suffices to achieve at this (ultrapower)
firmware. The firmware selector can use the prize predicate. -/
class Critical [Prize] [Device] : Prop where
  band : Ev (Prize.goal Device.fw) → DialBand Prize.goal

end Cal

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
