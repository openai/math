module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Daybreak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Roster.Reprise

/-! # The epoch phase operation implementation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

namespace Make
open _root_.CategoryTheory CategoryTheory Roster

noncomputable def phaseImpl (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) : e.Phase hs :=
  fun k q A x =>
    if hx : x ∈ (single e hs k q A).leaves then
      (fixed_solar e hs (Bgt.orb_const Bgt.spark k) q A hx).choose
    else 𝟙 _

/-- Kernel seal, see `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.AccessAura`. -/
noncomputable opaque phaseSeal (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    {x : e.Phase hs // x = Make.phaseImpl e hs} :=
  ⟨_, rfl⟩

end Make
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
