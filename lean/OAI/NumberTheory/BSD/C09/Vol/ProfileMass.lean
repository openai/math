module

public import OAI.NumberTheory.BSD.C09.Vol.Profile
public import OAI.NumberTheory.BSD.C09.Wave.Moments

/-! # Mass accounting across wave realization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C09.Edges

variable {ι : Type} [Fintype ι] (P : WGraph ι) {G : PhaseGroup}

theorem mass_profile (h : G.Standard) : (P.profile G).mass = P.mass := by
  funext i
  simp [mass, WaveSum.mass_profile _ h]

theorem width_profile (h : G.Standard) : (P.profile G).width = P.width := by
  funext _
  simp [width, mass_profile _ h]

theorem eff_profile (h : G.Standard) : (P.profile G).eff = P.eff := by
  funext _
  simp [eff, mass_profile _ h]

end OAI.NumberTheory.BSD.C09.Edges
