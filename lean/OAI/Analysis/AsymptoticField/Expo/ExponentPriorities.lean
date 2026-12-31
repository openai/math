module

public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition


namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField.Expo

open SeparatedParameters

variable [p : Params]

/-! ## Through III gain -/

/-- Exponent for shear scale S. -/
abbrev shear : ℝ := p.B 700

/-- Exponent for slice frequency. -/
abbrev κ : ℝ := p.B 800

/-- Exponent for ratio of successive inverse pitches (RF `k`). -/
abbrev Wgap : ℝ := p.B 825

/-- Exponent for coarsest RF inverse pitch (`k` minimum). -/
abbrev Wtop : ℝ := p.B 835

/-- Upper bound on RF pitch frequency exponents (`k`, with separated parameters). -/
abbrev Wmax : ℝ := p.B 845

/-- Gain exponent: Λ = this × log T. -/
abbrev gain : ℝ := p.B 900

/-! ## Preparation and memory -/

/-- Exponent for inverse square root of the viscosity. -/
abbrev visc : ℝ := p.B 1000

/-- Exponent for memory parameter (spectator). -/
abbrev memSpec : ℝ := visc * p.S 905

/-- Exponent for preparation parameter (Ascent tier 230000). -/
abbrev cellExp : ℝ := visc * p.S 910

/-- Exponent for memory parameter (ordinary). -/
abbrev memOrd : ℝ := cellExp * 1e-5

/-- Exponent for launch depth Rs (nominal). -/
abbrev eulerDepth : ℝ := visc * p.S 920

/-- Exponent for preparation `crude` budget. -/
abbrev prepareIn : ℝ := visc * p.B 925

/-- Exponent for preparation `loose` budget. -/
abbrev prepareOut : ℝ := visc * p.B 928

/-! ## Widths in ages (not exponents) -/

/-- Active through this age for velocity recovery. -/
abbrev activeWidth : ℕ := p.K 1105

/-- Port width (ages through one more). -/
abbrev portWidth : ℕ := p.K 1120

end AsymptoticField.Expo

end

end OAI.Analysis
