module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.System
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Select
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Start
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Bound
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Proof
import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Error

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard GridRefinement

/-- **Grid theorem** (fuel in the sense of *Arithmetic estimates* is supplied via the range of
the engine argument). The grids have all standard sites. Constants uniform
in the rank and other downstream-fixed geometry. -/
theorem gridworks [Nonempty Arena] :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ᵂ M, ∀ [BandRules M], GridConditions c := by
  refine ⟨rate,rate_pos,?_⟩
  eventually M =>
  intro _ k hk
  obtain ⟨n,hn,s,cert⟩ := ‡select k hk
  refine ⟨s, fun e eq => ?_⟩
  subst k
  obtain ⟨b,g⟩ := ‡launch (cert e rfl) hk hn
  have m : b.Subgrid := ⟨‡center b, ‡build b (‡forks b)⟩
  obtain ⟨m,p⟩ := ‡finale b m (‡mute b m)
  exact ⟨m,p.trans g⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid
