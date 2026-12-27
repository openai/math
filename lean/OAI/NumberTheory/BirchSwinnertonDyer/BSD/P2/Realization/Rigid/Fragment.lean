module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Paint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Trek
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Slight

/-!
# Rigidity ingredients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Mask P3.Vol P3.Support P3.Precision
open scoped ENNReal
variable (R : Realization)

/-- Part of the real space made of lattice points in a controlled
ball (at parameter t), exact transfer with slight orbit. -/
structure Fragment (t : ℝ) (S : R.W.arch.obj.Part) : Prop where
  transfer : ∃ L : R.W.disc.Part, R.grid.a.Exact L ∧ S = L.image R.W.incl
  bound : S ≤ R.W.arch.ball (100*Real.exp t)
  orbit : ∀ g : R.Γ, ∃ h ∈ R.slight,
    R.archAction.toAction.partPerm g S = R.archAction.toAction.partPerm h S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rigid
