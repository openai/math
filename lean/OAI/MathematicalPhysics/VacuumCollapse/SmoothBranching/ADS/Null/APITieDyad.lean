module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror

/-!
# Spectral dyads for the critical null-geometric estimates

Full-frequency dyads for slots of the action (cf. ADS Xflat).
They are reflection-averaged so each cutoff preserves the wall
symmetry. There is also an overflow option, to work with a finite
dyad list and still have an exact partition of unity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Years Action

/-- Low pass profile, 1 on `[-1,1]` and 0 outside `(-2,2)`. -/
def bumpLow (x : ℝ) : ℝ := Real.smoothTransition (2 - x ^ 2)

/-- Unit band profile. -/
def bumpBand (x : ℝ) : ℝ := bumpLow x - bumpLow (2 * x)

/-- State cutoff with mirrored profile in (full, temporal) frequencies. -/
def cutOp [Period] (f : ℝ → ℝ → ℝ) : COp Ix.State Ix.State :=
  let X : COp Ix.State Ix.State :=
    MatOp.diag fun i => f (lam i.1) (tau i.1.1)
  let r := reflectState .wall
  (2 : ℂ)⁻¹ • (X + r ⊚ X ⊚ r)

/-- Spectral annular cutoff. -/
def cut [Period] (p : ℝ) : COp Ix.State Ix.State :=
  cutOp fun l _ => bumpBand (l / p)

/-- Annular with an additional temporal high-pass. -/
def cutT [Period] (p : ℝ) : COp Ix.State Ix.State :=
  cutOp fun l t => bumpBand (l / p) * (1 - bumpLow (64 * t / p))

variable [Request] [Design] [Moment]

/-- Number of dyads through `m⁻¹⁰`, starting at 1. -/
def dyadCount : ℕ :=
  ⌊Real.log (m ^ (-10 : ℝ)) / Real.log 2⌋₊ + 1

def dyads : Finset ℝ :=
  (Finset.range dyadCount).image (fun n => 2 ^ n)

/-- Overflow marker, the next dyad after the last one. -/
def overflow : ℝ := 2 ^ dyadCount

def allBands : Finset ℝ := insert overflow dyads

/-- Ordinary dyadic cutoff, except at `overflow` where it is a high-pass. -/
def cutTop (p : ℝ) : COp Ix.State Ix.State :=
  if p = overflow then cutOp fun l _ => 1 - bumpLow (2 * l / p)
  else cut p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
