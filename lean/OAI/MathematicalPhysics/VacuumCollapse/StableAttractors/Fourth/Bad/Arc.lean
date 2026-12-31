module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# Geometry and clocks for release along ruling arcs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (H K)
open Set

/-- Closed-radius spacetime neighborhood of a parametrized ruling segment. -/
def tube (l : Ruling) (s e δ : ℝ) : Set (X 4) :=
  {p | ∃ t ∈ Icc s e, dist p (l.pt t) ≤ δ}

def cyl (p : X 4) : ℝ := p 0

/-- Scale providing room: bounded below by an inverse subpower. -/
def Room (δ : ℋ ℝ) : Prop := Ev (0 < δ) ∧ K.Lo 0 δ

/-- Power-close in spacetime. -/
def Touch (p q : ℋ (X 4)) : Prop := ∃ b < 0, K.Bd b (p - q)

/-- Halo of a segment (spacetime, so no exact time constraint). -/
def Hits (l : ℋ Ruling) (s e : ℋ ℝ) (p : ℋ (X 4)) : Prop :=
  ∃ t : ℋ ℝ, Ev (t ∈ Icc s e) ∧ Touch p (l.pt t)

variable [Epoch]

/-- A tilt that can be used as the longitudinal coordinate for an optical chart
near the segment. The spacelike condition on slices is imposed only as needed in an
application, and is **not** part of this condition. -/
structure Tilt (l : ℋ Ruling) (s e δ : ℋ ℝ) (T : ℋ (X 4 → ℝ)) : Prop where
  smooth : Ev (COn ⊤ T (tube l s e δ))
  low (p : ℋ (X 4)) (hp : Ev (p ∈ tube l s e δ)) : ordinary.Drift 50 T p (fun _ => 1) 1
  high (p : ℋ (X 4)) (hp : Ev (p ∈ tube l s e δ)) :
      ordinary.Drift ⊤ T p (fun _ => H.val ^ (1e-8 : ℝ)) 1
  forward : ∃ c : ℝ, 0 < c ∧ Ev (∀ t ∈ Icc s e,
      c ≤ fderiv ℝ T (l.pt t) (deriv l.pt t))

/-- Available clocks on a ruling segment. -/
def Dial (R : Region) (l : ℋ Ruling) (s e δ : ℋ ℝ) (T : ℋ (X 4 → ℝ)) : Prop :=
  Ev (T = cyl) ∨ (R ≠ .interior ∧ Tilt l s e δ T)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad
