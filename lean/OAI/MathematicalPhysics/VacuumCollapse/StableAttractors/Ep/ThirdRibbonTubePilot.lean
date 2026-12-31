module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder

/-!
# A certificate on the nominal ruling

This combines information on the exact stationary ray and
clearance information (tested on entire halos).
`Pilot`: the rail itself is traced by the `Launch`; through
`mast + 2` present in deep coordinates with negative compact
longitudinal momentum. `Pins`: clearance at all input query
points of a `Reed`. The certificate will be used to launch
on any loom satisfying those input hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ribbon Wedge Cyl
open Set

variable [Epoch]

/-- Use stationary master reference even for the inner launch:
on the inner region in play, this agrees with the station. -/
def nomLoom : ℋ Loom :=
  { baseLoom with G := baseMaster }

namespace Rail

def nominal [Cur] (A : Rail) : Launch := A.launch nomLoom

abbrev zed [Cur] (A : Rail) (t : ℝ) := A.nominal.Z t A.key

variable (A : ℋ Rail)

/-- Times for querying. -/
abbrev At (t : ℋ ℝ) := Ev (t ∈ Icc A.c.s.lo A.c.hi)

/-- Times for estimating. -/
def Reach (t : ℋ ℝ) := ∃ u : ℋ ℝ, At A u ∧ Fleck t u

structure Pilot : Prop where
  lo : K.g.Dom A.c.s.lo 1
  hi : ordinary.Dom A.c.hi 1
  mast : ordinary.Dom A.mast 1
  order : Ev (A.c.s.lo ≤ A.mast ∧ A.mast ≤ -3 ∧ 0 ≤ A.c.hi)
  rates : Ev (A.c.s.κ = rates.κ ∧ A.c.s.α = αs rates)
  width : Ev (0 < A.c.s.ℓ ∧ RX ≤ A.c.s.ℓ⁻¹)
  line (t : ℋ ℝ) (ht : At A t) :
    Ev (A.nominal.E t A.key + A.c.offset = A.line t)
  runs (t : ℋ ℝ) (ht : Reach A t) : Ev (A.nominal.Runs t A.key)
  radius (t : ℋ ℝ) (ht : Reach A t) :
    ∃ r : ℝ, r < 1.5 ∧ Ev (rad (A.nominal.E t A.key) ≤ r)
  inner (t : ℋ ℝ) (ht : Reach A t) (he : Ev (t ≤ 0)) :
    Ev (rad (A.nominal.E t A.key) ≤ 0.6)
  deep (t : ℋ ℝ) (ht : Reach A t) (he : Ev (t ≤ A.mast + 2)) :
    Ev (A.nominal.Deep t A.key ∧ (A.zed t).2 0 < 0) ∧
    ordinary.Dom (A.zed t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) ((A.zed t).2 0)

/-- A warm inner query point in absolute master. -/
def Dry (y : ℋ (X 4)) :=
  Ev (rad y ≤ 0.6) ∧
    (let z : ℋ (X 4) := baseLoom.back y
     Ev (z ∈ (drum 100).wedge) ∧
     K.g.Dom (1 : ℋ ℝ) ‖(drum 100).rel z‖)

/-- A cold query point in absolute comoving. -/
def Iced (x : ℋ (X 4)) :=
  Ev (A.toAligned x ∈ Spool.plain.slow.active ∩ (drum 100).punct) ∧
  K.g.Dom (depth rates A.c.center (x 0)) ((drum 100).ρ (A.toAligned x))

/-- Ensures that at every query for `Reed.Reads` we can control stationary data. -/
structure Pins (t : ℋ ℝ) : Prop where
  warm : ¬ Frost A t → ∀ y : ℋ (X 4), Fleck y (A.line t) → Dry y
  cold : Frost A t → ∀ x : ℋ (X 4), Fleck x (X.cons (t + A.c.center) A.key.1) → Iced A x

structure InnerPilot : Prop extends Pilot A where
  pins (t : ℋ ℝ) (ht : At A t) : Pins A t

structure OuterPilot : Prop extends Pilot A where
  pins (t : ℋ ℝ) (ht : Ev (t ∈ Icc A.c.s.lo 0)) : Pins A t

end Rail

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
