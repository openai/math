module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cushion

/-!
# Choices in filling the cavity

Specification of the nominal fields before considering estimates.
`Corrects` sets a target for the supported nonlinear correction; `fixup`
is chosen per epoch to satisfy it when possible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open ER Cyl Set

variable [Epoch]

/-- Local settings. We omit forcing components negligible in powers. -/
def bg : ℋ Frozen :=
  ⟨((station.law .inner).freeze (gUNiceOn tuned)).a, 0, 0⟩

/-- Order for thin propagation. -/
@[price_unfold] def through := root + 230

/-- Uncorrected acceleration residual; already tiny on the wedge. -/
def remainder : ℋ TenF :=
  bg.F preg - flare

/-- Target acceleration for the template after correction; zero within the cavity. -/
def aim : ℋ TenF :=
  bg.F pretop - remainder

structure Supported (v : ℋ TenF) : Prop where
  smooth : Ev (COn ⊤ v (work 76))
  per : Ev (Periodic v Δ)
  zero : Ev (EqOn v 0 (wedge 76))

/-- Target on `work 76`. The important point is that we can prescribe
the acceleration up to tiny error (`-100 * theta`) at *high* orders,
working entirely with the well-behaved template. With one correction
we can then perturb the two raw fields in parallel. -/
structure Corrects (v : ℋ TenF) : Prop extends Supported v where
  band : (View.of K (work 76)).Band (through + 8) (2 * p) (-0.32 * a) v
  error : (View.of K (work 76)).Low through (-100 * theta)
    (bg.F (pretop + v) - aim)

def fixup : ℋ TenF :=
  @Classical.epsilon _ _ Corrects

/-- Criterion on a background to extend off the cylinder. -/
def Wide (g : ℋ TenF) (b : Ten ℝ) : Prop :=
  ∃ C : ℝ, b ∈ temporalShelf C ∧ Ev (∀ x ∈ work 76, ∀ r ∈ Icc (0 : ℝ) 1,
    b + r • (g x - b) ∈ temporalShelf C)

def wide (g : ℋ TenF) : Ten ℝ := Classical.epsilon (Wide g)

abbrev fringe : ℋ (X 4 → ℝ) := fog (work 68) (rimDelta ^ 2)

abbrev taper (g : ℋ TenF) : ℋ TenF :=
  fun x => wide @g + fringe x • (g x - wide @g)

/-- Fold with a buffer into a torus. -/
def globalize (g : ℋ TenF) : ℋ TenF :=
  taper @g ∘ foldX

def roughG : ℋ TenF := globalize (preg + fixup)
def roughT : ℋ TenF := globalize (pretop + fixup)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity
