module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthVariation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood

/-!
# Raw background (V E4)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background

set_option autoImplicit false

open Cyl ER

/-- Low-order linear solvability. Compared with the primitive
condition: reduced linearization, so no conservation required. -/
def Transverse (b : Background) : Prop :=
  ∀ f : TenF, COn ⊤ f (tube 1) → Periodic f b.L →
    ∀ v : Rates, ∃ h : TenF, COn 60 h (tube 1) ∧ Periodic h b.L ∧
      (∀ x ∈ tube 1, (b.law .inner).linF (b.g .inner) h x = f x) ∧
      linRates (b.G .inner) b.L b.mark (tensor h) = v

/-- Output of the reduction of a Primitive model; used in Rendering. -/
structure Raw (b : Background) (c : Source.Config) : Prop where
  good : b.Good c
  enhanced : b.Enhanced
  metric : b.Reg ↑(75*c.r/100 : ℕ)
  reg : b.RegPar ↑(74*c.r/100 : ℕ)
  transverse : b.Transverse

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background
