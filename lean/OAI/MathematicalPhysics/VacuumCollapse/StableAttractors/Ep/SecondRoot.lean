module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams

/-!
# Nominal roughness and parameters used to construct the stock

We shall have s near root + 1/2. This choice off integers simplifies
some index choices in the rendering theorem (V.G). Thus
`|s - 0.8 J| < 2` rather than `< 0.01`, sufficient for Theorems A–C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Epoch

section
variable [Epoch]

/-- Lower integer part of the nominal index. -/
def root : ℕ := (2 * J / 5) * 2 + 1

/-- Passage patch bound, chosen before α. -/
def nStar : ℕ := num 1500000

/-- Number of orders for subtraction in the strong alignment calculus.
Proportional to J; much larger than β J / (α p), much smaller than J. -/
def srcDepth : ℕ := ⌊(J : ℝ) * tiny 16500000⌋₊

theorem root_pos : 0 < root := Nat.succ_pos _

end

theorem early_root : Early 30000001 root :=
  (Early.num (show J_stage < _ by decide)).map (fun j => (2 * j / 5) * 2 + 1)

theorem early_srcDepth : Early 30000001 srcDepth :=
  ((Early.num (show J_stage < _ by decide)).map
    (fun j (t : ℝ) => ⌊(j : ℝ) * t⌋₊)).ap (Early.tiny (by decide))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
