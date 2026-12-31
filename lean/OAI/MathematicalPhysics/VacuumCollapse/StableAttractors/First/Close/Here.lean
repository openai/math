module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Ultra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.PrincipalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Pulse

-- internal

/-!
# Macro symbol and operator decomposition

Here we use Solve decomposition (`L_eq_op`) with coefficients controlled in
the standard regime. See `L_sub` for the bound on subleading terms.
We also record a slow estimate on macro gas.

Coefficient results from `Close.Pulse` behind a narrow interface here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

attribute [local instance] Run.curr

open Solve
open scoped Matrix.Norms.Elementwise

variable [Cut] [Run] {u : ℋ (X 4)}

open scoped StableAttractors.Price

theorem G (hu : Here u) : Full 1 (Red.G (wheel u)) 1 := /-impl-/
  hu.bg_G

theorem principal_symbol (hu : Here u) :
    (DSS.standard N.g).S 2 1 (unc u) ∧
    Ev (Reality per (unc u)) := /-impl-/
  ⟨hu.unc_S, hu.background.echo.mono Echo.principal⟩

theorem sub_symbol (hu : Here u) :
    (DSS.standard N.g).S 1 1 (leftSub (bg u) (bg u)) ∧
    Ev (Reality per (leftSub (bg u) (bg u))) := /-impl-/
  ⟨hu.sub_S, hu.background.echo.mono fun h => h.leftSub h⟩

theorem zero_symbol (hu : Here u) :
    (DSS.standard N.g).S 0 1 (leftZero (bg u) (bg u)) ∧
    Ev (Reality per (leftZero (bg u) (bg u))) := /-impl-/
  ⟨hu.zero_S, hu.background.echo.mono fun h => h.leftZero h⟩

theorem temporal (hu : Here u) :
    Ev (∀ x, x ≠ 0 → Temporal (bg u x)) :=
  (hu.banked.room 1).mono fun h => h.temp

theorem unc_order (hu : Here u) : MatOrder 2 1 (unc u) :=
  .of_standard hu.principal_symbol.1 hu.principal_symbol.2

theorem unc_sharp (hu : Here u) : Sharp rapid 2 1 (unc u) :=
  .of_standard hu.principal_symbol.1

variable {v : ℋ Met} {t : ℝ} {r : ℋ ℝ}

theorem unc_bound (hu : Here u)
    (hreg : Ev (Gear.Has per 20 v)) (hv : H (t+2) v r) :
    H t (op (unc u) v) r :=
  hu.unc_order.bound_one ok2_20 hreg hv

/-- First-order remainder after removing the principal operator. -/
theorem L_sub (hu : Here u)
    (hreg : Ev (Gear.Has per 20 v)) (hv : H (t+1) v r) :
    H t (L u v - op (unc u) v) r := by
  have o := MatOrder.of_standard hu.sub_symbol.1 hu.sub_symbol.2
  have l := MatOrder.of_standard hu.zero_symbol.1 hu.zero_symbol.2
  apply ((o.bound_one (by unfold DSS.Ready; price) hreg hv).add
    (l.bound_one (by unfold DSS.Ready; price) hreg (hv.lower priced))).congr
  evt [hu.temporal, hreg] with hg hf
  unfold L unc
  rw [L_eq_op hg hf, add_assoc, add_sub_cancel_left]

theorem L_bound (hu : Here u)
    (hreg : Ev (Gear.Has per 20 v)) (hv : H (t+2) v r) :
    H t (L u v) r :=
  ((hu.L_sub hreg (hv.lower priced)).add (hu.unc_bound hreg hv)).congr
    (.all (sub_add_cancel _ _))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Here
