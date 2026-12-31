module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

/-!
# Regularity budgets

A few helpers to simplify arithmetic on the regularity budgets throughout
Aug and elsewhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
section
namespace Source.Config
open scoped Price

open Aug

/-- The linear inequalities of `Ready`. -/
theorem stair_sizes (c : Config) [h : c.Ready] :
    10^20 ≤ c.M ∧ 10^20 * c.M ≤ c.count ∧ 10^20 * c.count ≤ c.N ∧
    10^20 * c.N ≤ c.D ∧ 10^20 * c.D ≤ c.r :=
  ⟨h.large, h.count, h.late, h.many, h.high⟩

/-- `budget c [extra, facts]`: use `price` with only the given facts plus
`Ready` linear inequalities. Unfold relevant definitions first, and
`norm_cast` in goal (so ENat goals via ℕ too). Optional second bracket
`budget c [facts] [defs]` listing extra definitions to unfold.
Optional trailing `via_enat` for more specific normalization (on goal,
pull back additions, etc. on ENat to ℕ) instead of `norm_cast` (which
can struggle with e.g. natural subtraction of a large numeral). -/
scoped syntax &"budget" term:max "[" term,* "]" ("[" ident,* "]")? (&"via_enat")? : tactic

macro_rules
  | `(tactic| budget $c [$hs,*] $[[$es,*]]? $[via_enat%$opt]?) => do
    let mut f ← `(stair_sizes $c)
    for h in hs.getElems do f ← `(And.intro $h $f)
    let es := (es.map (·.getElems)).getD #[]
    let cast ← if opt.isSome then
        `(tactic| try simp only [← ENat.natCast_zero, ← ENat.natCast_one, ← Nat.cast_ofNat (R := ℕ∞),
          ← ENat.natCast_add, ← ENat.natCast_mul, ← ENat.natCast_sub, ENat.natCast_le_natCast,
          ENat.natCast_lt_natCast, ENat.natCast_inj])
      else `(tactic| norm_cast)
    `(tactic|
      (have h := $f
       try dsimp only [W, moments, arity, work, workHi, high, mid, watch, forceReg, profileReg,
         Working, $[$es:ident],*] at h ⊢
       $cast:tactic <;> price only [h]))

variable (c : Config) [c.Ready]

/-- A common package for lighter tactics. -/
theorem wave_sizes :
    1000 ≤ c.W ∧ 10 * c.W ≤ mid c ∧ mid c + 10 ≤ c.r ∧ c.r ≤ forceReg c := by
  budget c []

theorem W_mid : c.W ≤ mid c := by budget c []

theorem two_W : (2 : ℕ∞) ≤ c.W := by budget c []

theorem arity_room : c.arity + 10 ≤ c.W := by budget c []

theorem arity_one_W : (c.arity : ℕ∞) + 1 ≤ c.W := by budget c []

end Source.Config
end

namespace Aug
open scoped Source.Config

open Source (Config)

variable {c : Config} {k : ℕ}

-- See also `work_working`, `workHi_working`.

theorem five_work : 5 ≤ work c := by unfold work; omega

theorem five_workHi : 5 ≤ workHi c := by unfold workHi; omega

theorem Working.five [c.Ready] (h : Working c k) : 5 ≤ k := by budget c [h]

end Aug

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
