module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Exponent bookkeeping for Splice

Throughout a splice we work at frequency exponent `m`. Around the ports
we use block scaling to get sharp bounds: the blocks have charges with
exponents `duty` (multiples of `bill`), strictly increasing. In physical-field
estimates we can pay several bills, but need to preserve slope `m + O(a)`.
Here also the `fees` tactic, packaging commonly used exponent facts to
make easy linear arithmetic goals almost perfunctory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open Run
open Ep (K)

variable [Epoch] {R : Region} {k : Shape} (s : Stage R k)

namespace Stage

/-- Cost exponent budget unit. -/
@[price_unfold] def bill : ℝ := surge * (Ep.a + s.x)

/-- Slope sufficient including ultra-thin cutoffs, optical coordinate changes, etc. -/
@[price_unfold] def slope : ℝ := s.m + coarse

theorem rates :
    0 < δ ∧
    1000 * δ < R.soft ∧
    R.base < Ep.a ∧
    R.base/2 ≤ s.m ∧ s.m ≤ s.x ∧
    Ep.a * 0.8 ≤ s.h ∧ s.h ≤ Ep.a * 0.98 ∧
    10^12 * (Ep.a + s.x) < s.bill ∧
    10^6 * s.bill < ticket * (Ep.a + s.x) ∧
    coarse < ticket * Ep.a := by
  have := s.ladder
  have ord := region_rates R
  have hx : 0 < Ep.a + s.x := by price only [ord, s.floor]
  refine ⟨ord.1, ord.2.1, ord.2.2, s.range.1, s.range.2, s.hGe, s.hLe, ?_, ?_, ?_⟩ <;>
    price only [hx]

end Stage

/-- Solve linear rate arithmetic in a stage using no local hypotheses,
plus the given facts (use unfolded style; e.g. `cost`, not `s.scene.c`). -/
scoped syntax &"fees" term:max (" [" term,* "]")? : tactic

macro_rules
| `(tactic| fees $s $[[$hs,*]]?) => do
  let xs := hs.map (·.getElems) |>.getD #[]
  let fs := #[(← `(Stage.rates $s))] ++ xs
  `(tactic|
    (dsimp (config := {failIfUnchanged := false}) only [Stage.scene, Window.Scene.strip]
     price -lex -nonlinear only [$fs,*]))

namespace Stage

lemma bill_pos : 0 < s.bill := by fees s

/-- Block cost exponent. -/
def duty (b : k.Pair) : ℝ := s.bill * (level b : ℝ)

theorem charge_mag (b : k.Pair) : K.Mag (s.duty b) (charge s.x b) :=
  K.pow_mag _

theorem duty_ge (b : k.Pair) : s.bill ≤ s.duty b := by
  unfold duty
  have : 1 ≤ level b := Nat.succ_pos _
  price only [s.bill_pos, this]

theorem duty_le (b : k.Pair) : s.duty b ≤ 6 * s.bill := by
  unfold duty
  have : ∀ i : k.Pair, level i ≤ 6 := by cases k <;> decide
  price only [s.bill_pos, this b]

theorem duty_gap {b c : k.Pair} (h : b < c) : s.duty b + s.bill ≤ s.duty c := by
  unfold duty
  have : ∀ i j : k.Pair, i < j → level i < level j := by cases k <;> decide
  price only [s.bill_pos, this b c h]

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Splice
