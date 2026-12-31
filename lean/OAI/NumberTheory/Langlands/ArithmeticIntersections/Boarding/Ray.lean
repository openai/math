module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Port
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReverseWindow

/-!
# Bundled emitter lanes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

/-- A lane with bundled objects. -/
structure Ray (T : ℝ → R.Bundle) where
  X : ℝ → R.Bundle
  ev (w : ℝ) : Mor (X w).obj (T w).obj
  rad (p : Nat.Primes) (u w : ℝ) : Mor (X w).obj (X u).obj

namespace Ray

variable {T : ℝ → R.Bundle} (X : Ray T)

@[implicit_reducible] def lane : Lane (fun w => (T w).obj) :=
  ⟨fun w => (X.X w).obj, X.ev, X.rad⟩

variable {R' : Arith} (r : Reversal R R')

/-- Reversed lane. -/
@[implicit_reducible] def port : Port (fun w => r.bundle (T w)) where
  X w := r.bundle (X.X w)
  ev w := r.map _ _ (X.ev w)
  rad p u w := r.map _ _ (X.rad p u w)

variable {r} {ν : R.Place} {ν' : R'.Place} (h : r.Reflects ν ν')

include h in
theorem clear {ρ q} (hx : X.lane.Good ν ρ q) : (X.port r).Clear ν' q where
  broad {a b} le := by
    filter_upwards [hx.broad (neg_le_neg le)] with w hw
    rw [port, ← h.windowMap_map (neg_add_cancel b) (neg_add_cancel a)]
    exact h.windowMap_epic _ _ _ _ _ hw
  away {a b _ _} le hu := by
    rw [port, ← h.windowMap_map (neg_add_cancel b) (neg_add_cancel a)]
    exact h.windowMap_isIso _ _ _ _ _ (hx.iso hu (neg_le_neg le))

open Reversal.Reflects

theorem crosses (Y : Ray T) {a b c d} {f} (hf : X.lane.Crosses Y.lane ν a b f)
    (ad : a + d = 0) (bc : b + c = 0) :
    (Y.port r).Crosses (X.port r) ν' c d
      (fun w => h.windowMap ad bc (X.X w) (Y.X w) (f w)) where
  ev hw := by
    dsimp only [port]
    rw [← h.windowMap_map ad bc, ← h.windowMap_map ad bc, ← windowMap_seq]
    exact congrArg _ (hf.ev hw)
  rad p _ _ hw := by
    dsimp only [port]
    rw [← h.windowMap_map ad bc, ← h.windowMap_map ad bc, ← windowMap_seq,
      ← windowMap_seq]
    exact congrArg _ (hf.rad p hw)

end Ray

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
