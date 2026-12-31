module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Length and direction estimates for two vectors

The normalization estimate often comes up in converting estimates on
momenta to estimates on ray directions. Only one of the two vectors
needs a lower bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom

set_option autoImplicit false

public section
open scoped Dominance

variable {n : ℕ} {G : Gauge} {x y : ℋ (X n)} {r : ℋ ℝ}

theorem len_sub_len (d : G.Dom (x - y) r) : G.Dom (len x - len y) r := /-impl-/
  d.len.mono_left (.all ((abs_len_sub_len_le x y).trans (le_abs_self _)))

theorem bearing_right (d : G.Dom (x - y) r) (lo : G.Dom (1 : ℋ ℝ) (len y)) :
    G.Dom ((len x)⁻¹ • x - (len y)⁻¹ • y) r := /-impl-/ by
  have eq (z : X n) : StableAttractors.len z • (StableAttractors.len z)⁻¹ • z = z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [smul_smul, mul_inv_cancel₀ (len_ne_zero.mpr hz), one_smul]
  have w : G.Dom x (StableAttractors.len x) := .of_len .refl
  have h : G.Dom ((StableAttractors.len x - StableAttractors.len y) • (StableAttractors.len x)⁻¹ • x) r := by
    dominance only [w, d.len_sub_len]
  have diff : G.Dom (StableAttractors.len y • ((StableAttractors.len x)⁻¹ • x - (StableAttractors.len y)⁻¹ • y)) r :=
    (d.sub h).congr (.all (by intro; rw [smul_sub, sub_smul, eq, eq]; abel))
  dominance only [diff, lo]

theorem bearing_left (d : G.Dom (x - y) r) (lo : G.Dom (1 : ℋ ℝ) (len x)) :
    G.Dom ((len x)⁻¹ • x - (len y)⁻¹ • y) r := /-impl-/ by
  have h : G.Dom (y - x) r := d.neg.congr (.all (neg_sub ..))
  exact (h.bearing_right lo).neg.congr (.all (neg_sub ..))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom
