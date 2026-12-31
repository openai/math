module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Laser gains and passive labels

The `d`-pole experiment augments the scalar power knob with a matrix of
fine-tuning gains. In particular we can still compare along a path out of
zero power, using the old outer-circle test.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Power and matrix gains -/

/-- Real matrix (row then column); sup norm. -/
abbrev Mat (d : ℕ) := Fin d → Fin d → ℝ

/-- Power and fine tuning. -/
abbrev Pot (d : ℕ) := ℝ × Mat d

/-- The target multiplier in shrinking time. -/
def sun (P : ℝ) := Real.exp (2*P)

/-- Disk of twists for the bordered tests. -/
def Window (P : ℝ) (z : ℂ) : Prop :=
  ‖z - sun P‖ ≤ sun P / 4

/-! ## Radius estimates for the pole window -/

section
namespace Window

theorem sun_pos (P : ℝ) : 0 < sun P := Real.exp_pos _

variable {P : ℝ} {z : ℂ}

theorem center (P : ℝ) : Window P (sun P) := by
  rw [Window, sub_self, norm_zero]
  exact div_nonneg (sun_pos P).le (by norm_num)

theorem norm_sun (P : ℝ) : ‖(sun P : ℂ)‖ = sun P :=
  (Complex.norm_real _).trans (Real.norm_of_nonneg (sun_pos P).le)

private theorem triangle (P : ℝ) (z : ℂ) :
    |‖z‖ - sun P| ≤ ‖z - sun P‖ := by
  simpa only [norm_sun] using abs_norm_sub_norm_le z (sun P : ℂ)

theorem outer_far (h : 2 * sun P ≤ ‖z‖) : sun P / 8 ≤ ‖z - sun P‖ := by
  refine le_trans ?_ (le_trans (le_abs_self _) (triangle P z))
  linarith [sun_pos P]

theorem norm_le_double (h : Window P z) : ‖z‖ ≤ 2 * sun P := by
  have := (le_abs_self _).trans ((triangle P z).trans h)
  linarith [sun_pos P]

theorem norm_higher (h : Window P z) (hP : 1 ≤ P) :
    Real.exp (1.5 * P) < ‖z‖ := by
  have hlt : Real.exp (1.5 * P) < 3/4 * sun P := by
    rw [← div_lt_iff₀ (sun_pos P), sun, ← Real.exp_sub,
        show 1.5 * P - 2*P = -(0.5*P) by ring]
    rw [Real.exp_neg, ← one_div, div_lt_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (0.5 * P), hP]
  have := (neg_le_abs _).trans ((triangle P z).trans h)
  linarith only [this, hlt]

theorem norm_high (h : Window P z) (hP : 1 ≤ P) :
    Real.exp (1.1 * P) < ‖z‖ :=
  lt_trans (Real.exp_lt_exp.mpr (by linarith)) (h.norm_higher hP)

theorem norm_big (h : Window P z) (hP : 1 ≤ P) : 1 < ‖z‖ :=
  (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hP))).trans
    (h.norm_high hP)

theorem isCompact (P : ℝ) : IsCompact {z | Window P z} := by
  simp_rw [Window, ← dist_eq_norm_sub]
  exact isCompact_closedBall _ _

end Window
end

/-!
## Passive labels

Nodes not participating as laser devices in the shrinking controller.
Sensors and actuators support probes bordering the pole test. Windows support
the paired experiments (reading, sending) for illumination. In the
ideal limit, window (i,j) observes component i of the pole-state vector
and induces response in component j of the actuator vector.
-/

abbrev Passive (d : Nat) := Fin d ⊕ Fin d ⊕ (Fin d × Fin d)

namespace Passive

variable {d : Nat}

@[match_pattern] abbrev sensor (i : Fin d) : Passive d := .inl i
@[match_pattern] abbrev act (i : Fin d) : Passive d := .inr (.inl i)
@[match_pattern] abbrev win (p : Fin d × Fin d) : Passive d := .inr (.inr p)

end Passive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
