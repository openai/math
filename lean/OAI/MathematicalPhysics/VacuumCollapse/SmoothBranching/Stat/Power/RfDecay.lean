module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierOperator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI

/-!
# Radial leakage

Shared between vertex and energy estimates. Decay of matrix entries
off the radial diagonal. Restricting to such entries gives smoothing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra
open scoped FastInstances

variable {n : ℕ} {I J : Type} {b : Budget}

abbrev mass (k : Λ n × I) : ℝ := brk (freq k.1)

lemma mass_pos (i : Λ n × I) : 0 < mass i := brk_pos _

/-- Smoothing at the stated budget. -/
def Hush (b : Budget) (T : Hy (FOp n I J)) : Prop :=
  ∀ m : ℝ, OrdOp b m T

def Radial (k l : Λ n) : Prop :=
  brk (freq k) < 2 * brk (freq l) ∧ brk (freq l) < 2 * brk (freq k)

/-- Smoothing off the factor-two radial diagonal. -/
def Decay (b : Budget) (T : Hy (FOp n I J)) : Prop :=
  ∀ (k : Hy (Λ n × J)) (i : Hy (Λ n × I)), Ev (¬Radial k.1 i.1) →
    ∀ D r : ℝ, ‖mat T k i‖ * sob D (k.1-i.1) ≲[b] vsob r i

theorem mass_le_of_twice {k : Hy (Λ n × J)} {z : Hy ℝ}
    (h : Ev (mass k ≤ 2 * z)) : mass k ≲[b] z :=
  .trans (.of_le (.of_forall (mass_pos _).le) h) (.mul_left (.const _) .rfl)

theorem radial_self (k : Λ n) : Radial k k :=
  have h := (two_mul (brk (freq k))).symm ▸ lt_add_of_pos_right (brk (freq k)) (brk_pos (freq k))
  ⟨h,h⟩

theorem far_radial {k : Hy (Λ n × J)} {i : Hy (Λ n × I)}
    (h : ¬ mass k ≐[b] mass i) : Ev (¬Radial k.1 i.1) :=
  ev_not.mpr fun e => h ⟨mass_le_of_twice (e.mono fun g => g.1.le),
    mass_le_of_twice (e.mono fun g => g.2.le)⟩

theorem Decay.scrap [Fintype I] [Fintype J]
    {T U : Hy (FOp n I J)} (h : Decay b T)
    (rows : ∀ s, Ev (ByRows (vsob s) U))
    (off : ∀ (k : Hy (Λ n × J)) (l : Hy (Λ n × I)), Ev (mat U k l ≠ 0) →
      ‖mat U k l‖ ≲[b] ‖mat T k l‖ ∧ Ev (¬Radial k.1 l.1)) :
    Hush b U := by
  refine fun r => .of_mat_decay rows fun k l D => ?_
  by_cases z : Ev (mat U k l = 0)
  · exact .of_abs_le (z.mono fun e => by simp [e])
  obtain ⟨c,rad⟩ := off k l (ev_not.mpr z)
  exact (c.mul .rfl).trans (h k l rad D r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Power
