module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Branch

/-!
# A contract between dynamics and probability

A state has weighted moves and a phase. The synchronizing property is
axiomatized via relations `sync n`: higher ages `n` ensure more nearly
identical moves; after a synchronized move the age increases. Combining
this with two-step specification will allow us to solve a pressure
eigenproblem and the associated Poisson equation.

An observable `read a n x` approximates the score after `n` moves starting
in state `a` and driven by the sample `x ∈ [0,1]`. On each child interval
one passes to the child state after affine rescaling.

`force` is a quantitative nondegeneracy assumption; it gives positive
curvature of pressure and nonzero martingale asymptotic variance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat

set_option autoImplicit false
@[expose] public section
noncomputable section

structure Machine where
  state : Type
  inhabited : Nonempty state
  step : state → Branch state
  score : state → ℝ
  read : state → ℕ → ℝ → ℝ
  period : ℕ
  period_pos : 0 < period
  phase : state → ℕ
  phase_step : ∀ a i, i < (step a).size →
    phase ((step a).child i) % period = (phase a + 1) % period
  sync : ℕ → state → state → Prop
  /-- Two-step specification. Any two-step destination from `a` can be
  synchronized with some two-step destination from `b`. -/
  imitate (a b) : phase a % period = phase b % period →
    ∀ i < (step a).size, ∀ j < (step ((step a).child i)).size,
      ∃ i' < (step b).size, ∃ j' < (step ((step b).child i')).size,
        sync 0 ((step ((step a).child i)).child j) ((step ((step b).child i')).child j')
  size_eq {n a b} : sync n a b → (step a).size = (step b).size
  sync_child {n a b} : sync n a b → ∀ i < (step a).size,
    sync (n+1) ((step a).child i) ((step b).child i)
  widths : ∃ p : ℝ, 0 < p ∧ ∀ a i, i < (step a).size →
    (step a).width i ∈ Set.Icc p (1-p)
  score_step : ∃ C, ∀ a i, i < (step a).size →
    |score ((step a).child i) - score a| ≤ C
  fade : ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n a b, sync n a b →
    ∀ i < (step a).size,
    |(step a).width i - (step b).width i| ≤ C * θ ^ n ∧
    |(score ((step a).child i) - score a) - (score ((step b).child i) - score b)| ≤ C * θ ^ n
  read_zero : ∃ C, ∀ a x, x ∈ Set.Icc 0 1 → |read a 0 x - score a| ≤ C
  read_succ (a i) : i < (step a).size → ∀ n x, x ∈ Set.Icc 0 1 →
    read a (n+1) ((step a).into i x) = read ((step a).child i) n x
  force : ∃ C : ℝ, ∀ a n,
    ∃ x ∈ Set.Icc 0 1, ∃ y ∈ Set.Icc 0 1, (1/2:ℝ) * (n : ℕ) - C ≤ read a n x - read a n y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat
