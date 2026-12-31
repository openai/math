module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CloseInlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.StatVert

/-!
# Perturbative packet iteration: definitions

Operator terms are kept real-linear, using Hamel extensions in `Vert`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

abbrev MOp := Met →ₗ[ℝ] Met

/-- Frequency exponent I below the hard frequency. -/
@[expose] def Iexp : ℝ := 1 - 1e-10

@[expose] def cut [Trial] (e : ℝ) : ℕ :=
  DSS.index (freq ^ e)

/-- Sum adaptive metric variations through the cut at e. -/
@[expose] def baseAt [Trial] (e : ℝ) (p : Inlet) : Met :=
  ∑ j ∈ Finset.range (cut e + 1), p.piece j

@[expose] def base [Trial] (p : Inlet) : Met :=
  baseAt Iexp p

/-- Perturbation for radiation with mass M and insertion w. -/
@[expose] def KOp (g : Met) (M : MOp) (w : Met) : MOp :=
  (2:ℝ) • Tay.Qop g w + (3:ℝ) • Tay.Top g w w + M

/-- Quadratic vertex including the lower insertion from T. -/
@[expose] def Qw (g w : Met) : Met →ₗ[ℝ] MOp :=
  Tay.Qop g + (3:ℝ) • Tay.Top g w

/-- Picard iteration for L+K with right solver R for L. -/
def pert : ℕ → MOp → MOp → MOp
  | 0, _, _ => 0
  | n+1, R, K => R ∘ₗ (LinearMap.id - K ∘ₗ pert n R K)

theorem pert_zero (R K : MOp) : pert 0 R K = 0 := by rw [pert]

theorem pert_succ_apply (n : ℕ) (R K : MOp) (f : Met) :
    pert (n+1) R K f = R (f - K (pert n R K f)) := by
  rw [pert]
  rfl

/-- A fixed number of iterations for equation error improving by 1000 powers. -/
def steps : ℕ :=
  -- Keep the huge numeral from ever reducing (even during kernel replay).
  Classical.choose (show ∃ n : ℕ, n = 10^16 from ⟨_, rfl⟩)

theorem steps_eq : steps = 10^16 :=
  Classical.choose_spec (show ∃ n : ℕ, n = 10^16 from ⟨_, rfl⟩)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
