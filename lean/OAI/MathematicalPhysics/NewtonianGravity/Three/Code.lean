module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Tactic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cmd
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Encode

/-! # Encodings of elementary shear types and evaluation of lifted maps -/

public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open NC

variable {d : ℕ}

-- On the finite types, choice is immaterial.
instance : Encode (Shape d) := .finite
instance : Encode (Root d) := .finite
instance : Encode (Letter d) := .finite
instance : Encode (Cmd d) := .finite

universe u
variable {α : Type u}

/-- Ordering criterion for computational budgets. -/
@[expose] def Below : Mode → Mode → Prop
  | .nc, _ => True
  | .rate _, .nc => False
  | .rate r, .rate s => r ≤ s

@[refl] theorem Below.refl (m : Mode) : Below m m := by
  cases m <;> simp [Below]

theorem Below.nc (m : Mode) : Below .nc m := by cases m <;> trivial

theorem Below.trans {a b c : Mode} : Below a b → Below b c → Below a c := by
  cases a <;> cases b <;> cases c <;> simp [Below]
  exact le_trans

/-- The lift (either direction) can be evaluated in mode `m` (or any larger mode),
given input coordinates evaluable in that mode, even with further operands available. -/
@[expose, nc_pred]
def RunsLift (m : Mode) (C : Ctx α) (A : α → Lift d ℂ) : Prop :=
  ∀ ⦃β : Type u⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
    ∀ ⦃m' : Mode⦄, Below m m' →
    ∀ ⦃x : β → Pairs d ℂ × ℂ⦄, RunsR m' D x →
      RunsR m' D (fun b => (A (p b)).eval (x b)) ∧
      RunsR m' D (fun b => ((A (p b))⁻¹).eval (x b))

namespace RunsLift
open Filter

variable {m : Mode} {C : Ctx α} {A B : α → Lift d ℂ}

theorem congr (h : RunsLift m C A) (e : A =ᶠ[C.l] B) : RunsLift m C B := by
  intro β D p hp r hr x hx
  obtain ⟨h₁, h₂⟩ := h hp hr hx
  exact ⟨h₁.congr ((hp.tendsto.eventually e).mono fun _ hb => by dsimp only; rw [hb]),
    h₂.congr ((hp.tendsto.eventually e).mono fun _ hb => by dsimp only; rw [hb])⟩

@[nc] theorem one : RunsLift m C (fun _ => (1 : Lift d ℂ)) := by
  intro β D p hp r hr x hx
  simpa only [inv_one, Lift.eval_one] using And.intro hx hx

@[nc] theorem mul (hA : RunsLift m C A) (hB : RunsLift m C B) :
    RunsLift m C (fun a => A a * B a) := by
  intro β D p hp r hr x hx
  simp only [mul_inv_rev, Lift.eval_mul]
  exact ⟨(hA hp hr (hB hp hr hx).1).1, (hB hp hr (hA hp hr hx).2).2⟩

@[nc] theorem inv (h : RunsLift m C A) : RunsLift m C (fun a => (A a)⁻¹) := by
  intro β D p hp r hr x hx
  simpa only [inv_inv] using (h hp hr hx).symm

theorem mono {r : Mode} (h : RunsLift m C A) (hr : Below m r) : RunsLift r C A :=
  fun _ _ _ hp _ hr' _ hx => h hp (hr.trans hr') hx

end RunsLift
end OAI.MathematicalPhysics.NewtonianGravity.Three
