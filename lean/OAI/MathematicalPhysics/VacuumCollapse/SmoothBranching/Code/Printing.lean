module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodePress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeDecoderProfiles

/-!
# Printing the requests

`PrintingOK`: we can realize any feasible sequence of spectral requests
(singly or in families), using a single press.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code

set_option autoImplicit false

public section

noncomputable section

open Ultra Param CPU Cal Feas

variable [Device]

/-- Issuable payloads. We need one spectrum per macro, of size at most two;
it must be computable given the local calendar information (`SlotHere`),
at reader precision. -/
structure PayloadFEAS (g : Hy (ℤ → ℝ → ℂ)) : Prop where
  bound {a : Hy ℤ} : LateYear (cal.yearOfMacro a) → Ev (∀ q, ‖g a q‖ ≤ 2)
  comp [Session] {W : Work} {a : Var ℤ} : SlotHere W a →
    ∀ q : Var ℝ, Comp (plan .low) W q → Comp (plan .low) W (g a q)

variable [Press]

/-- Printing guarantee in one year. -/
abbrev PrintValid : Hy (Frames → (ℤ → ℝ → ℂ) → ℕ → Prop) :=
  fun f g y => f.Valid cal grid Press.aut Press.shape y
    (cal.h y ^ (40 * (A : ℝ))) g (grid.guardBit y)

/-- Choose a trajectory maximizing coverage of a tail of years. -/
def frames : Hy ((ℤ → ℝ → ℂ) → Frames) :=
  fun g => Classical.epsilon (fun f =>
    ∀ m, (∃ f', ∀ y, m ≤ y → PrintValid f' g y) → ∀ y, m ≤ y → PrintValid f g y)

class PrintingOK : Prop where
  valid {g : Hy (ℤ → ℝ → ℂ)} : PayloadFEAS g →
    ∀ {y : Hy ℕ}, LateYear y → Ev (PrintValid (frames g) g y)

lemma PayloadFEAS.valid [PrintingOK] {g : Hy (ℤ → ℝ → ℂ)} (h : PayloadFEAS g)
    {y : Hy ℕ} (hy : LateYear y) :
    Ev (PrintValid (frames g) g y) :=
  PrintingOK.valid h hy

private lemma frames_spec [UIdx] (g : ℤ → ℝ → ℂ) (m : ℕ)
    (h : ∃ f, ∀ y, m ≤ y → PrintValid f g y) (y : ℕ) (e : m ≤ y) :
    PrintValid (frames g) g y := by
  classical
  let P (f : Frames) :=
    ∀ m, (∃ f', ∀ y, m ≤ y → PrintValid f' g y) → ∀ y, m ≤ y → PrintValid f g y
  suffices ∃ f, P f from (Classical.epsilon_spec this : P (frames g)) m h y e
  have H : ∃ m : ℕ, ∃ f, ∀ y, m ≤ y → PrintValid f g y := ⟨m, h⟩
  obtain ⟨f, hf⟩ := Nat.find_spec H
  exact ⟨f, fun _ h _ e => hf _ ((Nat.find_min' H h).trans e)⟩

/-- Reduction to a single sequence and any prescribed first late year. -/
lemma printingOK_of
    (h : ∀ g : Hy (ℤ → ℝ → ℂ), PayloadFEAS g → ∀ m : Hy ℕ, LateYear m →
      Ev (∃ f, ∀ y, m ≤ y → PrintValid f g y)) :
    PrintingOK :=
  ⟨fun {g} hg {_} hy => (h g hg _ hy).mono fun e => frames_spec g _ e _ le_rfl⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code
