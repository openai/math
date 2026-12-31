module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Tate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnStates

/-!
# Raw rotation to turn spaces

Use with marked chains and exchange correspondences.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
open LatticeModifications

universe u v
variable {n : ℕ} {E : Type} {θ : Equiv.Perm E}

section
variable [NeZero n]

variable (θ) in
/-- Turn spaces from an action on step-words; transfers account for
mapping a letter concatenation to concatenation of step words. -/
def rawTurn (p : ℕ) (V : List (Step n E) → Type u)
    [∀ A, AddCommGroup (V A)] [∀ A, Module ℂ (V A)]
    (transfer : ∀ {A B}, A = B → V A →ₗ[ℂ] V B)
    (rotate : ∀ A B, V (A ++ B) →ₗ[ℂ] V (B.map (Step.map θ) ++ A))
    (swap : ∀ A (x y : Letter E) B,
      V (A ++ x.toStep n :: y.toStep n :: B) →ₗ[ℂ] V (A ++ y.toStep n :: x.toStep n :: B)) :
    TurnSpaces E θ where
  cycle a := V (a.map (Letter.toStep n))
  rotate _ x := tate p (n - 1) • ((rotate _ [x.toStep n]).comp (transfer (List.map_append ..)))
  swap _ x y _ :=
    (transfer (List.map_append ..).symm).comp ((swap _ x y _).comp (transfer (List.map_append ..)))

end

variable {d : Lists n E} {roots : E → Fin n → ℂˣ}
  {C : TurnSpaces.{u} E θ} {C' : TurnSpaces.{v} E θ}

/-- Turn space map. -/
structure TurnMap (C : TurnSpaces.{u} E θ) (C' : TurnSpaces.{v} E θ) where
  f : ∀ a, C.cycle a →ₗ[ℂ] C'.cycle a
  rotate (a x z) : f _ (C.rotate a x z) = C'.rotate a x (f _ z)
  swap (a x y b z) : f _ (C.swap a x y b z) = C'.swap a x y b (f _ z)

def TurnMap.scale (c : ℂ) (m : TurnMap C C') : TurnMap C C' where
  f a := c • m.f a
  rotate := by simp [m.rotate]
  swap := by simp [m.swap]

/-- Transfer states. -/
def TurnMap.transport (m : TurnMap C C') (t : TurnStates d roots C) :
    TurnStates d roots C' where
  orbit := t.orbit
  state s := (m.f _).comp (t.state s)
  state_rotate s s' l i h k e v := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← m.rotate, t.state_rotate s s' l i h k e]
  state_swap s s' l i j r g h k e v := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← m.swap, t.state_swap s s' l i j r g h k e]
  state_move s s' k h e v := congrArg (m.f _) (t.state_move s s' k h e v)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
