module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DetOrbit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.TurnConfig

/-!
# Turn configurations and states

Positions of the high and low legs after folding by specified numbers of turns.
States in middle cycles (or their images under compatible linear maps), with their
transformation rules. Interface to Paper 5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

universe u

variable {n : ℕ} {Emb : Type}

/-- Cycle spaces supporting rotation and adjacent exchange.
Rotation uses cyclic normalization (with factor `p^(-(n-1)/2)`). -/
structure TurnSpaces (Emb : Type) (θ : Equiv.Perm Emb) where
  cycle : List (Letter Emb) → Type u
  [cycleGroup : ∀ A, AddCommGroup (cycle A)]
  [cycleModule : ∀ A, Module ℂ (cycle A)]
  rotate : ∀ (a : List (Letter Emb)) (x : Letter Emb),
    cycle (a ++ [x]) →ₗ[ℂ] cycle (x.map θ :: a)
  swap : ∀ (a : List (Letter Emb)) (x y : Letter Emb) (b : List (Letter Emb)),
    cycle (a ++ x :: y :: b) →ₗ[ℂ] cycle (a ++ y :: x :: b)

attribute [instance] TurnSpaces.cycleGroup TurnSpaces.cycleModule

/-- The transformations on changing order or turn configurations.
The cycle of the unturned determinant creator is `state (d.initial θ) orbit.z`. -/
structure TurnStates (d : Lists n Emb) {θ : Equiv.Perm Emb}
    (roots : Emb → Fin n → ℂˣ) (C : TurnSpaces Emb θ) where
  orbit : DetOrbit d roots
  state : ∀ {A}, TurnConfig d θ A → orbit.V →ₗ[ℂ] C.cycle A
  state_rotate : ∀ {a x} (s : TurnConfig d θ (a ++ [x]))
      (t : TurnConfig d θ (x.map θ :: a)) (l : List d.Leg) (i : d.Leg),
    s.order = l ++ [i] → t.order = i :: l → t.turn = s.turn + Pi.single i 1 →
    ∀ v, C.rotate a x (state s v) = state t v
  state_swap : ∀ {a x y b} (s : TurnConfig d θ (a ++ x :: y :: b))
      (t : TurnConfig d θ (a ++ y :: x :: b)) (l : List d.Leg) (i j : d.Leg) (r : List d.Leg),
    l.length = a.length →
    s.order = l ++ i :: j :: r → t.order = l ++ j :: i :: r → t.turn = s.turn →
    ∀ v, C.swap a x y b (state s v) = state t v
  state_move : ∀ {A} (s t : TurnConfig d θ A) (k : d.High → ℤ),
    t.order = s.order → t.turn = s.turn + d.fullTurns θ k →
    ∀ v, state s (orbit.move k v) = state t v

end OAI.NumberTheory.Langlands.ArithmeticShtukas
