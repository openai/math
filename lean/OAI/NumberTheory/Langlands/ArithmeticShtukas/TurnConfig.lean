module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
# Turn configurations

Positions of the high and low legs after folding by specified numbers of turns.
Interface to Paper 5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {n : ℕ} {Emb : Type}

namespace Lists

/-- The letter of a leg after the specified turns. -/
def turned (d : Lists n Emb) (θ : Equiv.Perm Emb) (turn : d.Leg → ℤ) (i : d.Leg) : Letter Emb :=
  (d.letter i).map (θ ^ turn i : Equiv.Perm Emb)

/-- Extend an increment of high *whole orbits* to all legs, in units of single turns. -/
def fullTurns (d : Lists n Emb) (θ : Equiv.Perm Emb) (k : d.High → ℤ) : d.Leg → ℤ :=
  Sum.elim (fun _ => 0) fun i => k i * Function.minimalPeriod θ (d.highLetter i).factor

end Lists

/-- A folded placement whose folded word is `A`. -/
@[ext]
structure TurnConfig (d : Lists n Emb) (θ : Equiv.Perm Emb) (A : List (Letter Emb)) where
  turn : d.Leg → ℤ
  order : List d.Leg
  perm : order.Perm d.order
  word : order.map (d.turned θ turn) = A

/-- Unturned natural placement. -/
def Lists.initial (d : Lists n Emb) (θ : Equiv.Perm Emb) :
    TurnConfig d θ (d.low ++ d.high) where
  turn := 0
  order := d.order
  perm := List.Perm.refl _
  word := by
    have h : d.turned θ 0 = d.letter := by
      funext i
      simp only [Lists.turned, Pi.zero_apply, zpow_zero]
      rfl
    rw [h, d.order_map_letter]

end OAI.NumberTheory.Langlands.ArithmeticShtukas
