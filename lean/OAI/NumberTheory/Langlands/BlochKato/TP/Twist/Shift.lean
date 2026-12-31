module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Context
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Bounded actors on marker grids
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Grid

variable {C : Ac.{0}} [Abel C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)}

/-- A bound on an actor's displacement, valid even on all anchored wires. -/
def Shift (a : g.Actor) (p : Base μ) : Prop := ∀ c, a.Sends c (c.move p)

namespace Shift

variable {a b : g.Actor} {p q : Base μ}

lemma zero (p) : Shift (0 : g.Actor) p :=
  fun _ _ _ => by rw [Actor.zero_apply]; exact AddSubgroup.zero_mem _

lemma one : Shift (1 : g.Actor) 0 :=
  fun _ _ h => by rw [Actor.one_apply, Context.move_zero]; exact h

lemma neg (h : Shift a p) : Shift (-a) p :=
  fun _ _ hx => by rw [Actor.neg_apply]; exact AddSubgroup.neg_mem _ (h _ hx)

lemma mono (h : Shift a p) (k : p ≤ q) : Shift a q :=
  fun _ _ hx => g.wire_mono (Context.move_mono le_rfl k) (h _ hx)

lemma add (h : Shift a p) (k : Shift b p) : Shift (a + b) p :=
  fun _ _ hx => by rw [Actor.add_apply]; exact AddSubgroup.add_mem _ (h _ hx) (k _ hx)

lemma mul (h : Shift a p) (k : Shift b q) : Shift (a * b) (p + q) := by
  intro c x hx
  rw [Actor.mul_apply, add_comm p q, Context.move_add]
  exact h _ (k _ hx)

end Shift

def bounded (g : Grid C (Context A μ)) : Subring g.Actor where
  carrier := {a | ∃ p, Shift a p}
  zero_mem' := ⟨0, Shift.zero _⟩
  one_mem' := ⟨0, Shift.one⟩
  neg_mem' := by rintro a ⟨_, h⟩; exact ⟨_, h.neg⟩
  mul_mem' := by rintro a b ⟨_, h⟩ ⟨_, k⟩; exact ⟨_, h.mul k⟩
  add_mem' := by
    rintro a b ⟨p, h⟩ ⟨q, k⟩
    exact ⟨p ⊔ q, (h.mono le_sup_left).add (k.mono le_sup_right)⟩

lemma mem_bounded {a : g.Actor} : a ∈ bounded g ↔ ∃ p, Shift a p := .rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
