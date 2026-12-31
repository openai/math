module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Rewindow

/-!
# Changing window realization along an isometry
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Function

variable {R : Type} [Ring R]
variable {V : Type} [AddCommGroup V] [Module R V]
variable {X : Type} [AddCommGroup X] [Module R X]
variable {B : Ball R V}
variable {V' : Type} [AddCommGroup V'] [Module R V']
variable {B' : Ball R V'}

namespace Ball.Change

variable {e : V ≃ₗ[R] V'}

lemma symm (h : B.Change B' e) : B'.Change B e.symm where
  hz _ _ := e.injective (by rw [h.hz]; simp)
  mem _ _ := by rw [h.mem, e.apply_symm_apply]

lemma trans {V'' : Type} [AddCommGroup V''] [Module R V'']
    {B'' : Ball R V''} {f : V' ≃ₗ[R] V''}
    (h : B.Change B' e) (h' : B'.Change B'' f) :
    B.Change B'' (e.trans f) where
  hz _ _ := by rw [LinearEquiv.trans_apply,h.hz,h'.hz]; rfl
  mem _ _ := (h.mem ..).trans (h'.mem ..)

def through (h : B.Change B' e) (W : Window B X) : Window B' X :=
  W.change h.symm (LinearEquiv.refl R X)

theorem through_rep (h : B.Change B' e) (W : Window B X) {d v x} :
    (h.through W).Rep d (e v) x ↔ W.Rep d v x := by
  rw [through, W.change_rep, e.symm_apply_apply]
  rfl

end Ball.Change
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
