module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Send
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Length

/-!
# Utility to book a digitization

Assuming digitization principles (`OnPitch`), get a digit along with a rounding
representative. Convert zero entropy into shrinkage, in the form of
zero cost to impose small-radius membership.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter Scale Amp
open scoped NNReal ENNReal

set_option autoImplicit false

variable {epochIndex : Unit} [epoch : Epoch epochIndex]

variable {E : Point} {V X Y L : Type}
  [AddCommGroup V] [Module E.R V] [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y] [AddCommGroup L] [Module E.R L]
  {B : Ball E.R V} {W : Window B X} {ice : HR → Submodule E.R Y}
  {lat : L →ₗ[E.R] Y} {red : L →ₗ[E.R] V} {hz : HZ →+* Module.End E.R Y}

lemma ticket (h : Digit.OnPitch W ice lat red hz)
    {y : Y} (hy : y ∈ ice room) :
    ∃ p x, lat p - hz drone y ∈ ice 1 ∧ W.Rep 1 (red p) x ∧
      (E.h {x} {0} = 0 → E.h {y} (ice pitch⁻¹) = 0) := by
  let z : ice room := ⟨y,hy⟩
  let f := Digit.send W ice lat red hz
  obtain ⟨p,hp⟩ := h.round (hz drone y)
  refine ⟨p,f z,hp,?_,fun e => ?_⟩
  · rw [show f z = _ from h.send_apply z]
    exact h.toValid.rep_one hp
  · refine le_antisymm (le_trans ?_ e.le) bot_le
    apply E.h_le.mpr
    rintro _ rfl
    refine le_trans (E.valid.anti ?_) (E.le_h (Set.mem_singleton _) _)
    intro m hm
    change (m • z).val ∈ ice pitch⁻¹
    apply h.send_ker.mp
    rw [E.equivar_linearMap]
    exact hm

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
