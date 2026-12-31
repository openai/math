module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Rank
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Basic.ENNReal.Real

/-! # Rank reflects zero and isomorphisms on finite Stone modules -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open LinearMap

variable (E : Point) {X Y : Type} [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y]

private theorem bot_of_real (A : Submodule E.R X) (x : E.Stone X)
    (h : E.length A ≠ ⊤) (hz : (E.length A).toReal = 0) : A = ⊥ := by
  symm
  refine x.eq_of_length_le E.compact_zero (by simp) bot_le ?_
  rw [E.length_bot, ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right h]

theorem rk_eq_zero (f : X →ₗ[E.R] Y) (y : E.Stone Y) (h : E.length X ≠ ⊤) :
    E.rk f = 0 ↔ f = 0 := by
  refine ⟨fun hz => ?_, fun hz => hz.symm ▸ E.rk_zero⟩
  exact range_eq_bot.mp (bot_of_real E (range f) y (E.rk_fin f h) hz)

theorem rk_eq_source (f : X →ₗ[E.R] Y) (x : E.Stone X) (h : E.length X ≠ ⊤) :
    E.rk f = (E.length X).toReal ↔ Function.Injective f := by
  refine ⟨fun hr => ker_eq_bot.mp ?_, E.rk_of_injective f⟩
  refine bot_of_real E _ x (ne_top_of_le_ne_top h (E.length_submodule_le _)) ?_
  exact add_left_cancel ((E.rk_add_length_ker f h).trans (by rw [add_zero, hr]))

theorem rk_eq_target (f : X →ₗ[E.R] Y) (x : E.Stone X) (y : E.Stone Y) (h : E.length Y ≠ ⊤) :
    E.rk f = (E.length Y).toReal ↔ Function.Surjective f := by
  refine ⟨fun hr => range_eq_top.mp ?_, E.rk_of_surjective f⟩
  have hf := ne_top_of_le_ne_top h (E.length_submodule_le (range f))
  refine y.eq_of_length_le (x.linear_range f) hf le_top ?_
  rw [E.length_top]
  exact (ENNReal.toReal_le_toReal h hf).mp hr.ge

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
