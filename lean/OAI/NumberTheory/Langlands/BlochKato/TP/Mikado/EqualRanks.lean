module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mikado.Columns.Quotient
import Mathlib.Basic.ENNReal.Operations

/-!
# Using length equality on Stone modules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Mikado

open Function

section
variable {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X] [AddCommGroup Y] [Module E.R Y]
  (sx : E.Stone X) (f : X →ₗ[E.R] Y) (fin : E.length X ≠ ⊤)
include sx fin

lemma injective_of_large (le : E.length X ≤ E.length f.range) : Injective f := by
  have h : E.length f.range = E.length X := le_antisymm
    ((le_add_of_nonneg_right bot_le).trans_eq (E.length_range_add_length_ker f)) le
  have em := E.length_range_add_length_ker f
  rw [h] at em
  have z : E.length f.ker = 0 :=
    le_antisymm ((ENNReal.add_le_add_iff_left fin).mp (by rw [em, add_zero])) bot_le
  rw [← LinearMap.ker_eq_bot]
  symm
  apply sx.eq_of_length_le _ _ bot_le
  · rw [z]; exact bot_le
  · exact Point.compact_zero E
  · rw [E.length_bot]; exact ENNReal.zero_ne_top

lemma injective_of_surjective (le : E.length X ≤ E.length Y) (surj : Surjective f) :
    Injective f :=
  injective_of_large sx f fin (by rwa [LinearMap.range_eq_top.mpr surj, E.length_top])

lemma surjective_of_injective (sy : E.Stone Y) (le : E.length Y ≤ E.length X)
    (inj : Injective f) : Surjective f := by
  have eq := E.length_range_of_injective f inj
  rw [← LinearMap.range_eq_top]
  exact sy.eq_of_length_le (sx.linear_range f) (eq ▸ fin) le_top (by rwa [eq, E.length_top])

lemma range_eq_of_cover (sy : E.Stone Y) (A : Submodule E.R Y) (co : E.Compact (A : Set Y))
    (cover : A ≤ f.range) (eq : E.length A = E.length X) :
    f.range = A ∧ Injective f := by
  have inj := injective_of_large sx f fin (eq ▸ E.length_mono cover)
  exact ⟨(sy.eq_of_length_le co (eq ▸ fin) cover
    (by rw [eq, E.length_range_of_injective f inj])).symm, inj⟩

end

namespace Columns
variable {E : Point} {k T W X : Type} [Field k] [AddCommGroup T] [Module k T]
  [AddCommGroup W] [Module E.R W] [AddCommGroup X] [Module E.R X]
  (c : Columns E.R k T W X) [FiniteDimensional k T]
  (sw : E.Stone W) (w : E.length W = 1) (x : E.length X = Module.finrank k T)

include sw w x

lemma full_of_spans (hs : c.Spans) : c.Full := by
  refine ⟨inferInstance, fun I _ b => ⟨?_, hs _ b⟩⟩
  refine injective_of_surjective (Point.Stone.pi fun _ => sw) _ ?_ ?_ (hs _ b)
  · rw [E.length_pi]; simp [w]
  · rw [E.length_pi, x, Module.finrank_eq_card_basis b]
    simp [w]

lemma full_of_readers (sx : E.Stone X) (hr : c.readers = ⊤) : c.Full := by
  refine ⟨inferInstance, fun I _ b => ?_⟩
  have inj := c.injective b b.linearIndependent hr
  refine ⟨inj, surjective_of_injective (Point.Stone.pi fun _ => sw) _ ?_ sx ?_ inj⟩
  · rw [E.length_pi]; simp [w]
  · rw [E.length_pi, x, Module.finrank_eq_card_basis b]
    simp [w]

end Columns
end OAI.NumberTheory.Langlands.BlochKato.TP.Mikado
