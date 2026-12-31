module

public import OAI.NumberTheory.Langlands.Shape
import OAI.NumberTheory.Langlands.Ctx.ShapeSplit
public import Mathlib.Data.Set.Image

/-!
# Factor a smaller family out of a larger one
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac


variable {α β : Type} {s t : Shape}

/-- Expose `s` out of `t`, along an injection of slots. -/
structure SlotPeel (a : s.pos ≃ α) (b : t.pos ≃ β) (j : α ↪ β) where
  u : Shape
  e : (s.pair u).pos ≃ t.pos
  ok (i : s.pos) : j (a i) = b (e (.inl i))

namespace SlotPeel

instance (a : s.pos ≃ α) (b : t.pos ≃ β) (j : α ↪ β) :
    Nonempty (SlotPeel a b j) :=
  let g : Ctx.Emb ⟨s, j ∘ a⟩ ⟨t, b⟩ :=
    ⟨b.symm ∘ j ∘ a, b.symm.injective.comp (j.injective.comp a.injective),
      fun _ => b.apply_symm_apply _⟩
  let d := g.split
  ⟨⟨d.rest.shape, d.iso.equiv, fun i => (d.iso.lab (.inl i)).symm⟩⟩

variable {a : s.pos ≃ α} {b : t.pos ≃ β} {j : α ↪ β} (m : SlotPeel a b j)

theorem passive (i : m.u.pos) : b (m.e (.inr i)) ∉ Set.range j := by
  rintro ⟨k, h⟩
  obtain ⟨h', rfl⟩ := a.surjective k
  rw [m.ok] at h
  cases m.e.injective (b.injective h)

end SlotPeel
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
