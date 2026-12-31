module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.SlotPeel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView
public import OAI.NumberTheory.Langlands.Shape.Unpeel
public import OAI.CategoryTheory.Langlands.BiexactTensor
import OAI.NumberTheory.Langlands.AcBasic

/-!
# View along an embedding of slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac


namespace SlotPeel

open CategoryTheory.Langlands

variable {α β P : Type} {s t : Shape}
  {a : s.pos ≃ α} {b : t.pos ≃ β} {j : α ↪ β}
  (m : SlotPeel a b j)
  {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C] [SemilatticeSup P] [Nonempty P]
  (g : β → Grid C P)
  {q : β → P} {ℓ : (α → P) → (β → P)}
  (ha : ∀ p i, p i = ℓ p (j i)) (hb : ∀ p k, k ∉ Set.range j → q k = ℓ p k)

omit [Nonempty P] in
include ha hb in
theorem monotone : Monotone ℓ := by
  intro p p' h k
  by_cases e : k ∈ Set.range j
  · obtain ⟨i, rfl⟩ := e
    rw [← ha, ← ha]
    exact h i
  · rw [← hb p k e, ← hb p' k e]

abbrev row (q : β → P) (k : β) : C :=
  (g k).obj (q k)

abbrev side (q : β → P) (i : m.u.pos) : C :=
  row g q (b (m.e (.inr i)))

abbrev space (q : β → P) : C := m.u.eval (m.side g q)

def frame {k k' : β} {p p' : P} (h : k = k') (hp : p = p') :
    IsoA ((g k).obj p) ((g k').obj p') :=
  .ofEq (by rw [h, hp])

omit [Tensor C] [TensorExact C] in
theorem frame_inc {k k' : β} {p p' r r' : P} (h : k = k') (hp : p = p') (hr : r = r')
    (e : p ≤ r) (e' : p' ≤ r') :
    (g k).inc e ≫ₐ (frame g h hr).hom = (frame g h hp).hom ≫ₐ (g k').inc e' := by
  subst k' p' r'
  simp [frame]

def unpack (p : α → P) : Shape.Unpeel m.e (m.side g q)
    (fun i => (g (j (a i))).obj (p (a i))) (fun i => row g (ℓ p) (b i)) where
  active i := frame g (m.ok i) ((ha p _).trans (congrArg (ℓ p) (m.ok i)))
  passive i := frame g rfl (hb p _ (m.passive i))

def view : (Grid.tensor s a (g ∘ j)).View (Grid.tensor t b g) ℓ
    (tRight (m.space g q)) where
  mono := monotone ha hb
  exactF := tRight_exact _
  frame p := (m.unpack g ha hb p).frame
  natural {p r} h := by
    refine (m.unpack g ha hb p).natural (m.unpack g ha hb r)
      (fun i => (g (j (a i))).inc (h _))
      (fun i => (g (b i)).inc (monotone ha hb h _)) ?_ ?_
    · exact fun i => frame_inc g (m.ok i)
        ((ha p _).trans (congrArg (ℓ p) (m.ok i)))
        ((ha r _).trans (congrArg (ℓ r) (m.ok i))) _ _
    · intro i
      simpa only [Grid.inc_self, Mor.aid_seq, unpack] using
        frame_inc g rfl (hb p _ (m.passive i)) (hb r _ (m.passive i))
          le_rfl (monotone ha hb h _)

end SlotPeel
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
