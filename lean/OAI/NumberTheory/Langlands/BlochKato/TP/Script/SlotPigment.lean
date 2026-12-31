module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.SlotPeel.SlotView
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Pigment
public import OAI.NumberTheory.Langlands.Shape.Unpeel.UnpeelColumn
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Elliptic columns in a slot view
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac


variable {α β P V : Type} {s t : Shape}
  {C : Ac.{0}} [Abel C] [Tensor C]

theorem pigment_at (a : s.pos ≃ α) {Y : α → C} (γ : ∀ i, Pigment V (Y i))
    (i : s.pos) (l : Lens V) :
    pigment s a γ (a i) l = s.column (fun k => Y (a k)) i (γ (a i) l) := by
  unfold pigment
  rw [a.symm_apply_apply]

namespace SlotPeel

open CategoryTheory.Langlands

variable {a : s.pos ≃ α} {b : t.pos ≃ β} {j : α ↪ β}
  (m : SlotPeel a b j) [TensorExact C] [SemilatticeSup P] [Nonempty P]
  (g : β → Grid C P)
  {q : β → P} {ℓ : (α → P) → (β → P)}
  (ha : ∀ p i, p i = ℓ p (j i)) (hb : ∀ p k, k ∉ Set.range j → q k = ℓ p k)
  (γ : ∀ k p, Pigment V ((g k).obj p))

omit [Tensor C] [TensorExact C] in
theorem column_frame {k k' : β} {p p' : P} (h : k = k') (hp : p = p') (l : Lens V) :
    γ k p l = (bipro.map (fun _ => (frame g h hp).hom)).pull (γ k' p' l) := by
  subst k' p'
  simp [frame]

theorem colVia_pigment (p : α → P) (k : α) (l : Lens V) :
    (tRight (m.space g q)).colVia ((m.view g ha hb).frame p)
        (pigment s a (fun i => γ (j i) (p i)) k l) =
      pigment t b (fun i => γ i (ℓ p i)) (j k) l := by
  obtain ⟨i, rfl⟩ := a.surjective k
  rw [m.ok, pigment_at, pigment_at,
    column_frame g γ (m.ok i) ((ha p _).trans (congrArg (ℓ p) (m.ok i)))]
  exact (m.unpack g ha hb p).column i _

end SlotPeel
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
