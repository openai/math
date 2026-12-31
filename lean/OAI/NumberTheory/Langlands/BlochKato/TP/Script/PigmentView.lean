module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.SlotPigment

/-!
# Peeling tensor grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open CategoryTheory.Langlands

open scoped Ac


variable {α β P V : Type} {s t : Shape}
  {C : Ac.{0}} [Abel C] [Tensor C] [TensorExact C]
  [SemilatticeSup P] [Nonempty P]
  (b : t.pos ≃ β)
  (g : β → Grid C P)
  (γ : ∀ k p, Pigment V ((g k).obj p))

theorem pigment_view
    (a : s.pos ≃ α) (j : α ↪ β)
    {q : β → P} {ℓ : (α → P) → (β → P)}
    (ha : ∀ p i, p i = ℓ p (j i)) (hb : ∀ p k, k ∉ Set.range j → q k = ℓ p k) :
    ∃ (S : C) (v : (Grid.tensor s a (g ∘ j)).View (Grid.tensor t b g) ℓ (tRight S)),
      ∀ p k l,
        (tRight S).colVia (v.frame p) (pigment s a (fun i => γ (j i) (p i)) k l) =
        pigment t b (fun i => γ i (ℓ p i)) (j k) l := by
  obtain ⟨m⟩ : Nonempty (SlotPeel a b j) := inferInstance
  exact ⟨_, _, m.colVia_pigment g ha hb γ⟩

theorem pigment_unary [DecidableEq β] (k : β) (q : β → P) :
    ∃ (S : C) (v : (g k).View (Grid.tensor t b g) (Function.update q k) (tRight S)),
      ∀ p l,
        (tRight S).colVia (v.frame p) (γ k p l) =
        pigment t b (fun i => γ i (Function.update q k p i)) k l := by
  let j : Unit ↪ β := ⟨fun _ => k, fun _ _ _ => rfl⟩
  let ℓ (p : Unit → P) := Function.update q k (p ())
  have ha p i : p i = ℓ p (j i) := (Function.update_self k (p ()) q).symm
  have hb p i (hi : i ∉ Set.range j) : q i = ℓ p i :=
    (Function.update_of_ne (fun h => hi ⟨(), h.symm⟩) ..).symm
  obtain ⟨S, v, h⟩ := pigment_view b g γ (s := .leaf) (.refl _) j ha hb
  let f (p : P) (_ : Unit) := p
  let w : (g k).View (Grid.tensor t b g) (Function.update q k) (tRight S) := {
    mono := v.mono.comp (show Monotone f from fun _ _ hp _ => hp)
    exactF := v.exactF
    frame p := v.frame (f p)
    natural {p r} hp := v.natural (show f p ≤ f r from fun _ => hp)
  }
  exact ⟨S, w, fun p l => h (f p) () l⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
