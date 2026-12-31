module

public import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic

/-!
# Induction for pairs of thermal states
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Tone

open EN Lab

variable {X Y : Geo finiteKit} {A : Lab finiteKit}

/-- Any relation preserved by anchors, gates and products holds between
the states at a common tone pattern. -/
lemma state_rel (R : ∀ A, State X A → State Y A → Prop)
    (anc : ∀ A s, R A (anchor X A s) (anchor Y A s))
    (gate : ∀ {A B} (e : Gate A B) {x y}, R A x y → R B (push e x) (push e y))
    (prod : ∀ {A B x y x' y'}, R A x y → R B x' y' → R _ (x ⊗ₑ x') (y ⊗ₑ y'))
    (t : Tone A) : R A (t.state X) (t.state Y) := by
  classical
  have h0 B : R B 0 0 := by simpa only [anchor_zero] using anc B 0
  by_cases h : t.Good
  · obtain ⟨ι, _, L, p, s, rfl⟩ := h
    rw [state_ofParts, state_ofParts]
    exact tensPi_induct p
      (fun _ B g => R B (g X (fun i => anchor X _ (s i))) (g Y (fun i => anchor Y _ (s i))))
      (h0 _) (fun _ _ _ _ _ => prod (anc _ _))
      (fun _ e _ => gate e)
  · simpa only [state, ite_eq_right h] using h0 A

end OAI.NumberTheory.Langlands.BlochKato.Tone
