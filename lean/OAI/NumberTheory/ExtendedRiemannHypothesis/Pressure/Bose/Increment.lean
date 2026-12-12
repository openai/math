module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Affine
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Substitute

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API

/-!
# Universal increment

A linear model has row locations and taps at linear forms (`A`).
Suppose in system `T` we have taps for some signals `z` at the model's
row locations and for the corresponding `A`-combinations at its tap
locations. We want to add some new combinations (`B`) as taps. This
costs at most the same addition to the model. The bound is stated
without subtraction, avoiding any finiteness assumptions.

We add the enlarged model independently, giving fresh rows `y`. We can
then pass through the following transformations at no cost:

1. `A y, B y` → `A (y + z), B (y + z)` (row shift).
2. → `A y, B (y + z)` (use taps for `A z`).
3. → `A y, B z` (lowest-degree face in `y`).

This leaves the original model independent.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

attribute [local implicit_reducible] addRows addTaps shift

variable {R K L X Y I J : Type} [CommRing R] [Field K] [Fintype Y]

private lemma shift_lin (z : Y → Signal R L X) (c : Y → R) :
    Signal.shift z (Signal.lin c (fun y => Signal.var (.inr y))) =
      Signal.lin c (fun y => Signal.var (.inr y)) +
      Signal.rename Sum.inl (Signal.lin c z) := by
  simp [Signal.lin, Signal.shift_var, Signal.shiftVar, smul_add, Finset.sum_add_distrib]

lemma increment [Graded.Law] [Finite L] [Finite X] [Finite I] [Finite J]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t)
    (T : Bose R L X) (r : Y → Pair) (a : I → Pair) (b : J → Pair)
    (A : I → Y → R) (B : J → Y → R)
    (z : Y → Signal R L X) (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i))
    (w : BoseWeight K L X) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press P t w + (model r a A).press P t ≤
      T.press P t w +
        ((model r a A).addTaps b (fun j => Signal.lin (B j) Signal.var)).press P t := by
  let linear (c : Y → R) : Signal R L (X ⊕ Y) := Signal.lin c (fun y => Signal.var (.inr y))
  let old (c : Y → R) : Signal R L (X ⊕ Y) := Signal.rename Sum.inl (Signal.lin c z)
  let u : BoseWeight K L (X ⊕ Y) := BoseWeight.rename Sum.inl w
  let start := (T.addRows r).addTaps (Sum.elim a b) (fun k => linear (Sum.elim A B k))
  let shifted := start.shift z
  let reset := ((T.addRows r).addTaps b (fun j => linear (B j) + old (B j))).addTaps a
    (fun i => linear (A i))
  let final := ((T.addTaps b (fun j => Signal.lin (B j) z)).addRows r).addTaps a
    (fun i => linear (A i))
  rw [model_addTaps, ← add_model_eq, ← add_model_eq]
  change final.press P t u ≤ start.press P t u
  -- Step 1: shift
  have h₁ : shifted.press P t u ≤ start.press P t u := by
    have e : T.Embeds start Sum.inl :=
      (T.embeds_addRows r).trans (embeds_addTaps _ _ _)
    exact shift_le_independent P ht start z (fun y => e.taps (hr y)) w
  -- Step 2: restore homogeneous A taps
  have h₂ : reset.press P t u ≤ shifted.press P t u := by
    have e : T.Embeds shifted Sum.inl := by
      refine ⟨Sum.inl_injective, le_rfl, fun _ => rfl, fun i => ?_⟩
      rw [← Signal.shift_rename z]
      exact Taps.tap (T := shifted) (.inl i)
    have taps k :
        shifted.Taps (linear (Sum.elim A B k) + old (Sum.elim A B k)) (Sum.elim a b k) := by
      unfold linear old
      rw [← shift_lin]
      exact Taps.tap (T := shifted) (.inr k)
    refine press_mono_same_rows P ht ?_ u
    refine embeds_id le_rfl rfl ?_
    rintro ((i | j) | i)
    · exact e.tap i
    · exact taps (.inr j)
    · have hi : shifted.Taps (linear (A i) + old (A i) - old (A i)) (a i) :=
        (taps (.inl i)).sub (e.taps (ha i))
      rw [add_sub_cancel_right] at hi
      exact hi
  -- Step 3: face at zero in B taps
  refine le_trans ?_ (h₂.trans h₁)
  let wt : X ⊕ Y → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have h (x) : wt (.inl x) = 0 := rfl
  refine press_face P t reset wt (Sum.elim (fun _ => 0) (fun _ => 1)) final.tap ?_
    (fun l => IsFace.rename_zero h (w l))
  intro l
  have hl c : IsFace wt 1 (series P l (linear c)) (series P l (linear c)) :=
    face_lin P l c (f := Sum.inr) (fun _ => rfl)
  rintro ((i | j) | i)
  · exact face_rename P l h (T.tap i)
  · change IsFace wt 0 (series P l (linear (B j) + old (B j))) (series P l (old (B j)))
    have hf : IsFace wt 0 (series P l (old (B j))) (series P l (old (B j))) :=
      face_rename P l h _
    rw [map_add]
    simpa only [zero_add] using ((hl (B j)).zero_lower zero_lt_one).add hf
  · exact hl (A i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
