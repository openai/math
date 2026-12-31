module

public import Mathlib.Algebra.Module.End

/-!
# Conjugation off a small region

Abstract extension argument for axis join. R acts on H (words).
An injectively included subgroup L has an S action (markers).
It commutes with enough R elements in the sense that we can clear
denominators (`CanClear`), and units move any cells into L.
Then S acts on H commuting with R.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join.Conjugate
noncomputable section

variable {R S L H : Type} [Ring R] [Ring S]
  [AddCommGroup L] [AddCommGroup H]
  (i : L →+ H) (w : R →+* AddMonoid.End H) (b : S →+* AddMonoid.End L)

@[expose] public def Respects (r : R) : Prop :=
  ∀ x, ∃ y, w r (i x) = i y ∧ ∀ s, w r (i (b s x)) = i (b s y)

@[expose] public def CanClear : Prop :=
  ∀ r : R, ∃ u : R, Function.Injective (w u) ∧ Respects i w b u ∧ Respects i w b (u*r)

@[expose] public def Reaches : Prop :=
  ∀ x y : H, ∃ (u : Rˣ) (X Y : L), w u x = i X ∧ w u y = i Y


private theorem play_mul (r v : R) (x : H) :
    w (r*v) x = w r (w v x) := by rw [map_mul]; rfl

private theorem play_one (x : H) : w 1 x = x := by rw [map_one]; rfl

private theorem play_inj (u : Rˣ) : Function.Injective (w u) := by
  apply Function.LeftInverse.injective (g := w (↑u⁻¹ : R))
  intro
  rw [← play_mul, Units.inv_mul, play_one]

private theorem openPartial (inj : Function.Injective i) (c : CanClear i w b)
    (r : R) (x y) (h : w r (i x) = i y) (s) :
    w r (i (b s x)) = i (b s y) := by
  obtain ⟨u,hu,bx,bxy⟩ := c r
  obtain ⟨z,hz,ez⟩ := bxy x
  obtain ⟨z',hz',ez'⟩ := bx y
  rw [play_mul, h] at hz
  cases inj (hz.symm.trans hz')
  apply hu
  rw [← play_mul, ez, ez']

private theorem chooseExtreme (inj : Function.Injective i) (c : CanClear i w b)
    (h : Reaches i w) (s) (x) :
    ∃ y, ∀ (r : R) X, w r x = i X → w r y = i (b s X) := by
  obtain ⟨u,X,_,e,_⟩ := h x x
  refine ⟨w (↑u⁻¹ : R) (i (b s X)), fun r Y he => ?_⟩
  rw [← play_mul]
  apply openPartial i w b inj c
  rw [← e, ← play_mul, mul_assoc, Units.inv_mul, mul_one]
  exact he


public theorem extend (inj : Function.Injective i) (c : CanClear i w b)
    (h : Reaches i w) :
    ∃ mark : S →+* AddMonoid.End H,
      (∀ s r, Commute (mark s) (w r)) ∧
      ∀ s x r X, w r x = i X → w r (mark s x) = i (b s X) := by
  choose f hf using chooseExtreme i w b inj c h
  have add (s x y) : f s (x+y) = f s x + f s y := by
    obtain ⟨u,X,Y,g,j⟩ := h x y
    have k : w (u : R) (x+y) = i (X+Y) := by rw [map_add, g, j, map_add]
    apply play_inj w u
    rw [hf s _ _ _ k, map_add (w (u:R)), hf s _ _ _ g, hf s _ _ _ j, map_add, map_add]
  let F (s) : AddMonoid.End H := {
    toFun := f s
    map_zero' := by simpa using add s 0 0
    map_add' := add s
  }
  have mul (s t) : F (s*t) = F s * F t := by
    apply AddMonoidHom.ext
    intro x
    change f (s*t) x = f s (f t x)
    obtain ⟨u,X,_,g,_⟩ := h x x
    apply play_inj w u
    rw [hf (s*t) _ _ _ g, hf s _ _ _ (hf t _ _ _ g), play_mul]
  have one : F 1 = 1 := by
    apply AddMonoidHom.ext
    intro x
    change f 1 x = x
    obtain ⟨u,X,_,g,_⟩ := h x x
    apply play_inj w u
    rw [hf 1 _ _ _ g, g, play_one]
  have plus (s t) : F (s+t) = F s + F t := by
    apply AddMonoidHom.ext
    intro x
    change f (s+t) x = f s x + f t x
    obtain ⟨u,X,_,g,_⟩ := h x x
    apply play_inj w u
    rw [hf (s+t) _ _ _ g, map_add (w (u:R)), hf s _ _ _ g, hf t _ _ _ g, map_add,
      ← map_add i]
    rfl
  let mark : S →+* AddMonoid.End H := {
    toFun := F
    map_zero' := by simpa using plus 0 0
    map_one' := one
    map_mul' := mul
    map_add' := plus
  }
  refine ⟨mark, ?_, hf⟩
  intro s r
  apply AddMonoidHom.ext
  intro x
  change f s (w r x) = w r (f s x)
  obtain ⟨u,X,_,g,_⟩ := h (w r x) x
  have gx : w (↑u * r) x = i X := by rw [play_mul, g]
  apply play_inj w u
  rw [hf s _ _ _ g, ← play_mul, hf s _ _ _ gx]

end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join.Conjugate
