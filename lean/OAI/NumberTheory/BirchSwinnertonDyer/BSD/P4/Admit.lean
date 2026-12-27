module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimOpen

/-!
# Generating the primary alphabet

* Low, sticker and stamped generators.
* Closure under sums and isomorphic copies.
* Induction (including the end terms in the stamp case).

Stickers themselves are up to isomorphism obtained by iterated twisting;
a second induction principle spells this out.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4

namespace Coeff

variable {A B C : Coeff} {i : A ⟶ B} {p : B ⟶ C}

lemma Sticker.isPrimary (h : A.Sticker) (on : HighOn) : A.IsPrimary :=
  isPrimary_open.mpr (.sticker h on)

lemma IsLow.shift (h : A.IsLow) (n : ℕ) (on : HighOn) : (A.shift n).IsPrimary := by
  rcases n.eq_zero_or_pos with e | e
  · exact e.symm ▸ (show (A.shift 0).IsPrimary from h.isPrimary)
  exact (Sticker.shift h n e).isPrimary on

lemma Stamp.isPrimary (h : Stamp i p) (ha : A.IsPrimary) : B.IsPrimary :=
  isPrimary_open.mpr (.stamp h (isPrimary_open.mp ha))

lemma Stamp.isPrimary_right (h : Stamp i p) : C.IsPrimary :=
  h.kTrivial.isPrimary

lemma IsPrimary.sound (h : A.IsPrimary) : A.Sound :=
  (isPrimary_open.mp h).sound

end Coeff

namespace Primary

lemma sound (V : Primary) : V.obj.Sound := V.property.sound

@[expose, instance_reducible] def Low.shift {V : Primary}
    (h : V.Low) (n : ℕ) (on : HighOn) : Primary :=
  ⟨_, h.isLow.shift n on⟩

@[simp] lemma Low.shift_obj {V : Primary} (h : V.Low) (n : ℕ) (on : HighOn) :
    (h.shift n on).obj = V.obj.shift n := rfl

lemma Low.shift_zero {V : Primary} (h : V.Low) (on : HighOn) : h.shift 0 on = V := rfl

open Coeff

@[elab_as_elim] theorem induction {motive : Primary → Prop} (V : Primary)
    (low : ∀ V : Primary, V.Low → motive V)
    (sticker : ∀ V : Primary, V.obj.Sticker → HighOn → motive V)
    (stamp : ∀ A B C : Primary, ∀ i : A.obj ⟶ B.obj, ∀ p : B.obj ⟶ C.obj,
      Stamp i p → motive A → motive C → motive B)
    (sum : ∀ A B : Primary, motive A → motive B → motive (A.sum B))
    (iso : ∀ A B : Primary, (A.obj ≅ B.obj) → motive A → motive B) : motive V := by
  suffices ∀ A, ∀ h : PrimImpl.IsPrimary A, motive ⟨A, isPrimary_open.mpr h⟩ from
    this V.obj (isPrimary_open.mp V.property)
  intro A h
  induction h with
  | low h => exact low _ h
  | sticker h on => exact sticker _ h on
  | stamp h ha ia =>
    exact stamp ⟨_, isPrimary_open.mpr ha⟩ _ ⟨_, h.isPrimary_right⟩ _ _ h
      ia (low _ h.kTrivial.isLow)
  | sum _ _ ha hb => exact sum _ _ ha hb
  | iso _ e ha => exact iso _ _ e ha


/-- Induction with twist step. -/
@[elab_as_elim] theorem twist_induction {motive : Primary → Prop} (V : Primary)
    (low : ∀ V : Primary, V.Low → motive V)
    (twist : ∀ A B : Primary, HighOn → B.obj = A.obj.twist → B.obj.Sticker →
      (A.Low ∨ A.obj.Sticker) → motive A → motive B)
    (stamp : ∀ A B C : Primary, ∀ i : A.obj ⟶ B.obj, ∀ p : B.obj ⟶ C.obj,
      Stamp i p → motive A → motive C → motive B)
    (sum : ∀ A B : Primary, motive A → motive B → motive (A.sum B))
    (iso : ∀ A B : Primary, (A.obj ≅ B.obj) → motive A → motive B) : motive V := by
  refine induction V low ?_ stamp sum iso
  rintro X ⟨B, n, h, -, ⟨e⟩⟩ on
  let Y (j : ℕ) : Primary := ⟨_, h.shift j on⟩
  apply iso (Y n) X e
  suffices ∀ j, motive (Y j) from this n
  intro j
  induction j with
  | zero => exact low _ h
  | succ j ih =>
    apply twist (Y j) _ on rfl (Sticker.shift h _ (Nat.succ_pos _)) _ ih
    rcases j.eq_zero_or_pos with hj | hj
    · subst j; exact .inl h
    exact .inr (Sticker.shift h j hj)

end BSD.P4.Primary

end OAI.NumberTheory.BirchSwinnertonDyer
