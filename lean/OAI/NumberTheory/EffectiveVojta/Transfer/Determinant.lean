module

public import OAI.NumberTheory.EffectiveVojta.Transfer.IntegerJetBound
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Operations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.Translation

/-!
# The determinant in a many-sorted model: row operations

Transfer some laws for the determinant, which will suffice to identify it externally.
A vector is an internal function on internal naturals; the determinant is a function
of the size and an array of such vectors.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational

open ManySortedModel

universe u

variable {C : Type u}

abbrev vec : Fam C := .nat ⟶ₛ .rat
abbrev mat : Fam C := .nat ⟶ₛ vec

abbrev Vec (M : ManySortedModel C) := M.ty vec
abbrev Mat (M : ManySortedModel C) := M.ty mat

def det {M : ManySortedModel C} (d : M.N) (A : Mat M) : M.Q :=
  M.fn (.nat ⟶ₛ mat ⟶ₛ .rat) (tag% "Rat.det") (fun _ => World.det) d A

class DetLaws (M : ManySortedModel C) : Prop where
  unit (d : M.N) (A : Mat M) :
    (∀ i < d, A i i = 1) →
    (∀ i < d, ∀ j < d, i ≠ j → A i j = 0) →
    det d A = 1
  alt (d : M.N) (A : Mat M) (i k : M.N) :
    i < d → k < d → i ≠ k →
    (∀ j < d, A i j = A k j) →
    det d A = 0
  lin (d : M.N) (X Y Z : Mat M) (i : M.N) (r s : M.Q) :
    i < d →
    (∀ k < d, k ≠ i → ∀ j < d, X k j = Z k j ∧ Y k j = Z k j) →
    (∀ j < d, Z i j = r * X i j + s * Y i j) →
    det d Z = r * det d X + s * det d Y

def detLaws : Event (fun M : ManySortedModel C => DetLaws M) := by
  at_generic M =>
  constructor <;> transfer <;> intro c
  · intro d A h₁ h₀
    have e : World.block d A = 1 := by
      ext i j
      rw [Matrix.one_apply]
      split
      · subst j; exact h₁ i i.isLt
      · exact h₀ i i.isLt j j.isLt (fun h => ‹i ≠ j› (Fin.ext h))
    rw [World.det, e, Matrix.det_one]
  · intro d A i k hi hk h e
    exact Matrix.det_zero_of_row_eq
      (show (⟨i, hi⟩ : Fin d) ≠ ⟨k, hk⟩ from fun he => h (congrArg Fin.val he))
      (funext (fun j => e j j.isLt))
  · intro d X Y Z i r s hi hsame hlin
    let a : Fin d := ⟨i, hi⟩
    let B := World.block d Z
    have update (A) (h : ∀ k < d, k ≠ i → ∀ j < d, A k j = Z k j) :
        B.updateRow a (World.block d A a) = World.block d A := by
      ext k j
      by_cases he : k = a
      · rw [he, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne he]
        exact (h k k.isLt (fun g => he (Fin.ext g)) j j.isLt).symm
    have e : World.block d Z a = r • World.block d X a + s • World.block d Y a :=
      funext (fun j => hlin j j.isLt)
    unfold World.det
    rw [← update Z (by intros; rfl), e, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
      update X (fun k h h' j h'' => (hsame k h h' j h'').1),
      update Y (fun k h h' j h'' => (hsame k h h' j h'').2)]

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational
