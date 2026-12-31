module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Code

/-!
# Building positive definitions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}

namespace Definable

variable {P Q : Goal p N I}

lemma atom (A : Atom N I) : Definable p N I (fun c X => A.Holds c.w X) := by
  refine ⟨{ J := Unit, H := Unit, check := fun _ => A.relabel .inl },fun c X => ?_⟩
  simp [Code.Holds,Function.comp_def]

lemma iff (h : Definable p N I P) (e : ∀ c X, P c X ↔ Q c X) : Definable p N I Q :=
  h.imp fun _ k c X => (k c X).trans (e c X)

lemma all {P : J → Goal p N I} [Countable J] (h : ∀ j, Definable p N I (P j)) :
    Definable p N I (fun c X => ∀ j, P j c X) := by
  choose F hF using h
  refine ⟨{
    J := Σ j, (F j).J
    H := Σ j, (F j).H
    check := fun ⟨j,b⟩ => ((F j).check b).relabel (Sum.map id (Sigma.mk j))
  },fun c X => ?_⟩
  simp only [← hF,Code.Holds,Sigma.forall,Atom.holds_relabel]
  have eq (Y : (Σ j, (F j).J) → Raw p c.Ls) j :
      Sum.elim X Y ∘ Sum.map id (Sigma.mk j) = Sum.elim X (Y ∘ Sigma.mk j) := by
    funext z; cases z <;> rfl
  simp only [eq]
  constructor
  · rintro ⟨Y,hY⟩ j
    exact ⟨_,hY j⟩
  · intro k
    choose Y hY using k
    exact ⟨fun z => Y z.1 z.2,hY⟩
lemma and (h : Definable p N I P) (k : Definable p N I Q) :
    Definable p N I (fun c X => P c X ∧ Q c X) := by
  let R : Bool → Goal p N I := fun b => if b then Q else P
  refine (all (P := R) (by rintro (_|_); exact h; exact k)).iff ?_
  simp [R]

lemma ex [Countable J] {P : Goal p N (I ⊕ J)} (h : Definable p N _ P) :
    Definable p N I (fun c X => ∃ Y, P c (Sum.elim X Y)) := by
  obtain ⟨F,k⟩ := h
  refine ⟨{
    J := J ⊕ F.J
    H := F.H
    check := fun b => (F.check b).relabel (Equiv.sumAssoc ..)
  },fun c X => ?_⟩
  simp only [← k,Code.Holds,Atom.holds_relabel]
  have eq (Y : (J ⊕ F.J) → Raw p c.Ls) :
      Sum.elim X Y ∘ (Equiv.sumAssoc ..) =
        Sum.elim (Sum.elim X (Y ∘ .inl)) (Y ∘ .inr) := by
    funext z
    rcases z with (_|_)|_ <;> rfl
  simp only [eq]
  constructor
  · rintro ⟨Y,hY⟩; exact ⟨_,_,hY⟩
  · rintro ⟨Y,Z,k⟩; exact ⟨Sum.elim Y Z,k⟩

end Definable

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
