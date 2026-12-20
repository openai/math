module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Box.Pins
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Code

/-!
# Query bookkeeping

Optional tag queries, their satisfaction and count.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
open Stamp
open scoped Classical

variable {n w : ℕ} {I J : Type}

def Good (q : Query n w) : Prop := (called q).Valid
@[simp] lemma good_none : Good (n := n) (w := w) none := Call.valid_idle
@[simp] lemma good_some (q : Call n w) : Good (some q) ↔ q.Valid := Iff.rfl

def Pass (q : I → Query n w) := ∀ i, Good (q i)

def uses (q : I → Query n w) := pop (fun i => (q i).isSome)

lemma uses_eq [Fintype I] (q : I → Query n w) :
    uses q = ∑ i, if (q i).isSome then 1 else 0 := by
  simp only [uses, pop_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma weight_eq [Fintype I] (z : SignType) (q : I → Query n w) :
    weight (z, q) = (z : ℚ) * check (Pass q) := by
  rw [weight, Pass, ← check_prod, cast_sign_prod]
  simp [check_cast, valid, Call.eval, Good]

@[wire_rule] def concat (q : I → Query n w) (r : J → Query n w) :
    I ⊕ J → Query n w := weld (fun _ => _) q r

lemma pass_concat (q : I → Query n w) (r : J → Query n w) :
    Pass (concat q r) ↔ Pass q ∧ Pass r :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨a, b⟩ (i | j)
      · exact a i
      · exact b j⟩

lemma uses_concat [Finite I] [Finite J] (q : I → Query n w) (r : J → Query n w) :
    uses (concat q r) = uses q + uses r := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  rw [uses_eq, Fintype.sum_sum_type, uses_eq, uses_eq]
  rfl

lemma pass_unit (q : Query n w) : Pass (fun _ : Unit => q) ↔ Good q :=
  ⟨fun h => h (), fun h _ => h⟩

lemma uses_unit (q : Call n w) : uses (fun _ : Unit => some q) = 1 := by simp [uses_eq]

lemma pass_pi (q : I → J → Query n w) :
    Pass (fun p : I × J => q p.1 p.2) ↔ ∀ i, Pass (q i) :=
  ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

lemma uses_pi [Fintype I] [Finite J] (q : I → J → Query n w) :
    uses (fun p : I × J => q p.1 p.2) = ∑ i, uses (q i) := by
  cases nonempty_fintype J
  simp only [uses_eq, Fintype.sum_prod_type]

variable {α : Type} [Bus α] [Finite (Pin α)]

@[wire_rule] def letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Query n w :=
  some ⟨tag, fun i => enc h (x i), fun i => enc h (y i)⟩

lemma good_letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Good (letter h tag x y) ↔ Function.Bijective tag ∧ ∀ i, y (tag i) = x i := by
  simp only [letter, good_some, Call.Valid, (enc_injective h).eq_iff]

section Extend
variable [Finite I] {p : ℕ}

def widen (q : I → Query n w) (j : Fin p) : Query n w :=
  if h : j.val < Nat.card I then q ((Finite.equivFin I).symm ⟨j.val, h⟩) else none

@[wire_rule] lemma widen_gates :
    Gates (widen (p := p) (I := I) (n := n) (w := w)) 0 := by
  unfold widen; wire; oom

lemma pass_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    Pass (widen (p := p) q) ↔ Pass q := by
  constructor
  · intro g i
    simpa [widen] using g ((Finite.equivFin I i).castLE h)
  · intro g i
    unfold widen
    split
    · exact g _
    · exact good_none

lemma uses_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    uses (widen (p := p) q) = uses q := by
  cases nonempty_fintype I
  rw [uses_eq, uses_eq]
  symm
  apply Fintype.sum_of_injective (fun i => (Finite.equivFin I i).castLE h)
    (Fin.castLE_injective h |>.comp (Finite.equivFin I).injective)
  · intro j out
    have : ¬ j.val < Nat.card I := by
      intro e
      exact out ⟨(Finite.equivFin I).symm ⟨j.val, e⟩, by simp⟩
    rw [widen, dite_eq_right this]
    simp
  · intro i
    have : ((Finite.equivFin I i).castLE h).val < Nat.card I := (Finite.equivFin I i).isLt
    rw [widen, dite_eq_left this]
    simp

end Extend

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Box
