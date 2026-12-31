module

import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Iso

/-!
# Induction on literal bundles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal


open OC Filter

variable {s : Scale}
variable {A B A' B' C : Bundle s}

namespace Iso

def localMatch (e : B.Slot ≃ A.Slot)
    (grade : ∀ i, (A.wire (e i)).grade = (B.wire i).grade)
    (time : ∀ i, A.time (e i) = B.time i)
    (w : ∀ k i, (A.wire (e i)).basis k ≃ (B.wire i).basis k)
    (score : ∀ k i a, (B.scores i).val k (w k i a) = (A.scores (e i)).val k a) :
    Iso A B :=
  let r (k) : A.Row k ≃ B.Row k :=
    ((A.tuple k).trans ((Equiv.piCongrLeft (fun i => (A.wire i).basis k) e).symm.trans
      (Equiv.piCongrRight (w k)))).trans (B.tuple k).symm
  let reads (k a i) : B.tuple k (r k a) i = w k i (A.tuple k a (e i)) := by simp [r]
  ⟨e, grade, time, w, r, reads, fun _ _ => by
    simp only [Bundle.score, reads, score]
    conv_rhs => rw [← finsum_comp_equiv e]⟩

def empty (A : Bundle s) [IsEmpty A.Slot] : Iso A .one :=
  localMatch (Equiv.equivOfIsEmpty _ _) (fun i => Empty.elim i) (fun i => Empty.elim i)
     (fun _ i => Empty.elim i)
    (fun _ i => Empty.elim i)

def extract (A : Bundle s) (i : A.Slot) :
    Iso A (.leaf (A.wire i) (A.time i) (A.scores i) ⊗ᵦ A.sub (· ≠ i)) := by
  classical
  exact localMatch ((Equiv.sumComm ..).trans ((Equiv.optionEquivSumPUnit _).symm.trans
    (Equiv.optionSubtypeNe i))) (by rintro (_|_) <;> rfl) (by rintro (_|_) <;> rfl)
    (fun _ => Sum.rec (fun _ => .refl _) (fun _ => .refl _))
    (by rintro _ (_|_) _ <;> rfl)

def opp (e : Iso A B) : Iso A.opp B.opp :=
  ⟨e.slot,e.grade,e.time,e.wire,e.row,e.reads,by simp [e.score]⟩

def oppPair (A B : Bundle s) : Iso (A ⊗ᵦ B).opp (A.opp ⊗ᵦ B.opp) :=
  ⟨.refl _,fun _ => rfl,fun _ => rfl,fun _ _ => .refl _,fun _ => .refl _,fun _ _ _ => rfl,
    fun _ _ => by simpa using add_comm _ _⟩

end Iso

theorem Bundle.fold {P : Bundle s → Prop} (one : P .one)
    (leaf : ∀ X t c, P (.leaf X t c)) (pair : ∀ A B, P A → P B → P (A ⊗ᵦ B))
    (iso : ∀ A B, Iso A B → P B → P A) (A : Bundle s) : P A := by
  induction hn : Nat.card A.Slot using Nat.strong_induction_on generalizing A with | _ n ih =>
  cases isEmpty_or_nonempty A.Slot with
  | inl => exact iso _ _ (.empty _) one
  | inr hx =>
    obtain ⟨i⟩ := hx
    refine iso _ _ (.extract A i) (pair _ _ (leaf ..) (ih _ ?_ _ rfl))
    rw [← hn, ← Nat.card_congr (Iso.extract A i).slot]
    change _ < Nat.card (Unit ⊕ (A.sub (· ≠ i)).Slot)
    rw [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique]
    omega

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
