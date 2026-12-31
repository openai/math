module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Region
public import OAI.NumberTheory.Langlands.BlochKato.Price.Charge.Till

/-!
# Width law on finite sums
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Charge

variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}
variable {C : Pre O K s} (P : Charge C) {p : Finset I} {α : Type}

private lemma region_width (hp : Active s p) :
    (P.pull (C.region hp.2).hom).width p = P.width p := by
  unfold width
  let r := C.region hp.2
  change Real.log (P.h (r.inc (r.pre.pair p r.pre.u r.pre.u))) / _ = _
  rw [r.inc_pair subset_rfl,r.inc_u]

lemma h_sum_tag [Fintype α] (hp : Active s p)
    (n : α → ℕ) (inj : Function.Injective n) (x : α → C.V) (hx : ∀ i, C.Lives p (x i)) :
    P.h (∑ i, C.tag p (n i) (x i)) = softs (P.width p) (fun i => P.h (x i)) := by
  let r := C.region hp.2
  let y (i) : r.pre.V := ⟨x i,hx i⟩
  have e : P.h (∑ i, C.tag p (n i) (x i)) =
      (P.pull r.hom).h (∑ i, r.pre.tag p (n i) (y i)) := by
    change _ = P.h (r.inc _)
    rw [map_sum]
    simp only [r.inc_tag subset_rfl]
    rfl
  rw [e, ← ofBill_bill, r.pre.bill_sum_tag rfl _ _ inj.injOn, ofBill_sum _ hp.1]
  rw [show (P.pull r.hom).width p = _ from region_width P hp]
  simp only [ofBill_bill]
  rfl

lemma h_sum_le_softs [Fintype α] (hp : Active s p)
    (x : α → C.V) (hx : ∀ i, C.Lives p (x i)) :
    P.h (∑ i, x i) ≤ softs (P.width p) (fun i => P.h (x i)) := by
  let r := C.region hp.2
  let y (i) : r.pre.V := ⟨x i,hx i⟩
  have e : P.h (∑ i, x i) = (P.pull r.hom).h (∑ i, y i) := by
    change _ = P.h (r.inc _)
    rw [map_sum]
    rfl
  rw [e,← ofBill_bill]
  refine ((P.pull r.hom).ofBill_mono (r.pre.bill_sum_le _ y)).trans_eq ?_
  rw [ofBill_sum _ hp.1, show (P.pull r.hom).width p = _ from region_width P hp]
  simp only [ofBill_bill]
  rfl

lemma h_sum_tag_on (hp : Active s p) (q : Finset α)
    (n : α → ℕ) (inj : Set.InjOn n q) (x : α → C.V)
    (hx : ∀ i ∈ q, C.Lives p (x i)) :
    P.h (∑ i ∈ q, C.tag p (n i) (x i)) =
      softs (P.width p) (fun i : q => P.h (x i)) := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ]
  exact P.h_sum_tag hp _ (fun i j h => Subtype.ext (inj i.property j.property h)) _
    (fun i => hx i i.property)

lemma h_sum_le_softs_on (hp : Active s p) (q : Finset α)
    (x : α → C.V) (hx : ∀ i ∈ q, C.Lives p (x i)) :
    P.h (∑ i ∈ q, x i) ≤ softs (P.width p) (fun i : q => P.h (x i)) := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ]
  exact P.h_sum_le_softs hp _ (fun i => hx i i.property)

/-- A nonempty full wire on the patch. The empty wire has price zero. -/
lemma h_mark_sum (hp : Active s p) (q : Finset α) (hq : q.Nonempty)
    (n : α → ℕ) (inj : Set.InjOn n q) :
    P.h (∑ i ∈ q, C.mark (.tag p (n i))) = (q.card : ℝ) ^ (P.width p) := by
  have e : C.t (∑ i ∈ q, C.mark (.tag p (n i))) C.u =
      ∑ i ∈ q, C.tag p (n i) C.u := by
    rw [map_sum,LinearMap.sum_apply]; rfl
  conv_lhs => rw [← mul_one (P.h _), ← P.unit, ← P.prod]
  have : Nonempty q := hq.to_set.to_subtype
  rw [e,h_sum_tag_on P hp q n inj _ (fun _ _ => C.lives_u _)]
  simp only [P.unit]
  rw [softs_const (P.width_nonneg hp) zero_le_one,Fintype.card_coe,mul_one]

end Charge

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s : Set I}
  (C : Room k s) {p : Finset I} {α : Type}

lemma h_sum_tag [Fintype α] (hp : Active s p)
    (n : α → ℕ) (inj : Function.Injective n) (x : α → C.V) (hx : ∀ i, C.Lives p (x i)) :
    C.h (∑ i, C.tag p (n i) (x i)) = softs (C.width p) (fun i => C.h (x i)) :=
  C.charge.h_sum_tag hp n inj x hx

lemma h_sum_le_softs [Fintype α] (hp : Active s p)
    (x : α → C.V) (hx : ∀ i, C.Lives p (x i)) :
    C.h (∑ i, x i) ≤ softs (C.width p) (fun i => C.h (x i)) :=
  C.charge.h_sum_le_softs hp x hx

lemma h_sum_tag_on (hp : Active s p) (q : Finset α)
    (n : α → ℕ) (inj : Set.InjOn n q) (x : α → C.V)
    (hx : ∀ i ∈ q, C.Lives p (x i)) :
    C.h (∑ i ∈ q, C.tag p (n i) (x i)) =
      softs (C.width p) (fun i : q => C.h (x i)) :=
  C.charge.h_sum_tag_on hp q n inj x hx

lemma h_sum_le_softs_on (hp : Active s p) (q : Finset α)
    (x : α → C.V) (hx : ∀ i ∈ q, C.Lives p (x i)) :
    C.h (∑ i ∈ q, x i) ≤ softs (C.width p) (fun i : q => C.h (x i)) :=
  C.charge.h_sum_le_softs_on hp q x hx

lemma h_mark_sum (hp : Active s p) (q : Finset α) (hq : q.Nonempty)
    (n : α → ℕ) (inj : Set.InjOn n q) :
    C.h (∑ i ∈ q, C.mark (.tag p (n i))) = (q.card : ℝ) ^ (C.width p) :=
  C.charge.h_mark_sum hp q hq n inj

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
