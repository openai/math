module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pre.Control
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Sending a label by wire; width geometry
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical
variable {O K I : Type} [CommRing O] [CommRing K] [Algebra O K] {s : Set I}

namespace Pre

variable (C : Pre O K s) {α : Type}

def wire (p : Finset I) (N : ℕ) : C.V :=
  ∑ j ∈ Finset.range N, C.mark (.tag p j)

lemma note_duplicate (m : α → Mark I) (x : α → C.V) :
    C.note (fun j => C.label (m j) (C.label (m j) (x j))) =
      C.note (fun j => C.label (m j) (x j)) := by
  simp only [note_label,← mul_assoc,← note_mark_zip]
  congr 1
  exact C.note_mark_eq (by simp [Nat.pair_eq_pair])

lemma note_keep (m : α → Mark I) (x : α → C.V) (i : s)
    (p : α → Prop) [DecidablePred p]
    (det : ∀ j k, m j i = m k i → p j → p k) :
    C.note (fun j => if p j then C.label (m j) (x j) else 0) ≤
      C.note (fun j => C.label (m j) (x j)) := by
  rw [← C.note_duplicate m x]
  apply C.note_mask m (fun i' n => i' = i → ∃ k, m k i = n ∧ p k)
  intro j
  constructor
  · exact fun h i' e => ⟨j,by rw [e],h⟩
  · intro h
    obtain ⟨k,e,hk⟩ := h i rfl
    exact det k j e hk

lemma note_send (i : s) (p : Finset I) (hi : i.val ∈ p)
    (m : α → Mark I) (b : α → ℕ) (N) (hb : ∀ j, b j < N)
    (det : ∀ j k, m j i = m k i → b j = b k) (x : α → C.V) :
    C.note (fun j => C.label ((m j).zip (.tag p (b j))) (x j)) ≤
      C.note (fun j => C.t (C.label (m j) (x j)) (C.wire p N)) := by
  let l (a : α × ℕ) := (m a.1).zip (.tag p a.2)
  have h : C.note (fun a : α × ℕ => if b a.1 = a.2 then C.label (l a) (x a.1) else 0) ≤
      C.note (fun a => C.t (C.label (m a.1) (x a.1)) (C.mark (.tag p a.2))) := by
    refine le_trans (C.note_keep _ _ i _ ?_) ?_
    · intro a c e ha
      simp only [l, Mark.zip_apply,Mark.tag_apply, ite_eq_left hi,Nat.pair_eq_pair] at e
      rw [← det _ _ e.1,ha,e.2]
    · simp only [l,note_label,note_mark_zip,note_t]
      exact (mul_right_comm ..).le
  apply note_lin_le h
  intro _ _ _ f g e j
  rw [wire,map_sum,map_sum]
  symm
  calc
    _ = ∑ n ∈ Finset.range N, f (if b j = n then C.label (l (j,n)) (x j) else 0) :=
      Finset.sum_congr rfl fun n _ => (e (j,n)).symm
    _ = _ := by rw [← map_sum]; simp [hb,l]

lemma note_wire (i : s) (p : Finset I) (hi : i.val ∈ p)
    (m n : α → Mark I) (b : α → ℕ) (N) (hb : ∀ j, b j < N)
    (det : ∀ j k, m j i = m k i → b j = b k)
    (use : ∀ (r : s) j k, m j r = m k r → (r.val ∈ p → b j = b k) → n j r = n k r)
    (x : α → C.V) :
    C.note (fun j => C.label (n j) (x j)) ≤
      C.note (fun j => C.t (C.label (m j) (x j)) (C.wire p N)) := by
  refine le_trans ?_ (C.note_send i p hi m b N hb det x)
  rw [note_label,note_label]
  refine Doc.mul_mono (C.note_mark_le ?_) le_rfl
  intro r j k e
  simp only [Mark.zip_apply,Nat.pair_eq_pair] at e
  exact use r j k e.1 (fun h => by simpa [h] using e.2)

lemma bill_wire (q : Finset α) (i : s) (p : Finset I) (hi : i.val ∈ p)
    (m n : α → Mark I) (b : α → ℕ) (N) (hb : ∀ j ∈ q, b j < N)
    (det : ∀ j ∈ q, ∀ k ∈ q, m j i = m k i → b j = b k)
    (use : ∀ (r : s), ∀ j ∈ q, ∀ k ∈ q,
      m j r = m k r → (r.val ∈ p → b j = b k) → n j r = n k r)
    (x : α → C.V) :
    C.bill (∑ j ∈ q, C.label (n j) (x j)) ≤
      C.bill (∑ j ∈ q, C.label (m j) (x j)) * C.bill (C.wire p N) := by
  rw [← bill_t]
  apply bill_lin_le (C.note_wire (α := q) i p hi
    (m ∘ Subtype.val) (n ∘ Subtype.val) (b ∘ Subtype.val) N
    (fun j => hb j j.property) (fun j k => det j j.property k k.property)
    (fun r j k => use r j j.property k k.property) (x ∘ Subtype.val))
  intro _ _ _ f g e
  rw [map_sum,map_sum,LinearMap.sum_apply,map_sum]
  exact Finset.sum_congr rfl fun j hj => e ⟨j,hj⟩

lemma bill_wire_tag (p N) :
    C.bill (C.wire p N) =
      C.bill (∑ j ∈ Finset.range N, C.label (.tag p j) C.u) := by
  have e : C.t (C.wire p N) C.u =
      ∑ j ∈ Finset.range N, C.t (C.mark (.tag p j)) C.u := by rw [wire,map_sum,LinearMap.sum_apply]
  change _ = C.bill (∑ j ∈ Finset.range N, C.t (C.mark (.tag p j)) C.u)
  rw [← e,bill_t,bill_u,mul_one]

lemma bill_wire_two (p) : C.bill (C.wire p 2) = C.bill (C.pair p C.u C.u) := by
  rw [C.bill_wire_tag,Finset.sum_range_succ,Finset.sum_range_one]
  rfl

lemma bill_wire_mono {p q : Finset I} (pq : p ⊆ q) (N) :
    C.bill (C.wire p N) ≤ C.bill (C.wire q N) := by
  have h : C.note (fun j => C.mark (.tag p j)) ≤ C.note (fun j => C.mark (.tag q j)) := by
    refine C.note_mark_le (fun i j k e => ?_)
    by_cases hi : i.val ∈ p
    · simpa [hi,pq hi] using e
    · simp [hi]
  exact bill_lin_le h (fun f g e => by simp [wire,e])

lemma bill_wire_union [DecidableEq I] {p q : Finset I} (i : s)
    (ip : i.val ∈ p) (iq : i.val ∈ q) (N) :
    C.bill (C.wire (p ∪ q) N) ≤ C.bill (C.wire p N) * C.bill (C.wire q N) := by
  rw [C.bill_wire_tag,C.bill_wire_tag p]
  apply C.bill_wire _ i q iq _ _ id N
  · exact fun _ h => Finset.mem_range.mp h
  · simp [ip]
  · intro r j _ k _ e g
    by_cases h : r.val ∈ q
    · rw [show j = k from g h]
    · by_cases g : r.val ∈ p
      · simpa [h,g] using e
      · simp [h,g]

lemma mark_singleton (i : s) (j) :
    C.mark (.tag {i.val} j) = C.act i ((C.frame i).c j) C.u := by
  have h (k : s) (hk : k ∉ ({i} : Finset s)) : Mark.tag {i.val} j k = 0 := by
    simp [show k.val ≠ i.val from fun e => hk (by rw [Subtype.ext e]; simp)]
  rw [C.mark_eq _ h,C.op_singleton]
  simp [col]

lemma bill_wire_singleton (i : s) (N) :
    C.bill (C.wire {i.val} N) ≤ 1 := by
  have e : C.wire {i.val} N =
      C.act i (∑ j ∈ Finset.range N, (C.frame i).c j) C.u := by
    simp only [wire,C.mark_singleton,map_sum,LinearMap.sum_apply]
  rw [e]
  exact (gives_act i.property _ (fun _ : Unit => C.u)).note_le

lemma bill_relabel (q : Finset α) (m n : α → Mark I)
    (det : ∀ (i : s), ∀ j ∈ q, ∀ k ∈ q, m j i = m k i → n j i = n k i)
    (x : α → C.V) :
    C.bill (∑ j ∈ q, C.label (n j) (x j)) ≤
      C.bill (∑ j ∈ q, C.label (m j) (x j)) := by
  have h : C.note (fun j : q => C.label (n j) (x j)) ≤
      C.note (fun j : q => C.label (m j) (x j)) := by
    rw [note_label,note_label]
    exact Doc.mul_mono (C.note_mark_le fun i j k => det i _ j.property _ k.property) le_rfl
  apply bill_lin_le h
  intro _ _ _ f g e
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun j hj => e ⟨j,hj⟩

lemma bill_add_pair (p : Finset I) (x y) :
    C.bill (x + y) ≤ C.bill (C.pair p x y) := by
  apply bill_lin_le (C.note_le_label (Mark.tag p) (fun j => if j = 0 then x else y))
  intro _ _ _ f g e
  simpa [pair,tag] using congrArg₂ (· + ·) (e 0) (e 1)

end Pre

namespace Charge

variable {C : Pre O K s} (P : Charge C) {p q : Finset I}

lemma wire_two (hp : Active s p) : P.h (C.wire p 2) = (2 : ℝ) ^ P.width p := by
  rw [P.bill_eq (C.bill_wire_two p),P.pair hp (C.lives_u _) (C.lives_u _),P.unit]
  by_cases h : P.width p = 0
  · simp [soft,h]
  · simp [soft,h,one_add_one_eq_two]

lemma width_mono (hp : Active s p) (hq : Active s q) (sub : p ⊆ q) :
    P.width p ≤ P.width q := by
  rw [← Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num),
    ← P.wire_two hp, ← P.wire_two hq]
  exact P.bill_le (C.bill_wire_mono sub 2)

lemma width_singleton {i : I} (hi : i ∈ s) : P.width {i} = 0 := by
  have hp : Active s {i} := ⟨Finset.singleton_nonempty _, by simpa⟩
  apply le_antisymm _ (P.width_nonneg hp)
  rw [← Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num),
    ← P.wire_two hp,Real.rpow_zero, ← P.unit]
  exact P.bill_le (C.bill_wire_singleton ⟨i,hi⟩ 2)

lemma width_union [DecidableEq I] (hp : Active s p) (hq : Active s q)
    (hne : (p ∩ q).Nonempty) :
    P.width (p ∪ q) ≤ P.width p + P.width q := by
  have h : Active s (p ∪ q) :=
    ⟨hp.1.mono Finset.subset_union_left, by simpa using Set.union_subset hp.2 hq.2⟩
  obtain ⟨i,hi⟩ := hne
  obtain ⟨ip,iq⟩ := Finset.mem_inter.mp hi
  rw [← Real.rpow_le_rpow_left_iff (show (1 : ℝ) < 2 by norm_num),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← P.wire_two h, ← P.wire_two hp,
    ← P.wire_two hq,← P.prod]
  apply P.bill_le
  rw [Pre.bill_t]
  exact C.bill_wire_union ⟨i,hp.2 ip⟩ ip iq _

lemma add_le_soft {x y} (hp : Active s p) (hx : C.Lives p x) (hy : C.Lives p y) :
    P.h (x + y) ≤ soft (P.width p) (P.h x) (P.h y) :=
  (P.bill_le (C.bill_add_pair p x y)).trans (P.pair hp hx hy).le

end Charge

namespace Room

variable {k : Type} [NormedField k] [IsUltrametricDist k]
  (C : Room k s) {p q : Finset I}

lemma width_mono (hp : Active s p) (hq : Active s q) (sub : p ⊆ q) :
    C.width p ≤ C.width q := C.charge.width_mono hp hq sub

lemma width_singleton {i : I} (hi : i ∈ s) : C.width {i} = 0 :=
  C.charge.width_singleton hi

lemma width_union [DecidableEq I] (hp : Active s p) (hq : Active s q)
    (hne : (p ∩ q).Nonempty) :
    C.width (p ∪ q) ≤ C.width p + C.width q :=
  C.charge.width_union hp hq hne

lemma add_le_soft {x y} (hp : Active s p) (hx : C.Lives p x) (hy : C.Lives p y) :
    C.h (x + y) ≤ soft (C.width p) (C.h x) (C.h y) :=
  C.charge.add_le_soft hp hx hy

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
