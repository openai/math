module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Product

/-!
# Combining tests to simulate the minimum
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

section
variable {k I : Type} [Field k] {s : Set I} {p : Finset I}
  {P Q : Pencil k I}

namespace Pencil

def stamp (P : Pencil k I) (m : Mark I) : Pencil k I :=
  ∑ n ∈ P.support, Finsupp.single (m.zip n) (P n)

def duo (P Q : Pencil k I) (p : Finset I) :=
  P.stamp (.tag p 0) + Q.stamp (.tag p 1)

lemma stamp_apply (P : Pencil k I) (m n r) :
    P.stamp m (r.zip n) = if m = r then P n else 0 := by
  by_cases e : P n = 0 <;> simp [e,stamp,Finsupp.finsetSum_apply,Finsupp.single_apply,Mark.zip_eq_zip,ite_and,
    Finset.sum_ite_irrel]

lemma On.stamp (h : P.On s) {m : Mark I} (hm : m.On s) : (P.stamp m).On s := by
  intro r hr
  by_contra hr'
  apply Finsupp.mem_support_iff.mp hr
  rw [Pencil.stamp,Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun n hn => Finsupp.single_eq_of_ne
    (fun e => hr' (e ▸ hm.zip (h n hn)))

lemma On.duo (hp : P.On s) (hq : Q.On s) (le : (↑p : Set I) ⊆ s) :
    (P.duo Q p).On s := by
  intro m hm
  rcases Finset.mem_union.mp (Finsupp.support_add hm) with h|h
  · exact hp.stamp (Mark.on_tag_of_subset le _) m h
  · exact hq.stamp (Mark.on_tag_of_subset le _) m h

end Pencil

lemma Mark.tag_injective (hp : p.Nonempty) : Function.Injective (tag p) := by
  obtain ⟨i,hi⟩ := hp
  intro a b e
  simpa [hi] using congrArg (· i) e

lemma Pencil.space_duo (P Q : Pencil k I) (hp : p.Nonempty) :
    P.space ≤ (P.duo Q p).space := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,rfl⟩
  apply Submodule.subset_span
  refine ⟨(Mark.tag p 0).zip m, ?_⟩
  rw [duo,Finsupp.add_apply,stamp_apply,stamp_apply,ite_eq_left rfl,
    ite_eq_right ((Mark.tag_injective hp).ne (by decide)),add_zero]

def Test.both (t u : Test k I) (hp : p.Nonempty) : Test k I :=
  ⟨t.P.mul u.P,(t.Q.mul u.P).duo (t.P.mul u.Q) p,
    (Pencil.space_mul_mono t.spans le_rfl).trans (Pencil.space_duo _ _ hp)⟩

lemma Test.On.both {t u : Test k I} (ht : t.On s) (hu : u.On s) (hp : Active s p) :
    (t.both u hp.1).On s :=
  ⟨ht.1.mul hu.1,(ht.2.mul hu.1).duo (ht.1.mul hu.2) hp.2⟩

namespace Pre
variable {O : Type} [CommRing O] [Algebra O k] (C : Pre O k s)

lemma note_eval_stamp {α : Type} (P : α → Pencil k I) (m : α → Mark I) (z) :
    C.note (fun j => C.eval ((P j).stamp (m j)) z) =
      C.note (fun j => C.label (m j) (C.eval (P j) z)) := by
  let x (w : α × Mark I) := plug z (P w.1 w.2)
  have h : C.note (fun w : α × Mark I => C.label ((m w.1).zip w.2) (x w)) =
      C.note (fun w => C.label (m w.1) (C.label w.2 (x w))) := by simp [mul_assoc]
  apply note_lin h
  intro _ _ _ f g e j
  rw [← evalAt_apply,Pencil.stamp,map_sum,map_sum]
  conv => rhs; rw [eval_eq,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [evalAt_apply,eval_single]; exact e (j,i)

lemma bill_eval_duo (P Q : Pencil k I) (p : Finset I) (z) :
    C.bill (C.eval (P.duo Q p) z) = C.bill (C.pair p (C.eval P z) (C.eval Q z)) := by
  apply bill_lin (C.note_eval_stamp (fun n => if n = 0 then P else Q) (Mark.tag p) z)
  intro _ _ _ f g e
  rw [← evalAt_apply,Pencil.duo,map_add,pair,map_add,map_add]
  exact congrArg₂ (· + ·) (e 0) (e 1)

end Pre

end

lemma Pre.bill_pair_proj {O K I : Type} [CommRing O] [CommRing K] [Algebra O K]
    {s : Set I} (C : Pre O K s) {p} (hp : Active s p) (x y) :
    C.bill x ≤ C.bill (C.pair p x y) ∧ C.bill y ≤ C.bill (C.pair p x y) := by
  let v (i : ℕ) := if i = 0 then x else y
  have hm := Mark.on_tag_of_subset hp.2
  let h (j) := C.note_pick (Mark.tag p) hm _ (hm j) v
  suffices ∀ j : ℕ, j = 0 ∨ j = 1 → C.bill (v j) ≤ C.bill (C.pair p x y) from
    ⟨this 0 (.inl rfl), this 1 (.inr rfl)⟩
  intro j hj
  apply bill_lin_le (h j)
  intro _ _ _ f g e
  change _ = g (C.label (.tag p 0) (v 0) + C.label (.tag p 1) (v 1))
  rw [map_add,← e,← e]
  simp only [(Mark.tag_injective hp.1).eq_iff]
  rcases hj with rfl|rfl <;> simp

namespace Room
variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} (C : Room k s) {p : Finset I} {t u : Test k I}

lemma profile_both (ht : t.On s) (hu : u.On s) (hp : Active s p) :
    C.profile (t.both u hp.1) ≤ min (C.profile t) (C.profile u) := by
  refine le_min (C.profile_le_of_eval (ht.both hu hp) (C.profile_nn _) ?_)
    (C.profile_le_of_eval (ht.both hu hp) (C.profile_nn _) ?_) <;>
    intro z <;> simp only [Test.both] <;>
    rw [C.h_bill_eq (C.bill_eval_duo ..)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.h_bill_le (C.bill_pair_proj hp _ _).1)
      (C.profile_nn _))
    rw [C.h_bill_eq (C.bill_eval_mul_left ..),C.h_bill_eq (C.bill_eval_mul_left ..)]
    exact C.eval_le_profile ht _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.h_bill_le (C.bill_pair_proj hp _ _).2)
      (C.profile_nn _))
    rw [C.h_bill_eq (C.bill_eval_mul_right ..),C.h_bill_eq (C.bill_eval_mul_right ..)]
    exact C.eval_le_profile hu _

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
