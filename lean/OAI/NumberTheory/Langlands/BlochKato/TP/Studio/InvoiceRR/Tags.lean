module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Book

/-!
# Invariance and scaling in one tag

Once every active axis is paid, we can replace a unary mark (paying
an axis untouched by other cuts) by any equal-cost mark on that axis:
by disjoint unary shift first arrange the width there equal to cost, so
both marks can be dropped by width-zero vanishing on the lower corner.

Consequently we have invariance under all effective unary shifts and
scaling on such axes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

namespace Book
variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

variable {l : Route P S} (hl : l.Legal a) (hl' : l.pay = l.used)
  {i : ℕ} (hi : i ∉ l.used) {p q r : P}

include hl hi

lemma diff_tag (hp : 0 ≤ p) (d) :
    B.χ (insert (mark i p) l.cuts) d = B.χ l.cuts d - B.χ l.cuts (d - mark i p) :=
  B.diff (c := .tag i p) ⟨hp,hi,hl⟩ _

lemma disjoint_tag (hp : 0 ≤ p) (hpr : p ⊓ r = 0) (d) :
    B.χ (insert (mark i p) l.cuts) (d + mark i r) = B.χ (insert (mark i p) l.cuts) d :=
  B.disjoint (l := l.cons (.tag i p)) ⟨hp,hi,hl⟩ (Set.mem_insert ..) hpr _

include hl'

lemma drop (hp : 0 ≤ p) (hd : d.axes ⊆ insert i l.pay) (hw : t.w d i = t.pole p) :
    B.χ (insert (mark i p) l.cuts) d = B.χ l.cuts d := by
  rw [B.diff_tag hl hi hp]
  have free := B.ok.pays_one_off
    (Twist.axes_sub_subset hd (axes_mark_mem (Finset.mem_insert_self i _) p))
  rw [B.zero hl hl' free (show i ∉ l.pay by rwa [hl']) (by simp [t.w_sub, hw]), sub_zero]

omit hl hi hl' in
include B in
private lemma two_fresh (hp : 0 ≤ p) (hq : 0 ≤ q) {b : ℝ} (hb : 0 ≤ b) :
    ∃ r : P, p ⊓ r = 0 ∧ q ⊓ r = 0 ∧ t.pole r = b := by
  obtain ⟨r,hr,hd,he⟩ := B.ok.fresh (p ⊔ q) b (hp.trans le_sup_left) hb
  rw [inf_comm] at hd
  refine ⟨_, le_antisymm ?_ (le_inf hp hr), le_antisymm ?_ (le_inf hq hr), he⟩
  · exact (inf_le_inf le_sup_left le_rfl).trans hd.le
  · exact (inf_le_inf le_sup_right le_rfl).trans hd.le

lemma swap_tag (hp : 0 ≤ p) (hq : 0 ≤ q) (he : t.pole p = t.pole q)
    (hd : d.axes ⊆ insert i l.pay) :
    B.χ (insert (mark i p) l.cuts) d = B.χ (insert (mark i q) l.cuts) d := by
  have hm := Finset.mem_insert_self i l.pay
  rcases le_total (t.w d i) (t.pole p) with h | h
  · obtain ⟨r,hp',hq',hr⟩ := B.two_fresh hp hq (sub_nonneg.mpr h)
    have hd' := Twist.axes_add_subset hd (axes_mark_mem hm r)
    have hw : t.w (d + mark i r) i = t.pole p := by simp [t.w_add, hr]
    rw [← B.disjoint_tag hl hi hp hp', ← B.disjoint_tag hl hi hq hq',
        B.drop hl hl' hi hp hd' hw, B.drop hl hl' hi hq hd' (hw.trans he)]
  · obtain ⟨r,hp',hq',hr⟩ := B.two_fresh hp hq (sub_nonneg.mpr h)
    have hd' := Twist.axes_sub_subset hd (axes_mark_mem hm r)
    have hw : t.w (d - mark i r) i = t.pole p := by simp [t.w_sub, hr]
    rw [← sub_add_cancel d (mark i r), B.disjoint_tag hl hi hp hp', B.disjoint_tag hl hi hq hq',
        B.drop hl hl' hi hp hd' hw, B.drop hl hl' hi hq hd' (hw.trans he)]

lemma shift_tag (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hd : d.axes ⊆ insert i l.pay) :
    B.χ (insert (mark i p) l.cuts) (d + mark i r) = B.χ (insert (mark i p) l.cuts) d := by
  obtain ⟨q,hq,hqr,he⟩ := B.ok.fresh r _ hr (B.pole_nonneg hp)
  have hd' := Twist.axes_add_subset hd (axes_mark_mem (Finset.mem_insert_self i _) r)
  rw [← B.swap_tag hl hl' hi hq hp he hd', B.disjoint_tag hl hi hq hqr,
      B.swap_tag hl hl' hi hq hp he hd]

variable [IsOrderedAddMonoid P]

lemma add_tag (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : d.axes ⊆ insert i l.pay) :
    B.χ (insert (mark i (p + q)) l.cuts) d =
      B.χ (insert (mark i p) l.cuts) d + B.χ (insert (mark i q) l.cuts) d := by
  have hd' := Twist.axes_sub_subset hd (axes_mark_mem (Finset.mem_insert_self i _) p)
  have h := B.shift_tag hl hl' hi hq hp hd'
  rw [sub_add_cancel] at h
  rw [h, B.diff_tag hl hi (add_nonneg hp hq), B.diff_tag hl hi hp, B.diff_tag hl hi hq,
      map_add, sub_add_eq_sub_sub, sub_add_sub_cancel]

lemma nsmul_tag (hp : 0 ≤ p) (hd : d.axes ⊆ insert i l.pay) (n : ℕ) :
    B.χ (insert (mark i (n • p)) l.cuts) d = n * B.χ (insert (mark i p) l.cuts) d := by
  induction n with
  | zero =>
    rw [zero_smul, B.diff_tag hl hi le_rfl]
    simp
  | succ n ih =>
    rw [succ_nsmul, B.add_tag hl hl' hi (nsmul_nonneg hp n) hp hd, ih,
        Nat.cast_succ, add_mul, one_mul]

end Book

omit [Lattice P] [PartialOrder S] [Turn S] in
lemma marks_congr {I : Finset ℕ} {p q : ℕ → P} (h : ∀ i ∈ I, p i = q i) :
    marks (S := S) I p = marks I q := by
  ext x
  exact ⟨fun ⟨i,hi,e⟩ => ⟨i,hi, by rwa [← h i hi]⟩,
    fun ⟨i,hi,e⟩ => ⟨i,hi, by rwa [h i hi]⟩⟩

omit [Lattice P] [PartialOrder S] [Turn S] in
lemma marks_erase {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) (p : ℕ → P) :
    marks (S := S) I p = insert (mark i (p i)) (marks (I.erase i) p) := by
  rw [← marks_insert, Finset.insert_erase hi]

namespace Book
variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

variable {p : ℕ → P} (hp : ∀ i ∈ I, 0 ≤ p i)
include hp

lemma diff_marks {i : ℕ} (hi : i ∉ I) (hp' : 0 ≤ p i) (d) :
    B.χ (marks (insert i I) p) d =
      B.χ (marks I p) d - B.χ (marks I p) (d - mark i (p i)) := by
  obtain ⟨l,hl,-,hu,hc⟩ := exists_tags a I p hp
  rw [marks_insert, ← hc]
  exact B.diff_tag hl (by rwa [hu]) hp' _

lemma shift_mark (hd : d.axes ⊆ I) {i : ℕ} (hi : i ∈ I) {q : P} (hq : 0 ≤ q) :
    B.χ (marks I p) (d + mark i q) = B.χ (marks I p) d := by
  obtain ⟨l,hl,he,hu,hc⟩ :=
    exists_tags a (I.erase i) p (fun j hj => hp j (Finset.mem_of_mem_erase hj))
  rw [marks_erase hi, ← hc]
  exact B.shift_tag hl (he.trans hu.symm) (by simp [hu]) (hp i hi) hq
    (by rwa [he, Finset.insert_erase hi])

lemma shift_marks (hd : d.axes ⊆ I) {q : ℕ → P} (hq : ∀ i ∈ I, 0 ≤ q i)
    {J : Finset ℕ} (hs : J ⊆ I) :
    B.χ (marks I p) (d + ∑ i ∈ J, mark i (q i)) = B.χ (marks I p) d := by
  induction J using Finset.induction_on generalizing d with
  | empty => simp
  | @insert i J hi ih =>
    obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
    rw [Finset.sum_insert hi, ← add_assoc,
        ih (Twist.axes_add_subset hd (axes_mark_mem hi' _)) hs,
        B.shift_mark hp hd hi' (hq i hi')]

variable [IsOrderedAddMonoid P]

private lemma scale_some (hd : d.axes ⊆ I) (n : ℕ) {J : Finset ℕ} (hs : J ⊆ I) :
    B.χ (marks I (fun i => if i ∈ J then n • p i else p i)) d =
      (n : ℝ)^J.card * B.χ (marks I p) d := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
    let q (K : Finset ℕ) (j : ℕ) := if j ∈ K then n • p j else p j
    have hq (j) (hj : j ∈ I.erase i) : 0 ≤ q J j := by
      have h := hp j (Finset.mem_of_mem_erase hj)
      unfold q
      split
      · exact nsmul_nonneg h _
      · exact h
    obtain ⟨l,hl,he,hu,hc⟩ := exists_tags a _ _ hq
    have hb (j) (hj : j ∈ I.erase i) : q (insert i J) j = q J j := by
      simp [q,(Finset.mem_erase.mp hj).1]
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc, ← ih hs,
        marks_erase hi' (q (insert i J)), marks_erase hi' (q J),
        marks_congr hb, ← hc,
        show q (insert i J) i = n • p i by simp [q], show q J i = p i by simp [q,hi]]
    exact B.nsmul_tag hl (he.trans hu.symm) (by simp [hu]) (hp i hi')
      (by rwa [he, Finset.insert_erase hi']) n

lemma scale_marks (hd : d.axes ⊆ I) (n : ℕ) :
    B.χ (marks I (fun i => n • p i)) d = (n : ℝ)^I.card * B.χ (marks I p) d := by
  rw [← B.scale_some hp hd n (Finset.Subset.refl I), marks_congr (fun i hi => ite_eq_left hi)]

end Book

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
