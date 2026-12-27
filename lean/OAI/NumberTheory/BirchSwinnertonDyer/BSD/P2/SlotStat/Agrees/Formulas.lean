module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Det
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Status
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Wide

/-!
# Forms of the Riemann–Roch conclusions

* `rr_...` Euler formulas.
* `at_...` concentration in various cases.
* `root`, `leaf` marking steps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat

namespace BSD.P2.SlotStat.Agrees

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]
  [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]
  [IsOrderedAddMonoid S] [Apart S] [RREnergy S] [ParentEdges S]
  [IsOrderedAddMonoid P]
variable {b : SlotStat (Twist I P S)} {s : Finset I}
  {ps : List (Cut (Twist I P S))} {c : ℝ} {D : Twist I P S}

section

variable (h : b.Agrees s ps c)
include h

lemma rr_acyclic (ha : (D.graph.induce s).IsAcyclic) : b.euler ps D = c * D.rrDet s :=
  h.rr (.acyclic ha)

lemma rr_star {i} (hi : i ∈ s) (hs : D.seam.StarOn s i) :
    b.euler ps D = c * D.rrStar s i := by
  rw [h.rr (.star hs), D.rrDet_star hi hs]

lemma rr_null (hn : D.seam.NullOn s) :
    b.euler ps D = c * ∏ i ∈ s, D.width i := by
  rw [h.rr (.null hn), D.rrDet_null hn]

lemma neg_degree {k : ℤ} (hk : k < 0) : b.betti ps D k = 0 :=
  h.lower (Finset.empty_subset _) (by simp) (by simpa)

lemma high_degree {k : ℤ} (hk : (s.card : ℤ) < k) : b.betti ps D k = 0 :=
  h.upper (Finset.empty_subset _) (by simp) (by simpa)

lemma euler_eq_sum (D) :
    b.euler ps D = ∑ k ∈ Finset.Icc (0 : ℤ) s.card, (-1 : ℝ)^k * b.betti ps D k := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  simp only [Finset.mem_coe, Finset.mem_Icc]
  by_contra hn
  have hz : b.betti ps D k = 0 := by
    rcases (show k < 0 ∨ (s.card : ℤ) < k by omega) with hlo|hhi
    · exact h.neg_degree hlo
    · exact h.high_degree hhi
  simp [Function.mem_support,hz] at hk

lemma vanishes {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ s)
    (hl : (-D).BigOn u 0) (hr : D.BigOn v 0) (hc : s.card < u.card + v.card) :
    b.Vanishes ps D := by
  intro k
  by_cases hk : k < u.card
  · exact h.lower hu hl hk
  · exact h.upper hv hr (by omega)

lemma at_euler {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ s)
    (hl : (-D).BigOn u 0) (hr : D.BigOn v 0) (hc : s.card = u.card + v.card) :
    b.At ps D u.card ((-1)^u.card * b.euler ps D) := by
  rw [← zpow_natCast]
  apply at_of_concentrated
  intro k ne
  by_cases hk : k < u.card
  · exact h.lower hu hl hk
  · exact h.upper hv hr (by omega)

lemma at_rr (hp : D.Peels s) {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ s)
    (hl : (-D).BigOn u 0) (hr : D.BigOn v 0) (hc : s.card = u.card + v.card) :
    b.At ps D u.card ((-1)^u.card * (c * D.rrDet s)) := by
  rw [← h.rr hp]
  exact h.at_euler hu hv hl hr hc

lemma at_big_euler (hw : D.BigOn s 0) : b.At ps D 0 (b.euler ps D) := by
  simpa using h.at_euler (Finset.empty_subset _) (Finset.Subset.refl _) (by simp) hw (by simp)

lemma at_big (hp : D.Peels s) (hw : D.BigOn s 0) : b.At ps D 0 (c * D.rrDet s) := by
  rw [← h.rr hp]
  exact h.at_big_euler hw

lemma at_wide (hp : D.Peels s) (hw : D.Wide) : b.At ps D 0 (c * D.rrDet s) :=
  h.at_big hp (hw.bigOn _)

lemma at_small (hp : D.Peels s) (hw : (-D).BigOn s 0) :
    b.At ps D s.card ((-1)^s.card * (c * D.rrDet s)) :=
  h.at_rr hp (Finset.Subset.refl _) (Finset.empty_subset _) hw (by simp) (by simp)

lemma at_star {i} (hi : i ∈ s) (hs : D.seam.StarOn s i) (hw : D.BigOn s 0) :
    b.At ps D 0 (c * D.rrStar s i) := by
  rw [← h.rr_star hi hs]
  exact h.at_big_euler hw

lemma at_null (hn : D.seam.NullOn s) (hw : ∀ i ∈ s, 0 ≤ D.width i) :
    b.At ps D 0 (c * ∏ i ∈ s, D.width i) := by
  rw [← h.rr_null hn]
  exact h.at_big_euler (.of_null hn hw)

lemma at_balanced {t} (hp : D.Peels s) (hb : D.Balanced s t) :
    b.At ps D t.card ((-1)^t.card * (c * D.rrDet s)) := by
  apply h.at_rr hp hb.subset hb.subset
  · exact .of_null hb.null.neg fun i hi => by simp [hb.width i hi]
  · exact .of_null hb.null fun i hi => (hb.width i hi).ge
  · rw [hb.card,two_mul]

lemma betti_zero_of_nonpos {i} (hi : i ∈ s) (hw : D.width i ≤ 0) : b.betti ps D 0 = 0 :=
  h.lower (Finset.singleton_subset_iff.mpr hi) (by simpa) (by simp)

lemma betti_zero_null (hn : D.seam.NullOn s) :
    b.betti ps D 0 = c * ∏ i ∈ s, max (D.width i) 0 := by
  by_cases hw : ∀ i ∈ s, 0 ≤ D.width i
  · rw [(h.at_null hn hw).betti]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => (max_eq_left (hw i hi)).symm)
  · push Not at hw
    obtain ⟨i,hi,hneg⟩ := hw
    rw [h.betti_zero_of_nonpos hi hneg.le,
      Finset.prod_eq_zero hi (max_eq_right hneg.le), mul_zero]

lemma at_rr_abs (hp : D.Peels s) {u v : Finset I} (hu : u ⊆ s) (hv : v ⊆ s)
    (hl : (-D).BigOn u 0) (hr : D.BigOn v 0) (hc : s.card = u.card + v.card) :
    b.At ps D u.card (c * |D.rrDet s|) := by
  have ha := h.at_rr hp hu hv hl hr hc
  rw [← abs_of_nonneg (h.isLES.nonneg_of_at ha)] at ha
  simpa [abs_mul,abs_pow,abs_of_nonneg h.nonneg] using ha

lemma at_null_mixed (hn : D.seam.NullOn s) :
    b.At ps D (s.filter fun i => D.width i < 0).card (c * ∏ i ∈ s, |D.width i|) := by
  rw [← Finset.abs_prod, ← D.rrDet_null hn]
  apply h.at_rr_abs (.null hn) (Finset.filter_subset ..) (Finset.filter_subset
    (fun i => ¬ D.width i < 0) _)
  · exact .of_null (hn.neg.mono (Finset.filter_subset ..)) (fun i hi => by
      simpa using (Finset.mem_filter.mp hi).2.le)
  · exact .of_null (hn.mono (Finset.filter_subset ..)) (fun _ hi =>
      le_of_not_gt (Finset.mem_filter.mp hi).2)
  · exact (Finset.card_filter_add_card_filter_not _).symm

lemma vanishes_null (hn : D.seam.NullOn s) {i} (hi : i ∈ s) (hw : D.width i = 0) :
    b.Vanishes ps D := by
  have hz : ∏ i ∈ s, |D.width i| = 0 := Finset.prod_eq_zero hi (by simp [hw])
  simpa [hz] using h.at_null_mixed hn

/-- The normalization is uniquely determined by the degree zero length on
a reference twist with strictly positive widths and trivial graph. -/
lemma norm_unique (hn : D.seam.NullOn s) (hw : ∀ i ∈ s, 0 < D.width i) {c'}
    (he : b.betti ps D 0 = c' * ∏ i ∈ s, D.width i) : c = c' :=
  mul_right_cancel₀ (Finset.prod_pos hw).ne'
    ((h.at_null hn (fun i hi => (hw i hi).le)).betti.symm.trans he)

/-- Growing a marked forest: add an isolated vertex with unary mark. -/
lemma root [d : DecidableEq I] {i} (hi : i ∈ s) (p : Cut P) :
    b.Agrees (s.erase i) (unaryCut i p :: ps) (c * mass p.val) := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq I)]
  exact h.root_of_eq hi p rfl

/-- Growing a marked forest: add a leaf along a directed edge. -/
lemma leaf [d : DecidableEq I] {i j} (hi : i ∈ s) (hj : j ∉ s)
    (p : Cut S) (hp : toParent p.val) :
    b.Agrees (s.erase i) (seamCut i j p :: ps) (c * mass p.val) := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq I)]
  exact h.leaf_of_eq hi hj p hp rfl

end

lemma at_empty (h : b.Agrees ∅ ps c) (D) : b.At ps D 0 c := by
  simpa using h.at_big (D := D) (by simp) (by simp)

lemma rr_singleton {i} (h : b.Agrees {i} ps c) (D) :
    b.euler ps D = c * D.width i := by rw [h.rr (by simp), D.rrDet_singleton]

section

variable [Fintype I] (h : b.Agrees Finset.univ ps c)
include h

lemma rr_univ [DecidableEq I] (ha : D.graph.IsAcyclic) :
    b.euler ps D = c * D.rrMatrix.det := by
  rw [h.rr (.of_acyclic ha), D.rrDet_univ]

lemma rr_null_univ (hn : D.Null) :
    b.euler ps D = c * ∏ i, D.width i :=
  h.rr_null (SeamTuple.Null.nullOn hn _)

lemma at_null_univ (hn : D.Null) (hw : ∀ i, 0 ≤ D.width i) :
    b.At ps D 0 (c * ∏ i, D.width i) :=
  h.at_null (SeamTuple.Null.nullOn hn _) (fun i _ => hw i)

end

section


variable [DecidableEq I] {i j : I}
variable (h : b.Agrees {i,j} ps c)
include h

lemma rr_pair (ne : i ≠ j) (D) :
    b.euler ps D = c * (D.width i * D.width j - rrEnergy (D.seam i j)) := by
  rw [h.rr (by simp), D.rrDet_pair ne]

lemma at_pair_big (ne : i ≠ j) (hw : D.BigOn {i,j} 0) :
    b.At ps D 0 (c * (D.width i * D.width j - rrEnergy (D.seam i j))) := by
  rw [← D.rrDet_pair ne]
  exact h.at_big (by simp) (by simpa)

lemma at_pair_small (ne : i ≠ j) (hw : (-D).BigOn {i,j} 0) :
    b.At ps D 2 (c * (D.width i * D.width j - rrEnergy (D.seam i j))) := by
  rw [← D.rrDet_pair ne]
  simpa [ne] using h.at_small (D := D) (by simp) (by simpa)

lemma at_pair_mixed (ne : i ≠ j) (hw : D.width i * D.width j ≤ 0) :
    b.At ps D 1 (c * (rrEnergy (D.seam i j) - D.width i * D.width j)) := by
  obtain ⟨a,ha,hwa⟩ : ∃ a ∈ ({i,j} : Finset I), D.width a ≤ 0 := by
    by_contra! hz
    exact (not_lt_of_ge hw) (mul_pos (hz i (by simp)) (hz j (by simp)))
  obtain ⟨a',ha',hwa'⟩ : ∃ a' ∈ ({i,j} : Finset I), 0 ≤ D.width a' := by
    by_contra! hz
    exact (not_lt_of_ge hw) (mul_pos_of_neg_of_neg (hz i (by simp)) (hz j (by simp)))
  have H := h.at_euler (D := D) (Finset.singleton_subset_iff.mpr ha)
    (Finset.singleton_subset_iff.mpr ha') (by simpa) (by simpa) (by simp [ne])
  simpa [h.rr_pair ne, ← mul_neg] using H

lemma at_pair_zero (ne : i ≠ j) (hw : D.width i = 0 ∨ D.width j = 0) :
    b.At ps D 1 (c * rrEnergy (D.seam i j)) := by
  have hz := mul_eq_zero.mpr hw
  simpa [hz] using h.at_pair_mixed ne hz.le

end

end BSD.P2.SlotStat.Agrees

end OAI.NumberTheory.BirchSwinnertonDyer
