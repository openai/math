module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Lead
import Mathlib.Tactic.Ring

/-!
# Paying a spectator

Reduction to fully paid computations. On an unpaid active axis, drop to
zero width (where cohomology vanishes) by adding/subtracting a unary mark;
the remaining difference is a computation in which one more axis is paid.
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

/-- Pay one spectator `i`. -/
lemma fill_one {l : Route P S} (hl : l.Legal a) (hl' : l.pay = l.used)
    {i : ℕ} (hi : i ∉ l.pay) (hi' : i ∈ I)
    (h : ∀ p : P, 0 ≤ p → B.Pays I (l.cons (.tag i p))) :
    B.Pays I l := by
  intro d hd free
  have hiu : i ∉ l.used := by rwa [← hl']
  have hs : ((↑(insert i l.pay) : Set ℕ))ᶜ ⊆ (l.pay : Set ℕ)ᶜ :=
    Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.subset_insert ..))
  rw [sdiff_insert hi hi', Finset.prod_insert (by simp)]
  rcases le_total 0 (t.w d i) with hw | hw
  · obtain ⟨p,hp,he⟩ := B.pole_exists hw
    have h0 : B.χ l.cuts (d - mark i p) = 0 :=
      B.zero hl hl' (by simpa) hi (by simp [t.w_sub, he])
    have h1 := h p hp hd (free.subset hs)
    rw [Route.cuts, Job.val_tag, B.diff_tag hl hiu hp, h0, sub_zero, Route.fee, Job.fee, he,
        Route.pay, Job.payer_tag] at h1
    rw [h1]; ring
  · obtain ⟨p,hp,he⟩ := B.pole_exists (neg_nonneg.mpr hw)
    have hd' := Twist.axes_add_subset hd (axes_mark_mem hi' p)
    have free' : t.Pays (l.pay : Set ℕ)ᶜ (d + mark i p).2 0 := by simpa
    have h0 : B.χ l.cuts (d + mark i p) = 0 :=
      B.zero hl hl' free' hi (by simp [t.w_add, he])
    have w (j : ℕ) (hj : j ∈ I \ insert i l.pay) : t.w (d + mark i p) j = t.w d j := by
      have e := ne_of_mem_of_not_mem (Finset.mem_insert_self i _) (Finset.mem_sdiff.mp hj).2
      simp [t.w_add,e]
    have h1 := h p hp hd' (free'.subset hs)
    rw [Route.cuts, Job.val_tag, B.diff_tag hl hiu hp, h0, add_sub_cancel_right, zero_sub,
        Route.fee, Job.fee, he, Route.pay, Job.payer_tag, Finset.prod_congr rfl w] at h1
    rw [neg_eq_iff_eq_neg.mp h1]; ring

end Book

/-- Routes consisting of some tags followed by `l`. -/
inductive Tagged (l : Route P S) : Route P S → Prop
  | refl : Tagged l l
  | tag {m} (hm : Tagged l m) (i : ℕ) (p : P) : Tagged l (m.cons (.tag i p))

namespace Book
variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

def Solves (I : Finset ℕ) (l : Route P S) : Prop :=
  ∀ ⦃m⦄, Tagged l m → m.Legal a → m.pay = m.used → m.pay ⊆ I → B.Pays I m

/-- Suffices to solve with no spectators among active axes. -/
lemma solves_of_full {l : Route P S}
    (full : ∀ ⦃m⦄, Tagged l m → m.Legal a → m.pay = m.used → m.pay = I →
      ∀ ⦃d : Twist P S⦄, d.axes ⊆ I → B.χ m.cuts d = k I * m.fee t) :
    B.Solves I l := by
  intro m ht hm hm' hs
  induction u : (I \ m.pay).card using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases he : m.pay = I
    · exact B.pays_of_full he (full ht hm hm' he)
    have hnot : ¬ I ⊆ m.pay := fun h => he (Finset.Subset.antisymm hs h)
    obtain ⟨i,hi',hi⟩ := Finset.not_subset.mp hnot
    refine B.fill_one hm hm' hi hi' fun p hp =>
      ih _ ?_ (ht.tag i p) ⟨hp,by rwa [← hm'],hm⟩ (by simp [hm'])
        (Finset.insert_subset hi' hs) rfl
    rw [← u, sdiff_insert hi hi', Finset.card_insert_of_notMem (by simp)]
    exact Nat.lt_succ_self _

end Book

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
