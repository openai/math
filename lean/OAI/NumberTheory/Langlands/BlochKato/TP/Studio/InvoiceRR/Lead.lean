module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InvoiceRR.Tags
import Mathlib.Tactic.Ring

/-!
# Fully marked unary base case by leading terms

Mixed differences across a large box see only the top term in Euler
length. In all directions in the box we stay strictly positive; thus
only the leading asymptotic along straight rays is needed. When
the box spans all active axes, scaling of the marks (and independence
of unary shift) recovers an **exact** formula at the original scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter
open scoped Topology

namespace InvoiceRR

variable {P S : Type} [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]

lemma sdiff_insert {I J : Finset ℕ} {i : ℕ} (hi : i ∉ J) (hi' : i ∈ I) :
    I \ J = insert i (I \ insert i J) := by
  ext j
  by_cases e : j = i
  · simp [e, hi, hi']
  · simp [e]

namespace Book
variable {t : Bed P S ℝ} {a : Roads S} {k : Finset ℕ → ℝ}
  (B : Book t a k) {d : Twist P S} {I : Finset ℕ}

variable [IsOrderedAddMonoid P]

lemma lead_marks (hd : d.axes ⊆ I)
    {J : Finset ℕ} (hs : J ⊆ I) {p : ℕ → P} (hp : ∀ i ∈ J, 0 ≤ p i)
    {v : Twist P S} (hv : v.axes ⊆ I) (hv' : v.2 = 0)
    (pos : ∀ i ∈ I, 0 < t.shift v i) (gt : ∀ i ∈ J, t.pole (p i) < t.shift v i) :
    Tendsto (fun n : ℕ => B.χ (marks J (fun i => n • p i)) (d + n • v) / (n : ℝ)^I.card)
      atTop (𝓝 (k I * (∏ i ∈ J, t.pole (p i)) * ∏ i ∈ I \ J, t.shift v i)) := by
  induction J using Finset.induction_on generalizing v with
  | empty => simpa using B.lead hd hv hv' pos
  | @insert i J hi ih =>
    obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
    simp only [Finset.mem_insert, forall_eq_or_imp] at hp gt
    obtain ⟨hp0,hp⟩ := hp
    obtain ⟨gt0,gt⟩ := gt
    have h1 := ih hs hp hv hv' pos gt
    let v' := v - mark i (p i)
    have here : t.shift v' i = t.shift v i - t.pole (p i) := by simp [v']
    have same (j) (e : i ≠ j) : t.shift v' j = t.shift v j := by simp [v', e]
    have hv2 : v'.axes ⊆ I := Twist.axes_sub_subset hv (axes_mark_mem hi' _)
    have pos2 (j) (hj : j ∈ I) : 0 < t.shift v' j := by
      by_cases e : i = j
      · rw [← e, here]
        exact sub_pos.mpr gt0
      · rw [same j e]
        exact pos j hj
    have gt2 (j) (hj : j ∈ J) : t.pole (p j) < t.shift v' j := by
      rw [same j (ne_of_mem_of_not_mem hj hi).symm]
      exact gt j hj
    have h2 := ih hs hp hv2 (by simp [v',hv']) pos2 gt2
    have hp' : i ∉ I \ insert i J := by simp
    rw [sdiff_insert hi hi', Finset.prod_insert hp'] at h1 h2
    rw [here, Finset.prod_congr rfl (fun _ hj => same _ (ne_of_mem_of_not_mem hj hp').symm)] at h2
    rw [Finset.prod_insert hi]
    convert h1.sub h2 using 2
    · rename_i n
      rw [B.diff_marks (fun j hj => nsmul_nonneg (hp j hj) n) hi (nsmul_nonneg hp0 n),
          sub_div]
      simp only [v', map_nsmul, smul_sub, ← add_sub_assoc]
    · ring

/-- Euler length for tags paying all active axes. -/
lemma full_marks (hd : d.axes ⊆ I) {p : ℕ → P} (hp : ∀ i ∈ I, 0 ≤ p i) :
    B.χ (marks I p) d = k I * ∏ i ∈ I, t.pole (p i) := by
  choose q hq w using fun i =>
    B.pole_exists (add_nonneg (le_max_right (t.pole (p i)) 0) zero_le_one)
  let v : Twist P S := ∑ i ∈ I, mark i (q i)
  have hv : v.axes ⊆ I := Twist.axes_sum_subset (fun i hi => axes_mark_mem hi _)
  have gt (i) (hi : i ∈ I) : t.pole (p i) < t.shift v i := by
    simp [v,Finsupp.single_apply,hi]
    rw [w]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have pos (i) (hi : i ∈ I) : 0 < t.shift v i :=
    lt_of_le_of_lt (B.pole_nonneg (hp i hi)) (gt i hi)
  have h := B.lead_marks hd (Finset.Subset.refl I) hp hv (by simp [v,Prod.snd_sum]) pos gt
  rw [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnv : n • v = ∑ i ∈ I, mark i (n • q i) := by simp [v,Finset.smul_sum]
  rw [hnv, B.shift_marks (fun i hi => nsmul_nonneg (hp i hi) n) hd
    (fun i _ => nsmul_nonneg (hq i) n) (Finset.Subset.refl I),
    B.scale_marks hp hd, mul_div_cancel_left₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne'))]

end Book

end InvoiceRR

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
