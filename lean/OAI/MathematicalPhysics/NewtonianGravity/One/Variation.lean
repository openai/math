module

public import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Velocity changes of separated groups

The estimate of Paper I, Lemma "Uniform bound on velocity changes" (`X:variation`),
in the case needed here: sites that are centers of groups in an ordinary motion,
resolving all inter-group forces down to scale `r`. Velocity differences over any such
interval are bounded independently of its length. See `velocity_change_bound`.

As in the paper the proof uses projection to one dimension and induction on the
number of sites, splitting across large velocity gaps. We project *first* and qualitatively
keep track of a separated subsystem as we split, instead of quantifying over external-impulse
budgets. This isolates a simple combinatorial/continuous induction for scalar velocity curves.
-/

noncomputable section

open Set
open scoped Interval

namespace OAI.MathematicalPhysics.NewtonianGravity.One
namespace Variation

variable {κ : Type}

/-! ### The induction on number of sites -/

/-- On `I`, site set `s` is separated from its exterior by gaps ≥ `Q`. -/
def Free (v : κ → ℝ → ℝ) (Q : ℝ) (s : Finset κ) (I : Set ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∉ s, (∀ t ∈ I, Q ≤ v i t - v j t) ∨ (∀ t ∈ I, Q ≤ v j t - v i t)

/-- Constants for the velocity bound. -/
def factor : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + 2 * ((n : ℝ) + 1) * (1 + 2 * (factor n + 1))

lemma factor_nonneg (n) : 0 ≤ factor n := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => rw [factor]; positivity

variable {s : Finset κ}

/-- Split at a gap of size `D`, returning the part containing `i`. -/
lemma split {f : κ → ℝ} {D : ℝ} (hD : 0 ≤ D) {p q i : κ} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : s.card * D < f q - f p) (hi : i ∈ s) :
    ∃ t, t ⊂ s ∧ i ∈ t ∧ ∀ j ∈ t, ∀ k ∈ s, k ∉ t → D ≤ f j - f k ∨ D ≤ f k - f j := by
  -- Pick the lower boundary of the gap by minimizing value minus rank × gap size.
  let rank j := ({k ∈ s | f k < f j}).card
  obtain ⟨l, hl, hmin⟩ := s.exists_min_image (fun j ↦ f j - (rank j : ℝ) * D) ⟨p, hp⟩
  have hq' : f l < f q := by
    have hr : (rank l : ℝ) ≤ s.card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    linarith only [hpq, hmin p hp, mul_le_mul_of_nonneg_right hr hD,
      mul_nonneg (Nat.cast_nonneg (rank p)) hD]
  have gap (j k) (hk : k ∈ s) (hj : f j ≤ f l) (hjk : f l < f k) : D ≤ f k - f j := by
    have hr : rank l < rank k := by
      refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨hxs, hx⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxs, hx.trans hjk⟩
      · exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hl, hjk⟩))).2
    have hr' : (rank l : ℝ) + 1 ≤ rank k := by exact_mod_cast hr
    linarith only [hj, hmin k hk, mul_le_mul_of_nonneg_right hr' hD]
  rcases le_or_gt (f i) (f l) with h | h
  · refine ⟨{j ∈ s | f j ≤ f l}, ⟨Finset.filter_subset _ _, ?_⟩,
      Finset.mem_filter.mpr ⟨hi, h⟩, ?_⟩
    · exact fun hs ↦ hq'.not_ge (Finset.mem_filter.mp (hs hq)).2
    · intro j hj k hk hn
      have hk' : f l < f k := lt_of_not_ge fun e ↦ hn (Finset.mem_filter.mpr ⟨hk, e⟩)
      exact Or.inr (gap j k hk (Finset.mem_filter.mp hj).2 hk')
  · refine ⟨{j ∈ s | f l < f j}, ⟨Finset.filter_subset _ _, ?_⟩,
      Finset.mem_filter.mpr ⟨hi, h⟩, ?_⟩
    · exact fun hs ↦ lt_irrefl _ (Finset.mem_filter.mp (hs hl)).2
    · intro j hj k hk hn
      obtain ⟨hjs, hj⟩ := Finset.mem_filter.mp hj
      have hk' : f k ≤ f l := le_of_not_gt fun e ↦ hn (Finset.mem_filter.mpr ⟨hk, e⟩)
      exact Or.inl (gap k j hjs hk' hj)

variable {a b : ℝ}

/-- No first exit. -/
lemma no_exit {f : ℝ → ℝ} {B : ℝ} (hc : ContinuousOn f [[a, b]]) (ha : f a ≤ B)
    (improve : ∀ z ∈ [[a, b]], (∀ t ∈ [[a, z]], f t ≤ B) → f z < B) :
    f b < B := by
  by_contra! hb
  let bad := {t | t ∈ [[a, b]] ∧ B ≤ f t}
  have hk : IsCompact bad :=
    isCompact_uIcc.of_isClosed_subset
      (isCompact_uIcc.isClosed.isClosed_le continuousOn_const hc) (fun _ h ↦ h.1)
  obtain ⟨z, hz, hmin⟩ := hk.exists_isMinOn ⟨b, right_mem_uIcc, hb⟩
    (continuousOn_id.sub (continuousOn_const (c := a))).abs
  have sub := uIcc_subset_uIcc_left hz.1
  have first {t} (ht : t ∈ [[a, z]]) (hft : B ≤ f t) : t = z := by
    have h : |z - a| ≤ |t - a| := hmin ⟨sub ht, hft⟩
    rcases mem_uIcc.mp ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at h
      exact h₂.antisymm (sub_le_sub_iff_right a |>.mp <| (le_abs_self _).trans h)
    · rw [abs_of_nonpos (sub_nonpos.mpr h₂)] at h
      exact h₁.antisymm' (sub_le_sub_iff_right a |>.mp <|
        neg_le_neg_iff.mp ((neg_le_abs _).trans h))
  obtain ⟨u, hu, hfu⟩ := intermediate_value_uIcc (hc.mono sub) (mem_uIcc_of_le ha hz.2)
  obtain rfl := first hu hfu.ge
  refine hz.2.not_gt (improve _ hz.1 fun t ht ↦ ?_)
  rcases le_total (f t) B with h | h
  · exact h
  · exact (first ht h).symm ▸ hfu.le

variable {v : κ → ℝ → ℝ} {Q : ℝ} {I : Set ℝ}

/-- Induction statement: any free subset of at most `n` sites on a subinterval experiences
only small changes. -/
def Bound (v : κ → ℝ → ℝ) (Q : ℝ) (I : Set ℝ) (n : ℕ) : Prop :=
  ∀ (a b : ℝ) (_ : [[a, b]] ⊆ I) (s : Finset κ) (_ : s.card ≤ n)
    (_ : Free v Q s [[a, b]]), ∀ i ∈ s, v i b - v i a ≤ factor n * Q

/-- If the diameter is large at the starting epoch, split. As long as changes
are at most `B`, each group remains free; the induction hypothesis gives an even
better bound than `B`. -/
lemma large_diameter {n : ℕ} {B : ℝ}
    (hQ : 0 ≤ Q) (hc : ∀ i, ContinuousOn (v i) I)
    (ih : Bound v Q I n) (hB : factor n * Q < B)
    (hsub : [[a, b]] ⊆ I) (hn : s.card ≤ n + 1) (hf : Free v Q s [[a, b]])
    {p q : κ} (hp : p ∈ s) (hq : q ∈ s)
    (hgap : s.card * (Q + 2 * B) < v q a - v p a) :
    ∀ i ∈ s, |v i b - v i a| < B := by
  have hB0 : 0 ≤ B := (mul_nonneg (factor_nonneg n) hQ).trans hB.le
  have hD : 0 ≤ Q + 2 * B := by positivity
  have hs : s.Nonempty := ⟨p, hp⟩
  let φ t := s.sup' hs (fun i ↦ |v i t - v i a|)
  suffices h : φ b < B from (Finset.sup'_lt_iff hs).mp h
  apply no_exit (a := a)
  · exact ContinuousOn.finset_sup'_apply hs fun i _ ↦
      (((hc i).mono hsub).sub continuousOn_const).abs
  · refine (Finset.sup'_le_iff hs _).mpr fun i _ ↦ ?_
    rwa [sub_self, abs_zero]
  intro z hz hbefore
  have sub := uIcc_subset_uIcc_left hz
  have persist (j k) (hj : j ∈ s) (hk : k ∈ s) (h : Q + 2 * B ≤ v j a - v k a) :
      ∀ t ∈ [[a, z]], Q ≤ v j t - v k t := by
    intro t ht
    have all := (Finset.sup'_le_iff hs _).mp (hbefore t ht)
    linarith only [h, (abs_le.mp (all j hj)).1, (abs_le.mp (all k hk)).2]
  refine (Finset.sup'_lt_iff hs).mpr fun i hi ↦ ?_
  obtain ⟨g, hg, hi', hsplit⟩ := split (f := fun i ↦ v i a) hD hp hq hgap hi
  have hfree : Free v Q g [[a, z]] := by
    intro j hj k hk
    by_cases h : k ∈ s
    · exact (hsplit j hj k h hk).imp (persist j k (hg.1 hj) h) (persist k j h (hg.1 hj))
    · exact (hf j (hg.1 hj) k h).imp (fun e t ht ↦ e t (sub ht)) (fun e t ht ↦ e t (sub ht))
  have hI := sub.trans hsub
  have hg' : g.card ≤ n := Nat.le_of_lt_succ ((Finset.card_lt_card hg).trans_le hn)
  refine abs_sub_lt_iff.mpr ⟨(ih _ _ hI _ hg' hfree i hi').trans_lt hB, ?_⟩
  rw [uIcc_comm] at hI hfree
  exact (ih _ _ hI _ hg' hfree i hi').trans_lt hB

/-- Combinatorial part of the variation estimate. The cut hypothesis says some velocity
in any free group increases at most slightly over the interval (in either time direction). -/
lemma variation (hQ : 0 < Q) (hc : ∀ i, ContinuousOn (v i) I)
    (cut : ∀ (a b : ℝ) (_ : [[a, b]] ⊆ I) (s : Finset κ), s.Nonempty → Free v Q s [[a, b]] →
      ∃ j ∈ s, v j b - v j a ≤ Q)
    (n : ℕ) : Bound v Q I n := by
  induction n with
  | zero =>
    intro _ _ _ s hs _ i hi
    exact False.elim ((Finset.card_pos.mpr ⟨i, hi⟩).not_ge hs)
  | succ n ih =>
    intro a b hI s hs hf i hi
    -- B has slack over the inductive bound; T is the threshold diameter
    -- ensuring a split that survives such changes.
    let B := (factor n + 1) * Q
    let T := (n + 1 : ℝ) * (Q + 2 * B)
    have hB : factor n * Q < B :=
      mul_lt_mul_of_pos_right (lt_add_one _) hQ
    have hB0 : 0 ≤ B := (mul_nonneg (factor_nonneg n) hQ.le).trans hB.le
    have hD : 0 ≤ Q + 2 * B := by positivity
    have hT : s.card * (Q + 2 * B) ≤ T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hD
    have hBT : B ≤ T :=
      (show B ≤ Q + 2 * B by linarith only [hQ, hB0]).trans
        (le_mul_of_one_le_left hD (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    rw [show factor (n + 1) * Q = Q + 2 * T by rw [factor]; dsimp [T, B]; ring]
    have hB' : B ≤ Q + 2 * T := by linarith only [hBT, hB0, hQ]
    -- Compare with a site whose velocity didn't increase much. Either a large
    -- gap appears at one end (split there), or the comparison suffices directly.
    obtain ⟨j, hj, hjv⟩ := cut a b hI s ⟨i, hi⟩ hf
    rcases lt_or_ge T (v j a - v i a) with ha | ha
    · have h := large_diameter hQ.le hc ih hB hI hs hf hi hj (hT.trans_lt ha) i hi
      exact (abs_sub_lt_iff.mp h).1.le.trans hB'
    rcases lt_or_ge T (v i b - v j b) with hb | hb
    · rw [uIcc_comm] at hI hf
      have h := large_diameter hQ.le hc ih hB hI hs hf hj hi (hT.trans_lt hb) i hi
      exact (abs_sub_lt_iff.mp h).2.le.trans hB'
    linarith only [hjv, ha, hb]

/-! ### Bounding the impulse across a cut -/

/-- A bound on impulse via a majorizing derivative. -/
def Budget (I : Set ℝ) (p : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ f f' : ℝ → ℝ, (∀ x ∈ I, ∀ y ∈ I, f y - f x ≤ c) ∧
    ∀ t ∈ I, HasDerivAt f (f' t) t ∧ |p t| ≤ f' t

lemma budget_sum {p : κ → ℝ → ℝ} {c : κ → ℝ} (h : ∀ i ∈ s, Budget I (p i) (c i)) :
    Budget I (fun t ↦ ∑ i ∈ s, p i t) (∑ i ∈ s, c i) := by
  unfold Budget at h
  choose! f f' hf using h
  refine ⟨fun t ↦ ∑ i ∈ s, f i t, fun t ↦ ∑ i ∈ s, f' i t, ?_, ?_⟩
  · intro x hx y hy
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun i hi ↦ (hf i hi).1 x hx y hy)
  · intro t ht
    exact ⟨HasDerivAt.fun_sum (fun i hi ↦ ((hf i hi).2 t ht).1),
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i hi ↦ ((hf i hi).2 t ht).2)⟩

lemma Budget.impulse {p f : ℝ → ℝ} {c : ℝ} (h : Budget [[a, b]] p c)
    (hf : ∀ t ∈ [[a, b]], HasDerivAt f (p t) t) :
    |f b - f a| ≤ c := by
  wlog hab : a ≤ b
  · rw [uIcc_comm] at hf h
    rw [abs_sub_comm]
    exact this h hf (le_of_not_ge hab)
  rw [uIcc_of_le hab] at hf h
  obtain ⟨B, B', hb, hB⟩ := h
  apply le_trans _ (hb a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab))
  rw [← Real.norm_eq_abs]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t ↦ f t - f a) (f' := p)
    (B := fun t ↦ B t - B a) (B' := B')
    (fun t ht ↦ ((hf t ht).sub_const _).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hf t (Ico_subset_Icc_self ht)).sub_const _).hasDerivWithinAt)
    (by simp)
    (fun t ht ↦ ((hB t ht).1.sub_const _).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hB t (Ico_subset_Icc_self ht)).1.sub_const _).hasDerivWithinAt)
    (fun t ht ↦ (hB t (Ico_subset_Icc_self ht)).2)
    (right_mem_Icc.mpr hab)

/-- Compare with a scaled arctangent during a fast relative motion. -/
lemma flyby {p z z' : ℝ → ℝ} {r w : ℝ}
    (hr : 0 < r) (hw : 0 ≤ w)
    (hz : ∀ t ∈ I, HasDerivAt z (z' t) t)
    (hz' : ∀ t ∈ I, 1 / √r ≤ z' t)
    (hp : ∀ t ∈ I, |p t| ≤ 16 * w / (r ^ 2 + z t ^ 2)) :
    Budget I p (w * (64 / √r)) := by
  let k := 16 * w / √r
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨fun t ↦ k * Real.arctan (z t / r),
          fun t ↦ k * (1 / (1 + (z t / r) ^ 2) * (z' t / r)), ?_, ?_⟩
  · intro x hx y hy
    rw [← mul_sub, show w * (64 / √r) = k * 4 by unfold k; ring]
    apply mul_le_mul_of_nonneg_left _ hk
    linarith only [Real.arctan_lt_pi_div_two (z y / r),
      Real.neg_pi_div_two_lt_arctan (z x / r), Real.pi_le_four]
  · intro t ht
    refine ⟨((hz t ht).div_const r).arctan.const_mul k, (hp t ht).trans ?_⟩
    calc
      _ = k * (1 / (1 + (z t / r) ^ 2) * ((1 / √r) / r)) := by
        unfold k
        field_simp
        rw [Real.sq_sqrt hr.le]
      _ ≤ _ := by dsimp only; gcongr; exact hz' t ht

variable [Fintype κ]

lemma cancel [DecidableEq κ] (f : κ → κ → ℝ) (h : ∀ i j, f i j = -f j i) :
    ∑ i ∈ s, ∑ j, f i j = ∑ i ∈ s, ∑ j ∈ sᶜ, f i j := by
  have hz : ∑ i ∈ s, ∑ j ∈ s, f i j = 0 := by
    apply neg_eq_self.mp
    conv_rhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (h j i).symm
  conv_lhs =>
    arg 2; ext i; rw [← Finset.sum_add_sum_compl s (f i)]
  rw [Finset.sum_add_distrib, hz, zero_add]

/-- Apply the scalar variation lemma with a Newtonian-type force bound. -/
lemma scalar {r : ℝ} {m : κ → ℝ} (hm : ∀ i, 0 < m i)
    (x : κ → ℝ → ℝ) (p : κ → κ → ℝ → ℝ)
    (hr : 0 < r) (hQ : 1 / √r ≤ Q) (hmQ : (∑ i, m i) * (64 / √r) ≤ Q)
    (hx : ∀ i t, t ∈ [[a, b]] → HasDerivAt (x i) (v i t) t)
    (hv : ∀ i t, t ∈ [[a, b]] → HasDerivAt (fun u ↦ m i * v i u) (∑ j, p i j t) t)
    (ha : ∀ t ∈ [[a, b]], ∀ i j, p i j t = -p j i t)
    (hp : ∀ t ∈ [[a, b]], ∀ i j, i ≠ j →
      |p i j t| ≤ 16 * (m i * m j) / (r ^ 2 + (x i t - x j t) ^ 2)) :
    ∀ i, v i b - v i a ≤ factor (Fintype.card κ) * Q := by
  classical
  have hc (i) : ContinuousOn (v i) [[a, b]] := by
    have h : ContinuousOn (fun u ↦ m i * v i u) [[a, b]] :=
      fun t ht ↦ (hv i t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const (c := (m i)⁻¹) |>.mul h).congr
      (fun u _ ↦ (inv_mul_cancel_left₀ (hm i).ne' _).symm)
  suffices h : Bound v Q [[a, b]] (Fintype.card κ) by
    exact fun i ↦ h a b Subset.rfl Finset.univ le_rfl
      (fun _ _ j hj ↦ (hj (Finset.mem_univ _)).elim) i (Finset.mem_univ _)
  refine variation (lt_of_lt_of_le (by positivity) hQ) hc ?_ _
  intro l u sub s hs hf
  -- Bound the impulse to this free group via its exterior interactions.
  let P t := ∑ i ∈ s, m i * v i t
  let F t := ∑ i ∈ s, ∑ j ∈ sᶜ, p i j t
  have hP : ∀ t ∈ [[l, u]], HasDerivAt P (F t) t := by
    intro t ht
    rw [show F t = ∑ i ∈ s, ∑ j, p i j t from (cancel _ (ha t (sub ht))).symm]
    exact HasDerivAt.fun_sum fun i _ ↦ hv i t (sub ht)
  have hF : Budget [[l, u]] F (∑ i ∈ s, ∑ j ∈ sᶜ, m i * m j * (64 / √r)) := by
    refine budget_sum (fun i hi ↦ budget_sum (fun j hj ↦ ?_))
    replace hj := Finset.mem_compl.mp hj
    have hw : 0 ≤ m i * m j := mul_nonneg (hm i).le (hm j).le
    have hforce := fun t ht ↦ hp t (sub ht) i j (ne_of_mem_of_not_mem hi hj)
    rcases hf i hi j hj with h | h
    · exact flyby hr hw (fun t ht ↦ (hx i t (sub ht)).sub (hx j t (sub ht)))
        (fun t ht ↦ hQ.trans (h t ht)) hforce
    · refine flyby hr hw (fun t ht ↦ (hx j t (sub ht)).sub (hx i t (sub ht)))
        (fun t ht ↦ hQ.trans (h t ht)) ?_
      intro t ht
      simpa only [Pi.sub_apply, sub_sq_comm (x j t)] using hforce t ht
  -- In particular not all velocities increased by more than Q.
  by_contra! h
  apply not_lt_of_ge ((le_abs_self _).trans (hF.impulse hP))
  unfold P
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum_of_nonempty hs (fun i hi ↦ ?_)
  rw [← mul_sub, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  have hsum : ∑ j ∈ sᶜ, m j ≤ ∑ j, m j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ (hm j).le
  refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ (hmQ.trans_lt (h i hi))) (hm i)
  exact mul_le_mul_of_nonneg_right hsum (by positivity)

/-! ### Sites from an actual motion -/

lemma projected_force {ι : Type} {d : ℕ} {m : Mass ι} (hm : m.Pos)
    {s t : Finset ι} {q : Config ι d}
    {φ : V d →L[ℝ] ℝ} (hφ : ∀ x, |φ x| ≤ ‖x‖)
    {r : ℝ} (hr : 0 < r) (hs : cDiam s q ≤ r) (ht : cDiam t q ≤ r)
    (h : ∀ i ∈ s, ∀ j ∈ t, r ≤ ‖q i - q j‖) :
    |φ (m.cForce s t q)| ≤ 16 * (m.weight s * m.weight t) /
      (r ^ 2 + (φ (m.center s q) - φ (m.center t q)) ^ 2) := by
  rw [← map_sub]
  let y := φ (m.center s q - m.center t q)
  have hpos : 0 < r ^ 2 + y ^ 2 := by positivity
  have hroot : √(r ^ 2 + y ^ 2) ≤ r + |y| := by
    rw [Real.sqrt_le_left (by positivity), add_sq, sq_abs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  calc
    _ ≤ ‖m.cForce s t q‖ := hφ _
    _ ≤ m.weight s * m.weight t / (√(r ^ 2 + y ^ 2) / 4) ^ 2 := by
      refine hm.norm_cForce_le (by positivity) (fun i hi j hj ↦ ?_)
      have hs' : ‖m.center s q - q i‖ ≤ r := by
        rw [norm_sub_rev]
        exact (hm.norm_rel_le hi q).trans hs
      have ht' : ‖q j - m.center t q‖ ≤ r := (hm.norm_rel_le hj q).trans ht
      have hy : |y| ≤ r + (‖q i - q j‖ + r) :=
        (hφ _).trans <| (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add hs' ((norm_sub_le_norm_sub_add_norm_sub _ (q j) _).trans
            (add_le_add le_rfl ht')))
      linarith only [hroot, hy, h i hi j hj]
    _ = _ := by
      rw [div_pow, Real.sq_sqrt hpos.le, div_div_eq_mul_div, mul_comm _ ((4 : ℝ) ^ 2)]
      rw [show (4 : ℝ) ^ 2 = 16 by norm_num]

end Variation

open Variation

/-- Uniform variation estimate for a separated clustering.

For a partition into nonempty sites, during an interval where their diameters are at
most `r` and their mutual distances are at least `r`, each site (center of mass) velocity
changes by at most `C / √r`, uniformly in the length of the interval. -/
public theorem velocity_change_bound {ι κ : Type} {d : ℕ} [Fintype ι] [Fintype κ]
    {m : Mass ι} (hm : m.Pos) (c : κ → Finset ι)
    (hne : ∀ i, (c i).Nonempty)
    (hd : Pairwise (Function.onFun Disjoint c))
    (hc : ∀ p, ∃ i, p ∈ c i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ) (_ : 0 < r) (z : ℝ → Phase ι d) (a b : ℝ),
        (∀ t ∈ [[a, b]], HasDerivAt z ((m.vf d).vec (z t)) t) →
        (∀ t ∈ [[a, b]], ∀ i, cDiam (c i) (z t).1 ≤ r) →
        (∀ t ∈ [[a, b]], ∀ i j, i ≠ j →
          ∀ p ∈ c i, ∀ q ∈ c j, r ≤ ‖(z t).1 p - (z t).1 q‖) →
        ∀ i, ‖m.center (c i) (z b).2 - m.center (c i) (z a).2‖ ≤ C / √r := by
  classical
  have hcov : Finset.univ.biUnion c = Finset.univ := by
    refine Finset.eq_univ_of_forall (fun p ↦ Finset.mem_biUnion.mpr ?_)
    obtain ⟨i, hi⟩ := hc p
    exact ⟨i, Finset.mem_univ _, hi⟩
  let w i := m.weight (c i)
  have hw i : 0 < w i := hm.weight_pos (hne i)
  let B := max 1 ((∑ i, w i) * 64)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  let A := factor (Fintype.card κ)
  have hA : 0 ≤ A := factor_nonneg _
  refine ⟨A * B + 1, by positivity, ?_⟩
  intro r hr z a b hz hdiam hsep i
  -- Project onto a direction that recovers the norm of this change.
  obtain ⟨φ, hφ, hval⟩ := exists_dual_vector'' ℝ (m.center (c i) (z b).2 - m.center (c i) (z a).2)
  rw [RCLike.ofReal_real_eq_id, id_eq, map_sub] at hval
  rw [← hval]
  have hφ' x : |φ x| ≤ ‖x‖ :=
    (φ.le_of_opNorm_le hφ x).trans (one_mul _).le
  let x j t := φ (m.center (c j) (z t).1)
  let v j t := φ (m.center (c j) (z t).2)
  let p j k t := φ (m.cForce (c j) (c k) (z t).1)
  have hQ : 1 / √r ≤ B / √r :=
    div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  have hmQ : (∑ i, w i) * (64 / √r) ≤ B / √r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hx j t (ht : t ∈ [[a, b]]) : HasDerivAt (x j) (v j t) t := by
    have h := hasFDerivAt_fst.comp_hasDerivAt t (hz t ht)
    exact (φ.comp (m.center (c j))).hasFDerivAt.comp_hasDerivAt t h
  have hv j t (ht : t ∈ [[a, b]]) :
      HasDerivAt (fun u ↦ w j * v j u) (∑ k, p j k t) t := by
    dsimp only [p]
    rw [← map_sum, ← hm.smul_center_accel_cover hd hcov, map_smul, smul_eq_mul]
    refine HasDerivAt.const_mul _ ?_
    have h := hasFDerivAt_snd.comp_hasDerivAt t (hz t ht)
    exact (φ.comp (m.center (c j))).hasFDerivAt.comp_hasDerivAt t h
  apply le_trans (b := A * (B / √r))
  · refine scalar hw x p hr hQ hmQ hx hv ?_ ?_ i
    · intro t _ j k; dsimp only [p]; rw [m.cForce_swap, map_neg]
    · intro t ht j k hjk
      exact projected_force hm hφ' hr (hdiam t ht j) (hdiam t ht k) (hsep t ht j k hjk)
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)

end OAI.MathematicalPhysics.NewtonianGravity.One
