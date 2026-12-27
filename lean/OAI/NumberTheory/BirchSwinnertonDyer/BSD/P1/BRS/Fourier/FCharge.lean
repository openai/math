module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Base

/-!
# Counting inversions by diameters

For BRS interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace Fourier

open Complex Set Filter MeasureTheory
open scoped Real Topology

variable {z : ℂ}

def low (X x : ℝ) : ℂ := x + I * ofReal X⁻¹

lemma re_low (X x) : (low X x).re = x := by simp [low]
lemma im_low (X x) : (low X x).im = X⁻¹ := by simp [low]

/-! Diameter indices (excluding the one straddling zero). -/

abbrev Triple := Sigma fun _ : ℕ => ℕ × ℕ

def triples (X : ℝ) : Finset Triple :=
  (Finset.Icc 1 ⌊X⌋₊).sigma fun k => k.divisors ×ˢ (k+2).divisors

def spanD (t : Triple) : ℝ := t.2.1 * (t.2.2 : ℝ)
def diameter (t : Triple) : Set ℝ := Ioo (t.1 / spanD t) ((t.1 + 2) / spanD t)
def level (t : Triple) : ℤ := t.2.1 + (t.2.2 : ℤ)

def ticket (L : ℤ) (t : Triple) (x : ℝ) : ℝ :=
  if L ≤ level t then (diameter t).indicator 1 x else 0

/-- Overestimate number of inversions with level ≥ L. -/
def count (X : ℝ) (L : ℤ) (x : ℝ) : ℝ :=
  (if L ≤ 2 then 1 else 0) + ∑ t ∈ triples X, ticket L t |x|

variable {X x : ℝ} {L cap : ℤ}

private lemma indicator_one_nonneg (s : Set ℝ) (y : ℝ) : 0 ≤ s.indicator (1 : ℝ → ℝ) y :=
  indicator_nonneg (fun _ _ => zero_le_one) y

lemma ticket_nonneg (L t x) : 0 ≤ ticket L t x := by
  unfold ticket
  split
  · exact indicator_one_nonneg ..
  · exact le_rfl

lemma count_nonneg (X L x) : 0 ≤ count X L x :=
  add_nonneg (by split <;> simp) (Finset.sum_nonneg fun t _ => ticket_nonneg ..)

/-- Either the straddling diameter, or another diameter with given
level. -/
private def Paid (X x : ℝ) (cap : ℤ) : Prop :=
  cap = 2 ∨ ∃ t ∈ triples X, cap = level t ∧ |x| ∈ diameter t

private lemma debit (hc : L ≤ cap) (h : Paid X x cap) :
    1 + count X (cap + 1) x ≤ count X L x := by
  have monoD (t : Triple) : ticket (cap + 1) t |x| ≤ ticket L t |x| := by
    rw [ticket]
    split
    · rw [ticket, _root_.ite_eq_left (by omega)]
    exact ticket_nonneg ..
  unfold count
  rcases h with rfl|⟨t, ht, rfl, hmem⟩
  · have h' : ¬ (2:ℤ)+1 ≤ 2 := by decide
    rw [_root_.ite_eq_right h', zero_add, _root_.ite_eq_left hc]
    exact add_le_add le_rfl (Finset.sum_le_sum fun t _ => monoD t)
  rw [add_left_comm]
  refine add_le_add (by split_ifs <;> first | omega | simp) ?_
  rw [← le_sub_iff_add_le, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => sub_nonneg.mpr (monoD t)) ht)
  simp [ticket, hc, hmem]

private lemma pay_pos {m n s : ℤ} {y P : ℝ} (hy : |y| = |x|) (hx : |x| ≤ 1)
    (hs : 0 < s) (hm : m ∣ s) (hn : n ∣ s+2)
    (hp : P = ↑(m*n)) (hp0 : 0 < P) (hpX : P < X)
    (hl : s < y * P) (hr : y * P < s + 2) :
    Paid X x (|m| + |n|) := by
  let t : Triple := ⟨s.natAbs, m.natAbs, n.natAbs⟩
  have hsp : 0 < (s:ℝ) := by exact_mod_cast hs
  have e : |x| = y := hy.symm.trans (abs_of_pos
    (pos_of_mul_pos_left (hsp.trans hl) hp0.le))
  have hsX : s < X :=
    (hl.trans_le (mul_le_of_le_one_left hp0.le (e ▸ hx))).trans hpX
  have coe (a : ℤ) : (a.natAbs : ℝ) = |(a:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have he : (s.natAbs : ℝ) = s := by rw [coe, abs_of_pos hsp]
  right
  refine ⟨t, ?_, by simp [level, t], ?_⟩
  · rw [triples, Finset.mem_sigma, Finset.mem_product, Finset.mem_Icc]
    have h6 : s.natAbs + 2 = (s+2).natAbs := by omega
    exact ⟨⟨Int.natAbs_pos.mpr hs.ne', Nat.le_floor (he ▸ hsX.le)⟩,
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hm, by change s.natAbs ≠ 0; omega⟩,
      Nat.mem_divisors.mpr ⟨h6.symm ▸ Int.natAbs_dvd_natAbs.mpr hn, by omega⟩⟩
  · have span : spanD t = P := by
      simp only [spanD, t, coe]
      rw [← abs_mul, ← Int.cast_mul, ← hp, abs_of_pos hp0]
    rw [diameter, e, span, mem_Ioo, div_lt_iff₀ hp0, lt_div_iff₀ hp0]
    rw [show (t.1 : ℝ) = s from he]
    exact ⟨hl, hr⟩

private lemma diameter_data {s r w P : ℝ} (hw : w = P * X⁻¹)
    (hX : 0 < X) (h : (s-r)*(s+2-r)+w^2 < 0) :
    s < r ∧ r < s+2 ∧ P < X := by
  have h1 : (s+1-r)^2 + w^2 < 1 := by linarith
  have h2 := sq_nonneg (s+1-r)
  have hw1 : w < 1 := by nlinarith
  have habs : |s+1-r| < 1 := by
    simpa using sq_lt_sq.mp (show (s+1-r)^2 < 1^2 by linarith [sq_nonneg w])
  rw [abs_lt] at habs
  rw [hw, ← div_eq_mul_inv, div_lt_one hX] at hw1
  exact ⟨by linarith, by linarith, hw1⟩

private lemma pay_diameter {m n s : ℤ} {P : ℝ} (hx : |x| ≤ 1) (hX : 0 < X)
    (hs : s ≠ 0) (hs' : s+2 ≠ 0) (hm : m ∣ s) (hn : n ∣ s+2)
    (hp : P = ↑(m*n)) (hp0 : 0 < P)
    (h : (s-x*P)*(s+2-x*P) + (P*X⁻¹)^2 < 0) :
    Paid X x (|m| + |n|) := by
  obtain ⟨hl, hr, hpX⟩ := diameter_data rfl hX h
  rcases show 0 < s ∨ 0 < -(s+2) ∨ s = -1 by omega with hs|hs|rfl
  · exact pay_pos rfl hx hs hm hn hp hp0 hpX hl hr
  · rw [add_comm]
    refine pay_pos (abs_neg x) hx hs (dvd_neg.mpr hn)
      (by rw [show -(s+2)+2 = -s by ring, dvd_neg]; exact hm)
      (by rw [mul_comm n m, ← hp]) hp0 hpX ?_ ?_
    · push_cast
      rwa [neg_mul, neg_lt_neg_iff]
    · push_cast
      linarith only [hl]
  · left
    have hab {a : ℤ} (ha : a ∣ 1) : |a| = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one ha) with rfl|rfl <;> simp
    rw [hab (dvd_neg.mp hm), hab hn]
    decide

private lemma half_disk_id (a b c d x y : ℝ) :
    ((a-c)*(-d-b)-x*((a-c)*(a+c))) * ((a+c)*(d-b)-x*((a-c)*(a+c))) +
      (((a-c)*(a+c))*y)^2 =
    (a-c)*(a+c) * ((a*x+b)^2 + (a*y)^2 - ((c*x+d)^2 + (c*y)^2)) := by ring

private lemma half_disk {a b c d s : ℤ} (h : ‖a * low X x + b‖ < ‖c * low X x + d‖)
    (es : s = (a-c)*(-d-b)) (es' : s+2 = (a+c)*(d-b))
    {P : ℝ} (hp : P = ↑((a-c)*(a+c))) (hp0 : 0 < P) :
    (s-x*P)*(s+2-x*P) + (P*X⁻¹)^2 < 0 := by
  have hs := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simp [Complex.sq_norm, normSq_apply, re_low, im_low, ← pow_two] at hs
  rw [show (s:ℝ)+2 = ↑((a+c)*(d-b)) by exact_mod_cast es', hp, es]
  rw [hp] at hp0
  push_cast at hp0 ⊢
  rw [half_disk_id]
  exact mul_neg_of_pos_of_neg hp0 (sub_neg.mpr hs)

/-- Along reduction; on steps still requiring inversion
track the first-column dominance and level. -/
def Step (w : ℂ) (L : ℤ) (z : ℂ) : Prop :=
  ∃ a b c d : ℤ,
    a*d - b*c = 1 ∧ Odd (b+d) ∧ c*w+d ≠ 0 ∧
    a*w+b = z * (c*w+d) ∧ (‖z‖ < 1 → |c| < |a| ∧ L ≤ 2*|a|)

lemma step_start (w : ℂ) : Step w 2 w := by
  refine ⟨1, 0, 0, 1, ?_⟩
  simp

variable {a b c d : ℤ}

private lemma pay_inversion (hx : |x| ≤ 1) (hX : 0 < X)
    (h : ‖a * low X x + b‖ < ‖c * low X x + d‖)
    (hac : |c| < |a|) (hd : a*d-b*c=1) (ho : Odd (b+d)) :
    Paid X x (2*|a|) := by
  have hm : 0 < (a-c)*(a+c) := by linarith only [sq_lt_sq.mpr hac]
  let s := (a-c)*(-d-b)
  have es : s+2 = (a+c)*(d-b) := by unfold s; linarith only [hd]
  let P : ℝ := ↑((a-c)*(a+c))
  have hp : 0 < P := Int.cast_pos.mpr hm
  obtain ⟨t, ht⟩ := ho
  rw [show 2*|a| = |a-c| + |a+c| by simp only [abs_eq_max_neg] at hac ⊢; omega]
  obtain ⟨hm1, hm2⟩ := (mul_ne_zero_iff.mp hm.ne')
  refine pay_diameter (s := s) hx hX ?_ ?_ (dvd_mul_right ..) ?_ rfl hp
    (half_disk h rfl es rfl hp)
  · exact mul_ne_zero hm1 (by omega)
  · rw [es]; exact mul_ne_zero hm2 (by omega)
  · rw [es]; exact dvd_mul_right ..

private lemma norm_S_gt (h0 : z ≠ 0) (hn : ‖z‖ < 1) : 1 < ‖S z‖ := by
  rw [norm_S, one_lt_inv₀ (norm_pos_iff.mpr h0)]
  exact hn

private lemma carry {w : ℂ} (h0 : z ≠ 0) (hn : ‖z‖ < 1)
    (hd : a*d-b*c=1) (ho : Odd (b+d)) (hc : c*w+d ≠ 0)
    (e : a*w+b = z * (c*w+d)) (hac : |c| < |a|) :
    Step w (2*|a|+1) (fold (S z)) := by
  obtain ⟨l, hl⟩ := exists_fold (S z)
  rw [hl]
  refine ⟨2*l*a-c, 2*l*b-d, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hd]
  · obtain ⟨u, hu⟩ := ho
    exact ⟨l*b+u-d, by linarith only [hu]⟩
  · rw [e]
    exact mul_ne_zero h0 hc
  · rw [add_mul]
    have : S z * (a*w+b) = -(c*w+d) := by rw [e, S, neg_mul, inv_mul_cancel_left₀ h0]
    rw [this]
    push_cast
    ring
  · intro hn'
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact (norm_S_gt h0 hn).not_gt (by simpa using hn')
    have hle : 2*|a| ≤ |2*l*a| := by
      rw [abs_mul, abs_mul, abs_of_pos (by decide : (0:ℤ) < 2)]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by decide) (abs_pos.mpr hl0)) (abs_nonneg _)
    have htri := abs_sub_abs_le_abs_sub (2*l*a) c
    omega

private lemma advance (hx : |x| ≤ 1) (hX : 0 < X) (h0 : z ≠ 0) (hn : ‖z‖ < 1)
    (h : Step (low X x) L z) :
    ∃ L', 1 + count X L' x ≤ count X L x ∧ Step (low X x) L' (fold (S z)) := by
  obtain ⟨a, b, c, d, hd, ho, hc, e, h⟩ := h
  obtain ⟨hac, hL⟩ := h hn
  refine ⟨2*|a|+1, debit hL (pay_inversion hx hX ?_ hac hd ho), carry h0 hn hd ho hc e hac⟩
  rw [e, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) hn

/-! Pointwise estimate by counting, weighted for inversion. -/

def r (X : ℝ) := X ^ (1/4 : ℝ)

lemma r_pos (h : 0 < X) : 0 < r X := Real.rpow_pos_of_pos h _

lemma r_le (hx : 0 ≤ x) (h : x ≤ X) : r x ≤ r X :=
  Real.rpow_le_rpow hx h (by norm_num)

lemma r_one : r 1 = 1 := Real.one_rpow _

private lemma r_phi (hz : 0 < z.im) : r z.im * ‖phi 1 z‖ = r (S z).im := by
  rw [im_S, phi, show (-1:ℂ)/2 = ofReal (-(1/2)) by push_cast; ring,
    norm_cpow_real, norm_mul, norm_neg, norm_I, one_mul, Real.rpow_neg (norm_nonneg _)]
  unfold r
  rw [Real.div_rpow hz.le (sq_nonneg _), ← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num [div_eq_mul_inv]

private lemma heights (hX : 0 < X) (lo : X⁻¹ ≤ z.im) (hn : ‖z‖ < 1) :
    X⁻¹ ≤ (S z).im ∧ (S z).im ≤ X := by
  have hi : 0 < X⁻¹ := by positivity
  have h := (hi.trans_le lo).trans_le (im_le_norm z)
  constructor
  · rw [im_S]
    exact lo.trans (le_div_self (hi.le.trans lo) (by positivity) (pow_le_one₀ h.le hn.le))
  · apply (im_le_norm _).trans
    rw [norm_S, inv_le_comm₀ h hX]
    exact lo.trans (im_le_norm z)

variable {G : ℂ → ℂ → ℂ} {s : ℂ} {C : ℝ}

private lemma inversion_est (hg : Solution G) (hs : s ∈ strip)
    (hz : 0 < z.im)
    (h : ‖phi s (S z) + phi (1-s) (S z)‖ ≤ C) :
    r z.im * ‖G s z‖ ≤ r (S z).im * (C + ‖G s (S z)‖) := by
  have e : G s z = phi 1 z * ((phi s (S z) + phi (1-s) (S z)) - G s (S z)) := by
    rw [mul_sub, mul_add, phi_mul_S _ hz, phi_mul_S _ hz, sub_sub_cancel, add_comm]
    rw [← hg.inversion hs hz, add_sub_cancel_right]
  rw [e, norm_mul, ← mul_assoc, r_phi hz]
  refine mul_le_mul_of_nonneg_left ?_ (r_pos (im_S_pos hz)).le
  exact (norm_sub_le ..).trans (add_le_add h le_rfl)

private lemma range_est (hg : Solution G) (hs : s ∈ strip) (hC : 0 < C)
    (hp : ∀ w, 1 ≤ ‖w‖ → ‖phi s w + phi (1-s) w‖ ≤ C)
    (hb : ∀ w, Region w → ‖G s w‖ ≤ C)
    (hx : |x| ≤ 1) (hX : 0 < X)
    (h : Step (low X x) L z) (hr : |z.re| ≤ 1)
    (lo : X⁻¹ ≤ z.im) (hi : z.im ≤ X) :
    r z.im * (C + ‖G s z‖) ≤ C * (2*r X + count X L x) := by
  induction hn : depth z using Nat.strong_induction_on generalizing z L with
  | h n ih =>
    have hz : 0 < z.im := lt_of_lt_of_le (by positivity) lo
    rcases le_or_gt 1 ‖z‖ with he|he
    · calc
        _ ≤ r X * (C+C) := mul_le_mul (r_le hz.le hi)
          (add_le_add le_rfl (hb z ⟨hz, hr, he⟩)) (by positivity) (r_pos hX).le
        _ = C * (2*r X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (count_nonneg ..)) hC.le
    obtain ⟨L', hcost, h'⟩ := advance hx hX (upper_ne hz) he h
    obtain ⟨lo', hi'⟩ := heights hX lo he
    specialize ih _ (hn ▸ depth_S_lt hz he) h' (abs_re_fold _) lo' hi' (depth_fold _)
    rw [im_fold, apply_fold (hg.periodic hs)] at ih
    have h1 : r z.im ≤ 1 := (r_le hz.le ((im_le_norm z).trans he.le)).trans r_one.le
    have hp' := hp _ (norm_S_gt (upper_ne hz) he).le
    calc
      _ = r z.im * C + r z.im * ‖G s z‖ := mul_add ..
      _ ≤ 1 * C + C * (2*r X + count X L' x) :=
        add_le_add (mul_le_mul_of_nonneg_right h1 hC.le) ((inversion_est hg hs hz hp').trans ih)
      _ = C * (2*r X + (1 + count X L' x)) := by ring
      _ ≤ _ := by gcongr

lemma pointwise (hg : Solution G) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ X x : ℝ, 1 ≤ X → |x| ≤ 1 →
    ‖G s (low X x)‖ ≤ C * r X * (2*r X + count X 2 x) := by
  obtain ⟨A, hA, ha⟩ := phi_bound hK hsub
  obtain ⟨B, hB, hb⟩ := phi_bound (hK.image (continuous_const.sub continuous_id))
    (image_subset_iff.mpr (fun _ hs => one_sub_mem_strip (hsub hs)))
  obtain ⟨D, hD, hd⟩ := hg.bound hK hsub
  let C := max (A+B) D
  have hC : 0 < C := hD.trans_le (le_max_right ..)
  refine ⟨C, hC, fun s hs X x hX hx => ?_⟩
  have hp (w) (hw : 1 ≤ ‖w‖) : ‖phi s w + phi (1-s) w‖ ≤ C :=
    (norm_add_le ..).trans ((add_le_add (ha s hs w hw)
      (hb _ ⟨s, hs, rfl⟩ w hw)).trans (le_max_left ..))
  have hpX := zero_lt_one.trans_le hX
  have bound := range_est hg (hsub hs) hC hp
    (fun w hw => (hd s hs w hw).trans (le_max_right ..))
    hx hpX (step_start _) (by rwa [re_low]) (im_low ..).ge
    (by rw [im_low]; exact (inv_le_one_of_one_le₀ hX).trans hX)
  have e : r X⁻¹ = (r X)⁻¹ := Real.inv_rpow hpX.le _
  rw [im_low, e, inv_mul_le_iff₀ (r_pos hpX), ← mul_assoc, mul_comm (r X)] at bound
  exact (le_add_of_nonneg_left hC.le).trans bound

end Fourier
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
