module

public import OAI.NumberTheory.BSD.C05.Flags.Width
public import OAI.NumberTheory.BSD.C05.Sep.Charge

import OAI.NumberTheory.BSD.C05.Flags.Sudakov
import OAI.NumberTheory.BSD.C05.Gauss.Cov

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Blocks

open MeasureTheory ProbabilityTheory HeckeWeil.AR BSD BSD.Sep Finset
open scoped BigOperators

universe u w

variable {L : Type u} [RankLat L] {S : Type} [Fintype S]
  (b : Blocks L S) (x : F L)
  {I : Type w} [Fintype I]

def comb (v : I → S → ℝ) : (I → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun a := ∑ i, a i • v i
  map_add' a b := by simp [add_smul, sum_add_distrib]
  map_smul' t a := by simp [mul_smul, smul_sum]

def changeSign (z : I → Bool) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun a i := sign (z i) * a i
  map_add' a b := by ext; simp [mul_add]
  map_smul' t a := by ext; simp [mul_left_comm]

omit [Fintype S] in
lemma comb_apply (v : I → S → ℝ) (a) (s) : comb v a s = ∑ i, a i * v i s := by simp [comb]

omit [Fintype I] in
lemma cs_apply (z : I → Bool) (a) (i) : changeSign z a i = sign (z i) * a i := rfl

variable [DecidableEq I] (v : I → S → ℝ)

def rad (a : I → ℝ) := 𝔼 z, b.width x (comb v (changeSign z a))

lemma rad_add_le (a a') : b.rad x v (a + a') ≤ b.rad x v a + b.rad x v a' := by
  simp only [rad, map_add]
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => b.width_add_le ..

lemma rad_smul (a) {r : ℝ} (hr : 0 ≤ r) : b.rad x v (r • a) = r * b.rad x v a := by
  simp [rad, width_smul, abs_of_nonneg hr, mul_expect]

lemma rad_update_neg (a) (i : I) (t : ℝ) :
    b.rad x v (Function.update a i (-t)) = b.rad x v (Function.update a i t) := by
  let f (z : I → Bool) (j) := if j = i then !z j else z j
  have hf : Function.Involutive f := by intro z; ext j; by_cases h : j = i <;> simp [f, h]
  refine Fintype.expect_equiv ⟨f, f, hf, hf⟩ _ _ fun z => ?_
  congr 2
  ext j
  change sign (z j) * _ = sign (f z j) * _
  by_cases h : j = i <;> simp [f, h, sign_not]

lemma rad_update_mono (a) (i : I) {s t : ℝ} (ht : 0 < t) (hs : |s| ≤ t) :
    b.rad x v (Function.update a i s) ≤ b.rad x v (Function.update a i t) := by
  let r := (t+s)/(2*t)
  have h₁ : 0 ≤ r := div_nonneg (by linarith only [(abs_le.mp hs).1]) (by positivity)
  have h₂ : 0 ≤ 1 - r := sub_nonneg.mpr <| (div_le_iff₀ (by positivity)).mpr
    (by linarith only [(abs_le.mp hs).2])
  have e : Function.update a i s = r • Function.update a i t +
      (1-r) • Function.update a i (-t) := by
    ext j
    by_cases h : j = i
    · simp only [h, Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul, r]
      field_simp
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne h, smul_eq_mul]; ring
  rw [e]
  refine (b.rad_add_le ..).trans_eq ?_
  rw [rad_smul _ _ _ _ h₁, rad_smul _ _ _ _ h₂, rad_update_neg]
  ring

lemma rad_le_const (a) {T : ℝ} (hT : 0 < T) (ha : ∀ i, |a i| ≤ T) :
    b.rad x v a ≤ T * b.rad x v 1 := by
  let A (s : Finset I) (i) := if i ∈ s then a i else T
  suffices ∀ s, b.rad x v (A s) ≤ T * b.rad x v 1 by simpa [A] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show A ∅ = T • (1 : I → ℝ) by ext; simp [A], rad_smul _ _ _ _ hT.le]
  | @insert i s hi ih =>
    have u : A (insert i s) = Function.update (A s) i (a i) := by
      ext j; by_cases h : j = i <;> simp [A, h]
    have w : Function.update (A s) i T = A s := by
      ext j; by_cases h : j = i <;> simp [A, h, hi]
    rw [u]
    exact (b.rad_update_mono x v (A s) i hT (ha i)).trans (by rwa [w])

omit [Fintype S] in
lemma rad_sq (a) (s : S) :
    (𝔼 z, comb v (changeSign z a) s ^ 2) = ∑ i, a i ^ 2 * v i s ^ 2 := by
  simp only [comb_apply, cs_apply]
  rw [expect_pi_sum_sq _ (fun i w => sign w * a i * v i s)]
  · simp [mul_pow]
  · intro i; rw [← expect_mul, ← expect_mul, expect_sign, zero_mul, zero_mul]

lemma rad_tail (a) {T : ℝ} (hT : 0 ≤ T) :
    T * b.rad x v a ≤ size x ^ 2 +
      ∑ s, len (b.block s) * ∑ i, (T^2 * a i ^ 2) * v i s ^ 2 := by
  have h (c) : T * b.width x c ≤ size x ^ 2 +
      T^2 * ∑ s, len (b.block s) * c s ^ 2 := by
    rw [← size_flag_sq]
    linarith only [mul_le_mul_of_nonneg_left (b.width_le x c) hT,
      sq_nonneg (size x - T * size (b.flag c))]
  rw [rad, mul_expect]
  refine (expect_le_expect (fun z _ => h (comb v (changeSign z a)))).trans_eq ?_
  rw [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, expect_sum_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← mul_expect, rad_sq, mul_left_comm, mul_sum]
  simp [mul_assoc]

lemma rad_cost (a) {T : ℝ} (hT : 0 < T) :
    T * b.rad x v a ≤ T^2 * b.rad x v 1 +
      (size x ^ 2 + ∑ s, len (b.block s) * ∑ i, a i ^ 4 * v i s ^ 2) := by
  let c i := if |a i| ≤ T then a i else 0
  have hc (i) : |c i| ≤ T := by unfold c; split; assumption; simpa using hT.le
  have he (i) : T^2 * (a - c) i ^ 2 ≤ a i ^ 4 := by
    by_cases h : |a i| ≤ T
    · simpa [c, h] using (show 0 ≤ a i ^ 4 by positivity)
    rw [Pi.sub_apply, show c i = 0 from ite_eq_right h, sub_zero,
      show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by
      simpa using pow_le_pow_left₀ hT.le (le_of_not_ge h) 2) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left ((b.rad_add_le x v c (a - c)).trans
    (add_le_add (b.rad_le_const x v c hT hc) le_rfl)) hT.le
  rw [add_sub_cancel, mul_add, ← mul_assoc, ← sq] at h
  refine h.trans (add_le_add le_rfl ((b.rad_tail x v _ hT.le).trans ?_))
  exact add_le_add le_rfl (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)) (len_nonneg _))

def fourth := av (gaussianReal 0 1) (fun t => t^4)

lemma fourth_nonneg : 0 ≤ fourth := av_nonneg (fun _ => by positivity)

omit [DecidableEq I] in
lemma white_fourth (i : I) : av (white I) (fun a => a i ^ 4) = fourth :=
  av_comp (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i) (fun t => t^4)

omit [DecidableEq I] in
lemma mp_cs (z : I → Bool) : MeasurePreserving (changeSign z) (white I) (white I) := by
  refine measurePreserving_pi (f := fun i t => sign (z i) * t) _ _ fun i => ?_
  cases z i
  · simp only [sign_false, one_mul]
    exact MeasurePreserving.id (gaussianReal 0 1)
  · simp only [sign_true, neg_one_mul]
    exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩

lemma av_rad : av (white I) (fun a => b.rad x v a) =
    av (white I) (fun a => b.width x (comb v a)) := by
  have e (z : I → Bool) := av_comp (mp_cs z) (fun a => b.width x (comb v a))
  simp only [rad, expect_eq_sum_div_card]
  rw [av_div_const, av_sum]
  simp_rw [e]
  rw [← expect_eq_sum_div_card, expect_const univ_nonempty]

lemma transfer {T : ℝ} (hT : 0 < T) (hv : ∀ s, ∑ i, v i s ^ 2 ≤ 1) :
    T * av (white I) (fun a => b.width x (comb v a)) ≤
      T^2 * b.rad x v 1 + (size x ^ 2 + total L * fourth) := by
  have hs : Slow (fun a => b.rad x v a) := by
    simp only [rad, expect_eq_sum_div_card]
    fun_prop
  have h := av_mono (μ := white I) (fun a => b.rad_cost x v a hT)
  rw [av_const_mul, av_rad, av_add, av_const, av_add, av_const, av_sum] at h
  refine h.trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  rw [← b.mass, sum_mul]
  refine sum_le_sum fun s _ => ?_
  rw [av_const_mul, av_sum]
  simp_rw [av_mul_const, white_fourth]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (hv s) fourth_nonneg).trans_eq (mul_one _)) (len_nonneg _)

def first := av (gaussianReal 0 1) (fun t => |t|)

lemma first_pos : 0 < first := by
  refine lt_of_le_of_ne (av_nonneg (fun _ => abs_nonneg _)) fun h => ?_
  have hs : Slow (fun t : ℝ => |t|) := by fun_prop
  have hz : (fun t => |t|) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hs.integrable).mp
      (hs.av_eq.symm.trans h.symm)
  have h2 := Sudakov.av_std_sq
  have he : (fun t => t^2) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [hz] with t ht
    have ht0 := abs_eq_zero.mp ht
    simp [ht0]
  rw [(Slow.id.pow 2).av_eq, integral_congr_ae he] at h2
  simp at h2

omit [Fintype S] in
lemma comb_var (s t) : av (white I) (fun a => (comb v a s - comb v a t)^2) =
    ∑ i, (v i s - v i t)^2 := by
  have e (a) : (comb v a s - comb v a t)^2 =
      ∑ i, ∑ j, (a i * a j) * ((v i s - v i t) * (v j s - v j t)) := by
    rw [comb_apply, comb_apply, ← sum_sub_distrib, sq, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp [e, av_white_mul, sq]

lemma comb_bound (c : S → ℝ) (hc : ∀ s, |c s| ≤ 1)
    (hd : ∀ s t, s ≠ t → 1/100 ≤ ∑ i, (v i s - v i t)^2) :
    first * ((1/20) * b.width x c) ≤ av (white I) (fun a => b.width x (comb v a)) := by
  rw [← b.width_smul_of_nonneg x c (by norm_num : (0:ℝ) ≤ 1/20)]
  refine b.width_compare_ray x _ _ _ fun s t => ?_
  rw [comb_var]
  rcases eq_or_ne s t with rfl|h
  · simp
  refine le_trans ?_ (hd s t h)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (1:ℝ)/100 = (1/10)^2 by norm_num]
  apply sq_le_sq' <;> linarith only [abs_le.mp (hc s), abs_le.mp (hc t)]

/-- Uniform Rademacher width lower bound. -/
public lemma width_lower_bound (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : Type u} [RankLat L] {S : Type} [Fintype S]
      (b : Blocks L S) (x : F L), size x ^ 2 ≤ total L * M^2 →
      ∀ w : S → ℝ, (∀ s, |w s| ≤ 1) → total L / M ≤ b.width x w →
      ∀ {I : Type w} [Fintype I] [DecidableEq I] (v : I → S → ℝ),
      (∀ s, ∑ i, v i s ^ 2 ≤ 1) →
      (∀ s t, s ≠ t → 1/100 ≤ ∑ i, (v i s - v i t)^2) →
      c * total L ≤ 𝔼 z : I → Bool, b.width x (∑ i, sign (z i) • v i) := by
  let T := (M^2 + fourth + 1) * M * 20 / first
  have hT : 0 < T := div_pos (by have := fourth_nonneg; positivity) first_pos
  refine ⟨1 / T^2, by positivity, ?_⟩
  intro L _ S _ b x hx w hw hlo I _ _ v hv hd
  have hgauss := b.comb_bound x v w hw hd
  have h := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 1/20))
      first_pos.le).trans hgauss) hT.le).trans (b.transfer x v hT hv)
  have eq : T * (first * (1/20 * (total L / M))) = total L * (M^2 + fourth + 1) := by
    have := first_pos
    unfold T
    field_simp
  rw [eq] at h
  have lo : total L ≤ T^2 * b.rad x v 1 := by linarith only [h, hx]
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  simpa [rad, comb, cs_apply] using lo

public lemma width_sign_compare (K r : ℝ) (hK : 1 ≤ K) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {L : Type u} [RankLat L] {S : Type} [Fintype S]
      (b : Blocks L S) (x : F L), size x ^ 2 ≤ K^2 * total L →
      ∀ t : Set S, r * total L ≤ b.width x (t.indicator 1) →
      ∀ {I : Type w} [Fintype I] [DecidableEq I] (v : I → S → ℝ),
      (∀ s, ∑ i, v i s ^ 2 ≤ 1) →
      (∀ s s', s ≠ s' → 1/100 ≤ ∑ i, (v i s - v i s')^2) →
      c * total L ≤ 𝔼 z : I → Bool, b.width x (∑ i, sign (z i) • v i) := by
  obtain ⟨c, hc, h⟩ := width_lower_bound.{u,w} (max K (1/r)) (by positivity)
  refine ⟨c, hc, fun b x hx t ht => h b x ?_ (t.indicator 1) ?_ ?_⟩
  · rw [mul_comm]
    exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hK) (le_max_left ..) _)
      (total_nonneg _))
  · intro s
    by_cases hs : s ∈ t <;> simp [hs]
  · refine le_trans (div_le_div_of_nonneg_left (total_nonneg _) (by positivity)
      (le_max_right K (1/r))) ?_
    rw [one_div, div_eq_mul_inv, inv_inv, mul_comm]
    exact ht

end OAI.NumberTheory.ShaFiniteness.Blocks
