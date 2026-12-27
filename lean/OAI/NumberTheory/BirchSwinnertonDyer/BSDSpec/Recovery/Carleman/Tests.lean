module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Primitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Received
import Mathlib.Analysis.Complex.AbsMax

/-!
# Pole-list perturbations

Shared by the far-sample reading and the central potential sum.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open FP Complex

def project (z : ℂ) : ℂ :=
  (min z.re ((1:ℝ)/2) : ℝ) + (z.im:ℂ) * I

lemma project_re (z : ℂ) : (project z).re ≤ 1/2 := by simp [project]

lemma project_left {z : ℂ} (hz : z.re ≤ 1/2) : project z = z := by
  rw [project, min_eq_left hz, re_add_im]

@[fun_prop] theorem project_AC {α : Type} [Code α] {z : α → ℂ} (hz : AC z) :
    AC (fun i => project (z i)) := by unfold project; fun_prop

lemma project_lip (z w : ℂ) : dist (project z) (project w) ≤ dist z w := by
  rw [dist_eq_norm_sub, dist_eq_norm_sub, norm_def, norm_def, normSq_apply, normSq_apply]
  simp only [project, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_zero, sub_im, add_im, mul_im, zero_add]
  rw [← sq, ← sq, ← sq]
  apply Real.sqrt_le_sqrt
  apply add_le_add_left
  rw [sq_le_sq]
  simp only [min_def]
  split_ifs <;> grind

open scoped ComplexConjugate

private theorem ic_left {z : ℂ} (hz : ‖z‖ ≤ 1) :
    invClip 0 z = conj z := by
  rw [invClip, ulp_zero, one_pow, normSq_eq_norm_sq,
    max_eq_left (pow_le_one₀ (norm_nonneg _) hz)]
  simp

private theorem ic_right {z : ℂ} (hz : 1 ≤ ‖z‖) :
    invClip 0 z = z⁻¹ := invClip_eq (by rwa [ulp_zero])

private theorem ic_cross {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : 1 ≤ ‖w‖) :
    dist (invClip 0 z) (invClip 0 w) ≤ dist z w := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  rw [ic_left hz, ic_right hw, dist_eq_norm_sub, dist_eq_norm_sub,
    show conj z - w⁻¹ = (conj z * w - 1) / w by field_simp, norm_div]
  apply (div_le_self (norm_nonneg _) hw).trans
  rw [norm_def, norm_def]
  apply Real.sqrt_le_sqrt
  have hi : normSq (z - w) - normSq (conj z * w - 1) = (1 - normSq z) * (normSq w - 1) := by
    simp [normSq_apply]
    ring
  rw [← sub_nonneg, hi, normSq_eq_norm_sq, normSq_eq_norm_sq]
  exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz)) (by nlinarith)

private theorem ic_lip (z w : ℂ) : dist (invClip 0 z) (invClip 0 w) ≤ dist z w := by
  rcases le_total ‖z‖ 1 with hz|hz <;> rcases le_total ‖w‖ 1 with hw|hw
  · rw [ic_left hz, ic_left hw]
    simp [dist_eq_norm_sub, ← map_sub]
  · exact ic_cross hz hw
  · rw [dist_comm, dist_comm z]; exact ic_cross hw hz
  rw [ic_right hz, ic_right hw, dist_inv_inv₀
    (norm_pos_iff.mp (zero_lt_one.trans_le hz)) (norm_pos_iff.mp (zero_lt_one.trans_le hw))]
  exact div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le hz hw)

def recR (H : ℕ) (z : ℂ) : ℂ := H^2 * invClip 0 (H^2 * z)
def logR (H : ℕ) (z : ℂ) : ℂ := ((logClip 0 (H^2 * ‖z‖) - logClip 0 (H^2) : ℝ) : ℂ)

section
variable {α : Type} [Code α] {h : α → ℕ} {z : α → ℂ}

@[fun_prop] lemma recR_AC (hh : F h) (hz : AC z) :
    AC (fun i => recR (h i) (z i)) := by unfold recR; fun_prop

@[fun_prop] lemma logR_AC (hh : F h) (hz : AC z) :
    AC (fun i => logR (h i) (z i)) := by unfold logR; fun_prop

@[fun_prop] lemma chi_AR (hh : F h) (hz : AC z) :
    AR (fun i => χ (h i) (z i)) := by
  unfold χ radial rad
  with_reducible_and_instances fun_prop

end
variable {H N : ℕ} {z w : ℂ}

lemma ne_R (hz : 1 ≤ H^2 * ‖z‖) : z ≠ 0 := by rintro rfl; norm_num at hz

lemma recR_eq (hH : 1 ≤ (H:ℝ)) (hz : 1 ≤ H^2 * ‖z‖) :
    recR H z = z⁻¹ := by
  have h0 : (H:ℝ) ≠ 0 := by linarith
  rw [recR, ic_right]
  · rw [mul_inv, mul_inv_cancel_left₀ (pow_ne_zero 2 (show (H:ℂ) ≠ 0 by exact_mod_cast h0))]
  simpa

lemma logR_eq (hH : 1 ≤ (H:ℝ)) (hz : 1 ≤ H^2 * ‖z‖) :
    logR H z = Real.log ‖z‖ := by
  have hp : (0:ℝ) < H := zero_lt_one.trans_le hH
  rw [logR, logClip_eq (by rwa [ulp_zero]), logClip_eq (by rw [ulp_zero]; exact one_le_pow₀ hH),
    Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (ne_R hz)), add_sub_cancel_left]

private lemma recR_lip (H : ℕ) (z w : ℂ) :
    ‖recR H z - recR H w‖ ≤ (H:ℝ)^4 * ‖z-w‖ := by
  rw [recR, recR, ← mul_sub, norm_mul, ← dist_eq_norm_sub]
  refine (mul_le_mul_of_nonneg_left (ic_lip ..) (norm_nonneg _)).trans ?_
  rw [dist_eq_norm_sub, ← mul_sub, norm_mul, norm_pow, norm_natCast]
  exact le_of_eq (by ring)

private lemma log_lip' (x y : ℝ) :
    |logClip 0 x - logClip 0 y| ≤ |x-y| := by
  have d (t : ℝ) (ht : 1 ≤ t) := Real.hasDerivAt_log (show t ≠ 0 by linarith)
  rw [logClip, logClip, ulp_zero]
  refine ((convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt) (C := 1) (fun t ht => ?_)
    (show 1 ≤ max 1 y from le_max_left ..) (show 1 ≤ max 1 x from le_max_left ..)).trans ?_
  · rw [(d t ht).deriv, norm_inv]
    exact inv_le_one_of_one_le₀ (le_trans ht (le_abs_self t))
  simpa using abs_max_sub_max_le_max 1 x 1 y

private lemma logR_lip (H : ℕ) (z w : ℂ) :
    ‖logR H z - logR H w‖ ≤ (H:ℝ)^2 * ‖z-w‖ := by
  rw [logR, logR, ← ofReal_sub, norm_real, Real.norm_eq_abs, sub_sub_sub_cancel_right]
  apply (log_lip' ..).trans
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le ..) (sq_nonneg _)

structure Both (H : ℕ) (f : ℂ → ℂ) (n : ℕ) : Prop where
  large : 2 ≤ (H:ℝ)
  bound (z : ℂ) : ‖f z‖ ≤ (H:ℝ)^n
  lip (z w : ℂ) : ‖f z - f w‖ ≤ (H:ℝ)^n * dist z w

lemma addPow (h : 2 ≤ (H:ℝ)) (m n : ℕ) :
    (H:ℝ)^m + H^n ≤ (H:ℝ)^(max m n+1) := by
  rw [pow_succ']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [two_mul]
  have h1 : 1 ≤ (H:ℝ) := by linarith
  exact add_le_add (pow_le_pow_right₀ h1 (le_max_left ..))
    (pow_le_pow_right₀ h1 (le_max_right ..))

variable {f g v : ℂ → ℂ} {m n : ℕ}

namespace Both

lemma const (h : 2 ≤ (H:ℝ)) {a : ℂ} (ha : ‖a‖ ≤ (H:ℝ)^n) :
    Both H (fun _ => a) n :=
  ⟨h, fun _ => ha, fun _ _ => by rw [sub_self, norm_zero]; positivity⟩

lemma one (h : 2 ≤ (H:ℝ)) : Both H (fun _ => 1) 0 := const h (by simp)

variable (hf : Both H f m)
include hf

lemma mono (hm : m ≤ n) : Both H f n := by
  have h := pow_le_pow_right₀ (show 1 ≤ (H:ℝ) by linarith [hf.large]) hm
  exact ⟨hf.large, fun _ => (hf.bound _).trans h,
    fun _ _ => (hf.lip ..).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

lemma neg : Both H (fun z => -f z) m :=
  ⟨hf.large, fun z => by rw [norm_neg]; exact hf.bound _,
    fun z w => by rw [neg_sub_neg, norm_sub_rev]; exact hf.lip ..⟩

lemma add (hg : Both H g n) :
    Both H (fun z => f z + g z) (max m n+1) := by
  have h := addPow hf.large m n
  refine ⟨hf.large, fun _ => (norm_add_le ..).trans ((add_le_add
    (hf.bound _) (hg.bound _)).trans h), fun z w => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h dist_nonneg)
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le ..).trans (add_le_add (hf.lip ..) (hg.lip ..))

lemma sub (hg : Both H g n) :
    Both H (fun z => f z - g z) (max m n+1) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma mul (hg : Both H g n) :
    Both H (fun z => f z * g z) (m+n+1) := by
  refine ⟨hf.large, fun z => ?_, fun z w => ?_⟩
  · rw [norm_mul]
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith [hf.large]) (Nat.le_succ _))
    rw [pow_add]
    exact mul_le_mul (hf.bound _) (hg.bound _) (norm_nonneg _) (by positivity)
  calc
    _ ≤ ‖f z * g z - f w * g z‖ + ‖f w * g z - f w * g w‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((H:ℝ)^m * dist z w) * H^n + H^m * (H^n * dist z w) := by
      rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
      gcongr
      · exact hf.lip ..
      · exact hg.bound _
      · exact hf.bound _
      · exact hg.lip ..
    _ = 2 * ((H:ℝ)^m * H^n) * dist z w := by ring
    _ ≤ _ := by rw [pow_succ', pow_add]; gcongr; exact hf.large

lemma proj : Both H (fun z => f (project z)) m :=
  ⟨hf.large, fun z => hf.bound _,
    fun _ _ => (hf.lip ..).trans (mul_le_mul_of_nonneg_left (project_lip ..) (by positivity))⟩

private lemma post (g : ℂ → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ)
    (hb : ∀ z, ‖g (f z)‖ ≤ (H:ℝ)^n * ‖f z - a‖)
    (hl : ∀ z w, ‖g (f z) - g (f w)‖ ≤ (H:ℝ)^n * ‖f z - f w‖) :
    Both H (fun z => g (f z)) (m+1+n) := by
  have h : 1 ≤ (H:ℝ) := by linarith [hf.large]
  refine ⟨hf.large, fun z => (hb z).trans ?_, fun z w => (hl z w).trans ?_⟩
  · rw [pow_add, mul_comm _ ((H:ℝ)^n)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans ?_) (by positivity)
    simpa using (add_le_add (hf.bound z) (ha.trans (one_le_pow₀ h))).trans (addPow hf.large m m)
  · refine (mul_le_mul_of_nonneg_left (hf.lip ..) (by positivity)).trans ?_
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (by omega)) dist_nonneg

private lemma post' (g : ℂ → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (he : g a = 0)
    (hl : ∀ z w, ‖g z - g w‖ ≤ (H:ℝ)^n * ‖z-w‖) :
    Both H (fun z => g (f z)) (m+1+n) :=
  hf.post _ a ha n (fun z => by simpa [he] using hl (f z) a) (fun _ _ => hl ..)

lemma viaRec : Both H (fun z => recR H (f z)) (m+1+4) :=
  hf.post' _ 0 (by simp) (by simp [recR]) (recR_lip H)

lemma viaLog : Both H (fun z => logR H (f z)) (m+1+2) :=
  hf.post' _ 1 (by simp) (by simp [logR]) (logR_lip H)

lemma short : Both H (fun z => shortLog (f z)) (m+1+3) :=
  hf.post' _ 0 (by simp) (by rw [shortLog_eq] <;> norm_num) (fun _ _ =>
    (shortLog_lip ..).trans (mul_le_mul_of_nonneg_right
      ((show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hf.large _))
      (norm_nonneg _)))

lemma viaEntire (hre : ∀ z, (f z).re ≤ 60 * Real.log H) :
    Both H (fun z => entire (f z)) (m+1+60) := by
  have h : (0:ℝ) < H := by linarith [hf.large]
  have x : 0 ≤ 60 * Real.log H := by positivity
  have e : Real.exp (60 * Real.log H) = (H:ℝ)^60 := by
    rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (Real.exp_pos _))
      (Set.mem_Ioi.mpr (pow_pos h 60)), Real.log_exp, Real.log_pow]
    norm_num
  exact hf.post _ 0 (by simp) _ (fun z => by rw [sub_zero, ← e]; exact norm_entire x (hre z))
    (fun z w => by rw [← e]; exact entire_lip x (hre z) (hre w))

lemma viaExp {a : ℂ} (hre : ∀ z, (f z + a).re ≤ 0) :
    Both H (fun z => exp (f z + a)) m := by
  have c : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_le reLm.isLinear _
  have b (z : ℂ) (hz : z.re ≤ 0) : ‖exp z‖ ≤ 1 := by
    rw [norm_exp]; exact Real.exp_le_one_iff.mpr hz
  refine ⟨hf.large, fun z => (b _ (hre z)).trans
    (one_le_pow₀ (by linarith [hf.large])), fun z w => ?_⟩
  refine (c.norm_image_sub_le_of_norm_deriv_le (fun z _ => differentiableAt_exp)
    (fun z hz => by rw [Complex.deriv_exp]; exact b z hz) (hre w) (hre z)).trans ?_
  simpa using hf.lip z w

lemma trial (hz : ∀ z, z ∉ patch H → f z = 0) :
    Trial H ((H:ℝ)^m) f := ⟨hz, hf.bound, hf.lip⟩

end Both

lemma project_one (z : ℂ) : (project z).re ≤ 1 := (project_re z).trans (by norm_num)

lemma Scale.twoH (s : Scale H N) : 2 ≤ (H:ℝ) := by linarith [s.big]
lemma Scale.oneH (s : Scale H N) : 1 ≤ (H:ℝ) := by linarith [s.big]

lemma Stage.both (s : Stage H N v) : Both H v 7 :=
  ⟨s.twoH, fun z => (s.bound z).trans (pow_le_pow_right₀ s.oneH (by decide)),
   fun z w => by rw [← dist_eq_norm_sub]; exact s.lip ..⟩

lemma Scale.chiBoth (s : Scale H N) : Both H (fun z => χ H z) 2 := by
  refine ⟨s.twoH, fun z => ?_, fun z w => ?_⟩
  · rw [norm_real, Real.norm_eq_abs]
    exact (abs_χ ..).trans (one_le_pow₀ s.oneH)
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  exact (s.lip_chi ..).trans (mul_le_mul_of_nonneg_right
    (by nlinarith [s.twoH]) dist_nonneg)

lemma Scale.chi_off (s : Scale H N) (hz : z ∉ patch H) : χ H (project z) = 0 := by
  have l : z.re ≤ 1/2 := le_of_not_gt (fun h => hz (Or.inr h))
  rw [project_left l]
  by_contra hn
  exact hz (Or.inl ((left_dist l).trans_lt (s.chi_radius hn)))

def seenList (t : ℕ → ℤ) (H N : ℕ) (o : Obs) : Sheet := view o ++ ringPoles t H N

lemma evalSum_view (o : Obs) (f : ℂ → ℂ) :
    evalSum (view o) f = listen o f := by
  simp [view, evalSum, listen, Function.comp_def, real_smul]

variable {T : Target} {o : Obs}

lemma Received.guard0 (ho : Received T H 0 o) : Guard T H o ∅ := by
  obtain ⟨K,hK,h⟩ := ho.guard
  have : K = ∅ := by simpa using hK
  rwa [this] at h

lemma Guard.error_bound {K : Finset ℂ} (ho : Guard T H o K) {t : ℕ → ℤ}
    (ht : ∀ m < N, t m = tr T m) {r : ℝ} (hf : Trial H r f) (hK : ∀ z ∈ K, f z = 0) :
    ‖evalSum (seenList t H N o) f - evalSum (ledger T H N) f‖ ≤ 2 * tolerance H * r := by
  rw [seenList, evalSum_append, evalSum_view, evalSum_ledger, ringPoles_congr ht,
    add_sub_add_right_eq_sub]
  exact ho (fun z hz hl => mem_poles.mpr ⟨by linarith,hz⟩) hf hK

def static (H : ℕ) : ℝ := Real.exp (-0.9 * H * Real.log H)

namespace Scale
variable (s : Scale H N)
include s

lemma noise (hm : m ≤ 1000) :
    2 * tolerance H * (H:ℝ)^m ≤ static H := by
  have hp := s.posH
  rw [tolerance, static, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, Real.log_exp]
  linarith [Real.log_le_log (by norm_num) s.twoH, mul_le_mul_of_nonneg_right
    (show (m:ℝ)+1 ≤ 0.09*H by
      have : (m:ℝ) ≤ 1000 := by exact_mod_cast hm
      linarith [s.big]) (Real.log_natCast_nonneg H)]

lemma static_fee : static H ≤ fee H N := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_left
    (Real.exp_pos _).le (one_le_pow₀ s.oneH))
  have c : κ * H - 30 ≤ 0.45 * H := by nlinarith [κ_bounds.2,s.twoH]
  linarith [mul_le_mul c s.log s.logPos.le (by positivity)]

lemma static_small : static H ≤ 1/8 := by
  rw [static, ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp,
    one_div, Real.log_inv]
  linarith [Real.log_natCast_nonneg H, Real.log_le_log (by norm_num)
    (show (8:ℝ) ≤ H by linarith [s.big]),
    mul_le_mul_of_nonneg_right s.twoH (Real.log_natCast_nonneg H)]

end Scale

/-! ## Common Cauchy estimates -/

open Metric

lemma dd_eq (f : ℂ → ℂ) (z w : ℂ) :
    ‖f z - f w‖ = dist z w * ‖dslope f w z‖ := by
  rw [← sub_smul_dslope, norm_smul, dist_eq_norm_sub]

lemma dd_upper {r B : ℝ} (hr : 0 < r)
    (hh : ∀ x, dist x w ≤ r → AnalyticAt ℂ f x)
    (hb : ∀ x, dist x w ≤ r → ‖f x‖ ≤ B)
    (hz : dist z w ≤ r) :
    ‖dslope f w z‖ ≤ 2 * B / r := by
  have d : DifferentiableOn ℂ (dslope f w) (closedBall w r) :=
    fun x hx => (dslope_analytic (hh x hx) w).differentiableAt.differentiableWithinAt
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (d.diffContOnCl_ball (show closedBall w r ⊆ _ from Set.Subset.rfl)) ?_
    (by rw [closure_ball _ hr.ne']; exact hz)
  rw [frontier_ball _ hr.ne']
  intro x hx
  rw [mem_sphere] at hx
  rw [le_div_iff₀' hr, ← hx, ← dd_eq, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hb x hx.le) (hb w (by simpa using hr.le)))

lemma dd_lip {r B : ℝ} (hr : 0 < r)
    (hh : ∀ x, dist x w ≤ r → AnalyticAt ℂ f x)
    (hb : ∀ x, dist x w ≤ r → ‖f x‖ ≤ B)
    (hz : dist z w ≤ r) :
    ‖f z - f w‖ ≤ dist z w * (2 * B / r) := by
  rw [dd_eq]
  gcongr; exact dd_upper hr hh hb hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
