module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Tests

/-!
# Reading a sample against an analytic multiplier

Projection and exact formula (can postpone all rounding);
perturbation stability. Also prepare glass coordinates.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open Complex

def boost (N : ℕ) (z : ℂ) := exp (z * Real.log N)

def reading (H : ℕ) (v : ℂ → ℂ) (z : ℂ) (ps : Sheet) : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun F := evalSum ps (fun w => summand H v F z (project w))
  map_add' F G := by
    rw [← evalSum_add]
    simp only [summand, Pi.add_apply, mul_add, add_mul, add_div]
  map_smul' c F := by
    rw [RingHom.id_apply, smul_eq_mul, ← evalSum_mul]
    refine evalSum_congr _ (fun _ _ => ?_)
    simp only [summand, Pi.smul_apply, smul_eq_mul]
    ring

variable {H N : ℕ} {v F : ℂ → ℂ} {z w : ℂ} {T : Target} {K : Finset ℂ}
  {t : ℕ → ℤ} {o : Obs}

lemma reading_eq (ps : Sheet) :
    reading H v z ps F = evalSum ps (fun w => summand H v F z (project w)) := rfl

lemma reading_true :
    reading H v z (ledger T H N) F = weighted T H N v F z := by
  rw [reading_eq, weighted]
  exact evalSum_congr _ (fun _ hp => by rw [project_left (ledger_left hp)])

def mute (H : ℕ) (v : ℂ → ℂ) (K : Finset ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ w ∈ K, χ H (project w) ≠ 0 → F (v (project w)) = 0

lemma norm_boost : ‖boost N z‖ = Real.exp (z.re * Real.log N) := by
  rw [boost, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private def sheet (H : ℕ) (v F : ℂ → ℂ) (w : ℂ) := χ H w * F (v w)

private def cost (H N : ℕ) (ζ : ℂ) :=
  (H:ℝ)^50 * Real.exp (κ * rad H * Real.log N - ζ.re)

namespace Stage

variable (s : Stage H N v)
include s

lemma real_star (hz : Far H N z) : z.re * Real.log N ≤ (v z).re :=
  (le_add_of_nonneg_right (by positivity)).trans (hz.gain s.toScale s.toOutline)

lemma apart (hz : Far H N z) (w : ℂ) : 1 ≤ ‖v z - v (project w)‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [sub_re]
  have h := s.left (project_one w)
  have e : κ * rad H ≤ H := by
    have := mul_le_mul_of_nonneg_right κ_bounds.2 s.rpos.le
    unfold rad at *
    linarith [s.twoH]
  have l := Real.log_le_log (by norm_num) s.twoH
  linarith [log_two_bound, hz.gain s.toScale s.toOutline,
    mul_le_mul_of_nonneg_right (e.trans (hz.high s.toScale)) s.logPos.le]

variable (p : Multiplier F ((H:ℝ)^10))
include p

private lemma close (hw : χ H w ≠ 0) (hz : dist z w ≤ 1/(H:ℝ)^2) :
    ‖sheet H v F z - sheet H v F w‖ ≤ (H:ℝ)^13 * dist z w := by
  have h := s.posH
  have g {x} (hx : dist x w ≤ 1/(H:ℝ)^2) : x ∈ win H := s.chi_ball hw (hx.trans
    (one_div_le_one_div_of_le (by linarith [s.rpos]) (by unfold rad; nlinarith [s.big])))
  have c := dd_lip (by positivity) (f := F ∘ v)
    (fun x hx => (p.analytic (s.pos (g hx))).comp (s.analytic (g hx)))
    (fun x hx => p.bound (s.pos (g hx))) hz
  apply (norm_sub_le_norm_sub_add_norm_sub _ (χ H z * F (v w)) _).trans
  rw [sheet, sheet, ← mul_sub, ← sub_mul, norm_mul, norm_mul]
  have hz' : ‖(χ H z : ℂ)‖ ≤ 1 := by simpa using abs_χ H z
  refine (add_le_add ((mul_le_mul hz' c (norm_nonneg _) zero_le_one))
    (mul_le_mul (s.chiBoth.lip ..) (p.bound (s.pos (s.chi_win hw)))
      (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ = 3 * (H:ℝ)^12 * dist z w := by rw [one_div, div_inv_eq_mul]; ring
    _ ≤ _ := by rw [pow_succ' _ 12]; gcongr; linarith [s.big]

private lemma sheet_both : Both H (sheet H v F) 13 := by
  have b (z) : ‖sheet H v F z‖ ≤ (H:ℝ)^10 := by
    by_cases h : χ H z = 0
    · simp [sheet, h]
    rw [sheet, norm_mul, norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_χ ..)).trans
      (p.bound (s.pos (s.chi_win h)))
  refine ⟨s.twoH, fun z => (b z).trans (pow_le_pow_right₀ s.oneH (by decide)), fun z w => ?_⟩
  rcases le_total (1/(H:ℝ)^2) (dist z w) with h|h
  · apply (norm_sub_le ..).trans
    refine (add_le_add (b _) (b _)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left h (by positivity)))
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (pow_pos s.posH _)]
    linarith [mul_le_mul_of_nonneg_right s.twoH (show (0:ℝ) ≤ H^12 by positivity)]
  obtain hw | hw := ne_or_eq (χ H w) 0
  · exact s.close p hw h
  obtain hz | hz := ne_or_eq (χ H z) 0
  · rw [norm_sub_rev, dist_comm]; exact s.close p hz (by rwa [dist_comm])
  simp [sheet,hz,hw]; positivity

private lemma trial (hz : Far H N z) :
    Trial H (cost H N (v z)) (fun w => summand H v F z (project w)) := by
  let a := κ * rad H * Real.log N
  let u w :=
    sheet H v F (project w) * deriv v z * exp (v (project w) + -↑a) *
      recR H (v z - v (project w))
  have h : Both H u 50 := by
    have b := (s.sheet_both p).proj.mul (Both.const s.twoH
      (s.deriv_bound (hz.in_view s.toScale)))
    have e := s.both.proj.viaExp (a := -↑a) (fun w => by
      rw [add_re, neg_re, ofReal_re]
      exact sub_nonpos.mpr (s.left (project_one w)))
    exact ((b.mul e).mul ((Both.const s.twoH
      (s.bound z)).sub s.both.proj).viaRec).mono (by decide)
  have eq (w) : summand H v F z (project w) = u w * exp (a - v z) := by
    unfold summand u sheet
    rw [recR_eq s.oneH (one_le_mul_of_one_le_of_one_le (one_le_pow₀ s.oneH)
      (s.apart hz w))]
    rw [show v (project w) - v z = (v (project w) + -↑a) + (a - v z) by ring, exp_add]
    ring
  refine ⟨fun w hw => by simp [summand, s.chi_off hw], fun w => ?_, fun w x => ?_⟩
  · rw [eq, norm_mul, norm_exp, sub_re, ofReal_re]
    exact mul_le_mul_of_nonneg_right (h.bound w) (by positivity)
  rw [eq, eq, ← sub_mul, norm_mul, norm_exp, sub_re, ofReal_re, cost, mul_right_comm _ _ (dist _ _)]
  exact mul_le_mul_of_nonneg_right (h.lip ..) (by positivity)

private lemma noise_error (hz : Far H N z) (ht : ∀ m < N, t m = tr T m)
    (ho : Guard T H o K) (hm : mute H v K F) :
    ‖reading H v z (seenList t H N o) F - weighted T H N v F z‖ ≤
      Real.exp (-(v z).re) := by
  rw [← reading_true, reading_eq, reading_eq]
  refine (Guard.error_bound ho ht (s.trial p hz) (fun w hw => ?_)).trans ?_
  · by_cases hc : χ H (project w) = 0
    · simp [summand,hc]
    simp [summand, hm w hw hc]
  rw [cost, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (s.noise (by decide : 50 ≤ 1000))
    (by positivity)).trans ?_
  rw [static, ← Real.exp_add, Real.exp_le_exp]
  have e : κ * rad H ≤ 0.45 * H := by
    have := mul_le_mul_of_nonneg_right κ_bounds.2 s.rpos.le
    unfold rad at *
    linarith [s.twoH]
  linarith [mul_le_mul e s.log s.logPos.le (by positivity)]

end Stage

theorem Ready.far_error (s : Ready T H N v) (hz : Far H N z)
    (ht : ∀ m < N, t m = tr T m) (ho : Guard T H o K)
    (p : Multiplier F ((H:ℝ)^10)) (hm : mute H v K F) :
    ‖reading H v z (seenList t H N o) F - F (v z) * Q T N z‖ * ‖boost N z‖ ≤
      1 / (H:ℝ)^59 := by
  have i := s.noise_error p hz ht ho hm
  have j := s.approximation p (hz.in_view s.toScale)
    (right_away _ _ _ (s.oneH.trans (hz.high s.toScale)))
  rw [norm_sub_rev, ← pow_add] at j
  have h := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add i j)
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [norm_boost, ← one_add_mul, mul_assoc, ← Real.exp_add]
  have hp := s.posH
  have k : 1 + (H:ℝ)^(10+20) ≤ (H:ℝ)^31 := by
    simpa using addPow s.twoH 0 30
  refine (mul_le_mul_of_nonneg_right k (Real.exp_pos _).le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, one_div,
    Real.log_inv, Real.log_pow, Real.log_pow]
  push_cast
  linarith [hz.gain s.toScale s.toOutline]

def width (H N : ℕ) : ℝ := H * Real.log N

def glass (H N : ℕ) (ζ : ℂ) := (ζ - width H N) / (ζ + width H N)

variable {ζ : ℂ}

namespace Scale

variable (s : Scale H N)
include s

lemma width_one : 1 ≤ width H N := by unfold width; nlinarith [s.twoH, s.ell]
lemma width_pos : 0 < width H N := zero_lt_one.trans_le s.width_one

lemma glass_den (hz : 0 ≤ ζ.re) : 1 ≤ ‖ζ + width H N‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [add_re, ofReal_re]
  linarith [s.width_one]

lemma den_ne (hz : 0 ≤ ζ.re) : ζ + width H N ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (s.glass_den hz))

lemma glass_bound (hz : 0 ≤ ζ.re) : ‖glass H N ζ‖ ≤ 1 := by
  rw [glass, norm_div, div_le_one (norm_pos_iff.mpr (s.den_ne hz)),
    norm_def, norm_def]
  apply Real.sqrt_le_sqrt
  rw [normSq_apply, normSq_apply, sub_re, add_re, sub_im, add_im, ofReal_im, ofReal_re]
  linarith [mul_nonneg hz s.width_pos.le]

lemma glass_analytic (hz : 0 ≤ ζ.re) : AnalyticAt ℂ (glass H N) ζ :=
  (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) (s.den_ne hz)

end Scale

private lemma glass_left (hz : ‖ζ‖ ≤ width H N) : (glass H N ζ).re ≤ 0 := by
  rw [glass, div_re, ← add_div, sub_re, add_re, sub_im, add_im, ofReal_im, ofReal_re]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
  have := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [← normSq_eq_norm_sq, normSq_apply] at this
  linarith

lemma Stage.glass_near (s : Stage H N v) (hz : Far H N z) :
    ‖glass H N (v z) - 1‖ ≤ 40000 * Real.log H / H := by
  apply le_trans _ (hz.ratio s.toScale)
  have hd : z.re * Real.log N ≤ ‖v z + width H N‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [add_re, ofReal_re]
    linarith [s.real_star hz, s.width_pos]
  rw [glass, div_sub_one (s.den_ne (s.nonneg z)),
    show v z - (width H N : ℂ) - (v z + width H N) = -2 * (width H N : ℂ) by ring,
    norm_div, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg s.width_pos.le]
  rw [div_le_div_iff₀ (norm_pos_iff.mpr (s.den_ne (s.nonneg z))) (hz.pos s.toScale)]
  norm_num
  calc
    _ = 2 * H * (z.re * Real.log N) := by rw [width]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

def danger (H N : ℕ) (v : ℂ → ℂ) (K : Finset ℂ) : Finset ℂ :=
  (K.filter (fun w => χ H (project w) ≠ 0)).image (fun w => glass H N (v (project w)))

lemma danger_card : (danger H N v K).card ≤ K.card :=
  Finset.card_image_le.trans (Finset.card_filter_le ..)

lemma mem_danger (hw : w ∈ K) (hc : χ H (project w) ≠ 0) :
    glass H N (v (project w)) ∈ danger H N v K :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw,hc⟩)

lemma Stage.danger_left (s : Stage H N v) : ∀ a ∈ danger H N v K, a.re ≤ 0 := by
  intro a ha
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ha
  exact glass_left (s.disk (project_one w))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
