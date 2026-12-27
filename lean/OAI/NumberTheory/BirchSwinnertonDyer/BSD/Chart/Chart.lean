module

public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.OpenMapping


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart

open Set Filter Metric Topology Complex

/-- The conformal chart. -/
def phi (t : ℂ) : ℂ := t - 1 + Complex.sqrt (1 + t) - (Real.sqrt 2 : ℝ)

/-- Open region, for `0 ≤ a`. -/
def region (a : ℝ) : Set ℂ := phi '' {t | a < t.re}

variable {a b : ℝ} {t u : ℂ}


lemma phi_mem (ht : a < t.re) : phi t ∈ region a := ⟨_, ht, rfl⟩

lemma region_anti (hab : a ≤ b) : region b ⊆ region a :=
  image_mono (fun _ ht => hab.trans_lt ht)

open scoped ComplexOrder in
lemma phi_one : phi 1 = 0 := by
  unfold phi
  rw [Complex.sqrt_of_nonneg (by positivity)]
  norm_num

lemma zero_mem_region (ha : a < 1) : (0 : ℂ) ∈ region a :=
  phi_one ▸ phi_mem (t := 1) ha

lemma region_nonempty (a : ℝ) : (region a).Nonempty :=
  ⟨_, phi_mem (t := ((a + 1 : ℝ) : ℂ)) (by rw [ofReal_re]; linarith)⟩

private lemma sq_sqrt (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt, ← cpow_mul_nat]
  norm_num

private lemma re_sqrt (z : ℂ) : z.sqrt.re = √((‖z‖ + z.re) / 2) := by
  rw [sqrt_eq_real_add_ite]
  split <;> simp

private lemma norm_sqrt (z : ℂ) : ‖z.sqrt‖ = √‖z‖ := by
  calc ‖z.sqrt‖
    _ = √(‖z.sqrt‖ ^ 2) := by rw [Real.sqrt_sq (by positivity)]
    _ = _ := by rw [← norm_pow, sq_sqrt]

private lemma sqrt2_le : √2 ≤ 2 := by
  rw [Real.sqrt_le_iff]
  norm_num

lemma re_phi_lower (t : ℂ) : t.re - 3 ≤ (phi t).re := by
  rw [phi, sub_re, add_re, sub_re, one_re, ofReal_re, re_sqrt]
  linarith [sqrt2_le, Real.sqrt_nonneg ((‖1 + t‖ + (1 + t).re) / 2)]

lemma sqrt_le_re_phi (ht : 0 ≤ t.re) : √(1 + ‖t‖) / 2 ≤ 3 + (phi t).re := by
  rw [phi, sub_re, add_re, sub_re, one_re, ofReal_re, re_sqrt]
  calc √(1 + ‖t‖) / 2
    _ = √((1 + ‖t‖) / 4) := by
      rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    _ ≤ √((‖1 + t‖ + (1 + t).re) / 2) := Real.sqrt_le_sqrt (by
      have := norm_sub_le (1 + t) 1
      rw [add_sub_cancel_left, norm_one] at this
      rw [add_re, one_re]
      linarith [norm_nonneg (1 + t)])
    _ ≤ _ := by linarith [sqrt2_le]

lemma dist_phi_self (t : ℂ) : dist (phi t) t ≤ 3 + √(1 + ‖t‖) := by
  rw [dist_eq_norm, phi, show t - 1 + Complex.sqrt (1 + t) - (√2 : ℝ) - t =
    (1 + t).sqrt - (1 + (√2 : ℝ)) by ring]
  apply (norm_sub_le ..).trans
  rw [norm_sqrt, add_comm 3]
  refine add_le_add (Real.sqrt_le_sqrt (by simpa using norm_add_le (1 : ℂ) t)) ?_
  apply (norm_add_le ..).trans
  rw [norm_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith [sqrt2_le]

lemma norm_phi_le (t : ℂ) : ‖phi t‖ ≤ 10 * (1 + ‖t‖) := by
  rw [← dist_zero_right]
  apply (dist_triangle _ t _).trans
  apply (add_le_add_left (dist_phi_self t) _).trans
  rw [dist_zero_right]
  have : √(1 + ‖t‖) ≤ 1 + ‖t‖ := (Real.sqrt_le_left (by positivity)).2 (by
    nlinarith [norm_nonneg t])
  linarith [norm_nonneg t]

lemma re_region {z : ℂ} (hz : z ∈ region a) : a - 3 < z.re := by
  rcases hz with ⟨t, ht : a < t.re, rfl⟩
  linarith [re_phi_lower t]

lemma bounded_region_left (ha : 0 ≤ a) (c : ℝ) :
    Bornology.IsBounded (region a ∩ {z | z.re ≤ c}) := by
  apply (isBounded_closedBall (x := (0 : ℂ)) (r := 10 * (2 * (3 + c)) ^ 2)).subset
  rintro _ ⟨⟨t, ht : a < t.re, rfl⟩, h : (phi t).re ≤ c⟩
  rw [mem_closedBall, dist_zero_right]
  apply (norm_phi_le t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Real.sq_sqrt (show 0 ≤ 1 + ‖t‖ by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  linarith [sqrt_le_re_phi (ha.trans ht.le)]

private lemma re_sqrt_pos (ht : 0 < t.re) : 0 < (1 + t).sqrt.re := by
  rw [re_sqrt, add_re, one_re]
  positivity

private lemma diff_phi (ht : 0 < t.re) (hu : 0 < u.re) :
    ∃ c : ℂ, 1 < c.re ∧ phi t - phi u = (t - u) * c := by
  let d := (1 + t).sqrt + (1 + u).sqrt
  have h : 0 < d.re := by dsimp only [d]; rw [add_re]; exact add_pos (re_sqrt_pos ht) (re_sqrt_pos hu)
  have h0 : d ≠ 0 := ne_zero_of_re_pos h
  refine ⟨1 + d⁻¹, ?_, ?_⟩
  · rw [add_re, one_re, inv_re]
    linarith [div_pos h (normSq_pos.mpr h0)]
  · rw [phi, phi]
    field_simp
    dsimp [d]
    linear_combination sq_sqrt (1 + t) - sq_sqrt (1 + u)

lemma le_dist_phi (ht : 0 < t.re) (hu : 0 < u.re) :
    dist t u ≤ dist (phi t) (phi u) := by
  obtain ⟨c, hc, h⟩ := diff_phi ht hu
  rw [dist_eq_norm, dist_eq_norm, h, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (hc.le.trans (re_le_norm c))

lemma injOn_phi (ha : 0 ≤ a) : InjOn phi {t | a < t.re} := by
  intro t ht u hu he
  have := le_dist_phi (t := t) (u := u) (ha.trans_lt ht) (ha.trans_lt hu)
  rwa [he, dist_self, dist_le_zero] at this

lemma isOpen_half (a : ℝ) : IsOpen {t : ℂ | a < t.re} :=
  isOpen_lt continuous_const continuous_re

lemma analyticOnNhd_phi (ha : 0 ≤ a) : AnalyticOnNhd ℂ phi {t | a < t.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_half _)
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  have hs : (1 + t) ∈ slitPlane := Or.inl (by
    rw [add_re, one_re]
    exact add_pos one_pos (ha.trans_lt ht))
  unfold phi
  fun_prop

lemma analyticAt_phi (ht : 0 < t.re) : AnalyticAt ℂ phi t :=
  analyticOnNhd_phi le_rfl t ht

lemma isOpen_phi {s : Set ℂ} (hs : IsOpen s) (h : s ⊆ {t | 0 < t.re}) :
    IsOpen (phi '' s) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro - ⟨t, ht, rfl⟩
  rcases (analyticAt_phi (t := t) (h ht)).eventually_constant_or_nhds_le_map_nhds with hh | hh
  · have : ∀ᶠ u in 𝓝[≠] t, u ≠ t ∧ u ∈ s ∧ phi u = phi t :=
      Eventually.and (eventually_mem_set.mpr self_mem_nhdsWithin) (nhdsWithin_le_nhds ((hs.eventually_mem ht).and hh))
    obtain ⟨u, hne, hu, he⟩ := this.exists
    exact (hne (injOn_phi le_rfl (h hu) (h ht) he)).elim
  · exact hh (image_mem_map (hs.mem_nhds ht))

lemma isOpen_region (ha : 0 ≤ a) : IsOpen (region a) :=
  isOpen_phi (isOpen_half a) (fun _ ht => ha.trans_lt ht)

lemma ball_phi_subset (ha : 0 ≤ a) (ht : a < t.re) :
    ball (phi t) (t.re - a) ⊆ region a := by
  intro z hz
  obtain ⟨r, hz, hr⟩ := exists_between (mem_ball.mp hz)
  have hr0 : 0 < r := dist_nonneg.trans_lt hz
  have hs : closedBall t r ⊆ {u | a < u.re} := by
    intro u hu
    have := re_le_norm (t - u)
    rw [sub_re, ← dist_eq_norm, dist_comm] at this
    show a < u.re
    linarith [mem_closedBall.mp hu]
  have hp : closedBall t r ⊆ {u | 0 < u.re} := fun _ hu => ha.trans_lt (hs hu)
  let U := phi '' ball t r
  let V := (phi '' closedBall t r)ᶜ
  have hop : IsOpen U := isOpen_phi isOpen_ball (ball_subset_closedBall.trans hp)
  have hop' : IsOpen V := ((isCompact_closedBall ..).image_of_continuousOn
    ((analyticOnNhd_phi ha).continuousOn.mono hs)).isClosed.isOpen_compl
  have cov : ball (phi t) r ⊆ U ∪ V := by
    intro w hw
    by_cases h : w ∈ phi '' closedBall t r
    · rcases h with ⟨u, hu, rfl⟩
      exact Or.inl ⟨u, mem_ball.mpr ((le_dist_phi (t := u) (hp hu)
        (ha.trans_lt ht)).trans_lt (mem_ball.mp hw)), rfl⟩
    · exact Or.inr h
  apply image_mono hs
  by_contra h
  obtain ⟨_, _, hU, hV⟩ := (convex_ball _ _).isPreconnected _ _ hop hop' cov
    ⟨_, mem_ball_self hr0, _, mem_ball_self hr0, rfl⟩ ⟨z, hz, h⟩
  exact hV (image_mono ball_subset_closedBall hU)

/-- The discrepancy is uniformly sublinear on disks. -/
lemma eventually_dist_phi_self (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ u : ℂ, ‖u‖ ≤ C * T → dist (phi u) u ≤ ε * T := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (6 / ε),
    eventually_ge_atTop (4 * (C + 1) / ε ^ 2)] with T hT hT1 hT2 u hu
  rw [div_le_iff₀ he] at hT1
  rw [div_le_iff₀ (by positivity)] at hT2
  have h : √(1 + ‖u‖) ≤ ε * T / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hT2 (show 0 ≤ T by linarith)]
  linarith [dist_phi_self u]

lemma eventually_closedBall_subset (ha : 0 ≤ a) (hb : b < 1) :
    ∀ᶠ T : ℝ in atTop, closedBall (T : ℂ) (b * T) ⊆ region a := by
  filter_upwards [eventually_dist_phi_self 1 (ε := (1 - b) / 2) (by linarith),
    eventually_gt_atTop a, eventually_gt_atTop (2 * a / (1 - b))] with T hT hT1 hT2 z hz
  apply ball_phi_subset (t := T) ha hT1
  rw [mem_ball, ofReal_re]
  apply (dist_triangle _ (T : ℂ) _).trans_lt
  rw [dist_comm (T : ℂ)]
  rw [div_lt_iff₀ (by linarith)] at hT2
  specialize hT T (by simp [abs_of_pos (ha.trans_lt hT1)])
  linarith [mem_closedBall.mp hz]

lemma isPathConnected_half (a : ℝ) : IsPathConnected {t : ℂ | a < t.re} :=
  (convex_halfSpace_gt reLm.isLinear a).isPathConnected
    ⟨(a + 1 : ℝ), show a < a + 1 by linarith⟩

lemma isPathConnected_region (ha : 0 ≤ a) : IsPathConnected (region a) :=
  (isPathConnected_half a).image' (analyticOnNhd_phi ha).continuousOn

lemma re_phi_add_real (ht : 0 < t.re) (hb : 0 ≤ b) : (phi t).re ≤ (phi (t + b)).re := by
  have h : 0 < (t + b).re := by rw [add_re, ofReal_re]; linarith
  obtain ⟨c, hc, he⟩ := diff_phi h ht
  have := congrArg re he
  rw [sub_re, add_sub_cancel_left, mul_re, ofReal_re, ofReal_im] at this
  linarith [mul_nonneg hb (show 0 ≤ c.re by linarith)]

lemma isPathConnected_region_inter (ha : 0 ≤ a) (c : ℝ) :
    IsPathConnected (region a ∩ {z | c < z.re}) := by
  rw [region, ← image_inter_preimage]
  refine IsPathConnected.image' ?_
    ((analyticOnNhd_phi ha).continuousOn.mono inter_subset_left)
  let R := max a (c + 3)
  have sub : {t : ℂ | R < t.re} ⊆ {t | a < t.re} ∩ phi ⁻¹' {z | c < z.re} := by
    intro t ht
    obtain ⟨h1, h2⟩ := max_lt_iff.mp (show R < t.re from ht)
    exact ⟨h1, show c < (phi t).re by linarith [re_phi_lower t]⟩
  obtain ⟨x, hx, hjoin⟩ := isPathConnected_half R
  refine ⟨x, sub hx, ?_⟩
  rintro y ⟨hy : a < y.re, hy' : c < (phi y).re⟩
  have hR : 0 ≤ R := ha.trans (le_max_left ..)
  let f (b : ℝ) := y + b
  have hf : Continuous f := by unfold f; fun_prop
  have hfR : R < (f R).re := by unfold f; rw [add_re, ofReal_re]; linarith
  refine ((hjoin (y := f R) hfR).mono sub).trans ?_
  have hJ := ((convex_Ici (0 : ℝ)).isPathConnected nonempty_Ici).joinedIn R hR 0 self_mem_Ici
  have hJ := hJ.map hf.continuousOn
  rw [show f 0 = y by simp [f]] at hJ
  refine hJ.mono ?_
  rintro _ ⟨b, hb : 0 ≤ b, rfl⟩
  exact ⟨show a < (y + b).re by rw [add_re, ofReal_re]; linarith,
    hy'.trans_le (re_phi_add_real (ha.trans_lt hy) hb)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart
