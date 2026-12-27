module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import Mathlib.Analysis.Complex.AbsMax
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Unique.Gradient


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Metric Topology Complex InnerProductSpace MeasureTheory

noncomputable section

namespace BSD.P5

namespace Unique

private lemma normsq_discrepancy (z : ℂ) (T : ℝ) :
    ‖z + T‖ ^ 2 = ‖z - T‖ ^ 2 + 4 * z.re * T := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im]
  ring

/-- Blaschke-coordinate annulus estimate for bounded holomorphic functions. -/
private lemma annulus {g : ℂ → ℂ} {M T η : ℝ} (hM : 0 < M) (hT : 0 < T) (hη : 0 < η)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hbound : ∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ M)
    (n : ℕ)
    (hinner : ∀ z : ℂ, 0 < z.re → ‖z - T‖ = η * T → ‖g z‖ * (1 + 2 / η) ^ n ≤ M)
    (w : ℂ) (hw : 0 < w.re) (hw' : η * T ≤ ‖w - T‖) :
    ‖g w‖ * (‖w + T‖ / ‖w - T‖) ^ n ≤ M * 2 := by
  obtain ⟨a, ha : 1 < a, ha'⟩ : ∃ a : ℝ, 1 < a ∧ a ^ n < 2 := by
    have ho : IsOpen {x : ℝ | x ^ n < 2} := isOpen_lt (by fun_prop) continuous_const
    exact ((eventually_mem_nhdsWithin (s := Ioi (1 : ℝ))).and
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show (1 : ℝ) ^ n < 2 by simp)))).exists
  have hηT : 0 < η * T := by positivity
  have outer {z : ℂ} (hz : 0 < z.re) (hs : η * T ≤ ‖z - T‖) (hr : ‖z + T‖ ≤ a * ‖z - T‖) :
      ‖g z‖ * (‖z + T‖ / ‖z - T‖) ^ n ≤ M * 2 :=
    mul_le_mul (hbound z hz)
      ((pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (hηT.trans_le hs)).mpr hr) _).trans ha'.le)
      (by positivity) hM.le
  rcases le_total ‖w + T‖ (a * ‖w - T‖) with h | h
  · exact outer hw hw' h
  let U := {z : ℂ | η * T ≤ ‖z - T‖} ∩ {z : ℂ | a * ‖z - T‖ ≤ ‖z + T‖}
  have hwU : w ∈ U := ⟨hw', h⟩
  have hcl : IsClosed U :=
    (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hpos {z} (hz : z ∈ U) : 0 < z.re := by
    have hs := hηT.trans_le hz.1
    have hr := (lt_mul_of_one_lt_left hs ha).trans_le hz.2
    have hsq := pow_lt_pow_left₀ hr hs.le (show (2 : ℕ) ≠ 0 by decide)
    rw [normsq_discrepancy] at hsq
    by_contra! hle
    linarith only [hsq, mul_nonpos_of_nonpos_of_nonneg hle hT.le]
  have tri (z : ℂ) : ‖z + T‖ ≤ ‖z - T‖ + 2 * T := by
    convert norm_add_le (z - T) (2 * T) using 1
    · congr 1; ring
    · simp [abs_of_pos hT]
  have hbod : Bornology.IsBounded U := by
    refine (isBounded_closedBall (x := (T : ℂ)) (r := 2 * T / (a - 1))).subset ?_
    intro z hz
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (sub_pos.mpr ha)]
    linarith only [tri z, _root_.Set.mem_ofPred.mp hz.2]
  let f (z : ℂ) := g z * ((z + T) / (z - T)) ^ n
  have hdiff : DiffContOnCl ℂ f U := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl.closure_eq]
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    unfold f
    have := hg z (hpos hz)
    have : z - T ≠ 0 := norm_pos_iff.mp (hηT.trans_le hz.1)
    fun_prop
  rw [← norm_div, ← norm_pow, ← norm_mul]
  refine norm_le_of_forall_mem_frontier_norm_le hbod hdiff ?_ (subset_closure hwU)
  intro z hz
  dsimp only [f]
  rw [norm_mul, norm_pow, norm_div]
  have hU := hcl.frontier_subset hz
  rcases (_root_.Set.mem_ofPred.mp hU.1).eq_or_lt with he | he
  · refine le_trans ?_ (le_trans (hinner z (hpos hU) he.symm) (by linarith only [hM]))
    gcongr
    rw [← he, div_le_iff₀ hηT]
    refine (tri z).trans_eq ?_
    rw [← he]; field_simp
  · apply outer (hpos hU) hU.1
    by_contra! hh
    apply hz.2
    have ho : IsOpen ({z : ℂ | η * T < ‖z - T‖} ∩ {z : ℂ | a * ‖z - T‖ < ‖z + T‖}) :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
    refine interior_maximal ?_ ho ⟨he, hh⟩
    exact fun _ hb => ⟨(_root_.Set.mem_ofPred.mp hb.1).le, (_root_.Set.mem_ofPred.mp hb.2).le⟩

private lemma half_plane {g : ℂ → ℂ} {M η : ℝ} (hM : 0 < M) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hg : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (hbound : ∀ z : ℂ, 0 < z.re → ‖g z‖ ≤ M)
    (hdecay : ∀ a : ℝ, 0 < a → ∃ᶠ T : ℕ in atTop, ∀ z : ℂ,
      0 < z.re → dist z (T : ℂ) ≤ η * T → ‖g z‖ ≤ M * Real.exp (-a * T))
    (w : ℂ) (hw : 0 < w.re) : g w = 0 := by
  by_contra! h
  have hw0 := norm_pos_iff.mpr h
  obtain ⟨k, hk⟩ := exists_nat_gt ((M * 2) / (‖g w‖ * w.re))
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  rw [div_lt_iff₀ (by positivity)] at hk
  obtain ⟨T, hdec, hT⟩ := ((hdecay (2 * k * (2 / η)) (by positivity)).and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 * ‖w‖)))).exists
  have hT0 : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT
  let t : ℝ := T
  have ht : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg hT0.le]
  have hlo : η * t ≤ ‖w - t‖ := by
    have := norm_sub_norm_le (t : ℂ) w
    rw [ht, norm_sub_rev] at this
    linarith only [this, hT, mul_le_mul_of_nonneg_right hη' hT0.le]
  have hnorm : 0 < ‖w - t‖ := lt_of_lt_of_le (mul_pos hη hT0) hlo
  have hsq : 1 + w.re / t ≤ (‖w + t‖ / ‖w - t‖) ^ 2 := by
    have hi : ‖w - t‖ ≤ 2 * t := by
      have := norm_sub_le w (t : ℂ)
      linarith only [this, hT, ht, hT0]
    rw [div_pow, normsq_discrepancy w t, add_div, div_self (by positivity)]
    gcongr 1
    rw [div_le_div_iff₀ hT0 (by positivity)]
    calc
      _ ≤ w.re * (2 * t)^2 := by gcongr
      _ = _ := by ring
  apply hk.not_ge
  calc
    _ ≤ ‖g w‖ * (1 + (k * T : ℕ) * (w.re / t)) := by
      push_cast
      rw [mul_assoc (k : ℝ), mul_div_cancel₀ _ hT0.ne']
      linarith only [hw0]
    _ ≤ ‖g w‖ * (1 + w.re / t) ^ (k * T) := by
      gcongr
      exact one_add_mul_le_pow ((by norm_num : (-2 : ℝ) ≤ 0).trans (by positivity)) _
    _ ≤ ‖g w‖ * (‖w + t‖ / ‖w - t‖) ^ (2 * (k * T)) := by rw [pow_mul _ 2]; gcongr
    _ ≤ _ := annulus hM hT0 hη hg hbound _ (fun z hz he => by
      have := hdec z hz (by simpa [dist_eq_norm] using he.le)
      refine (mul_le_mul this (pow_le_pow_left₀ (by positivity)
        (show 1 + 2 / η ≤ Real.exp (2 / η) by rw [add_comm]; apply Real.add_one_le_exp)
        _) (by positivity) (by positivity)).trans ?_
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      push_cast
      ring_nf
      simp) w hw hlo

open Chart

variable {s β : ℝ}

private lemma disks (A : ℂ) (hb : 0 < β) :
    ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, dist z T ≤ β/3 * T →
      closedBall (phi (z + A)) 1 ⊆ closedBall T (β * T) := by
  filter_upwards [eventually_dist_phi_self (2+β/3) (ε := β/3) (by positivity),
    eventually_ge_atTop ((1+‖A‖)/(β/3)), eventually_ge_atTop ‖A‖] with T h hT hT' z hz
  have tnorm : ‖(T : ℂ)‖ = T := by rw [norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans hT')]
  specialize h (z + A) (by
    have := dist_triangle z (T : ℂ) 0
    rw [dist_zero_right, dist_zero_right, tnorm] at this
    linarith only [norm_add_le z A, this, hT', hz])
  rw [div_le_iff₀ (by positivity)] at hT
  apply closedBall_subset_closedBall'
  have := dist_triangle (phi (z + A)) (z + A) z
  rw [dist_eq_norm (z + A), add_sub_cancel_left] at this
  linarith only [this, h, hz, hT, dist_triangle (phi (z + A)) z (T : ℂ)]

/-- If h has polynomial growth on a chart and decays faster than every exponential
on moving disks, then h vanishes. Growth and decay are measured in L¹ on unit balls. -/
theorem harmonic_frequently {h : ℂ → ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hb' : β < 1)
    (hh : HarmonicOnNhd h (region s))
    (growth : ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ z, closedBall z 1 ⊆ region s →
      (∫ w in closedBall z 1, |h w|) ≤ C * (1 + ‖z‖) ^ n)
    (decay : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∃ᶠ T : ℕ in atTop, ∀ z,
      closedBall z 1 ⊆ region s →
      closedBall z 1 ⊆ closedBall (T : ℂ) (β * T) →
      (∫ w in closedBall z 1, |h w|) ≤ C * Real.exp (-a * T)) :
    EqOn h 0 (region s) := by
  obtain ⟨D, hD, hdec⟩ := decay
  have : ∃ c, EqOn h (fun _ => c) (region s) := by
    apply constant_of_pull hs hh growth
    intro P g M K hM hK hg hbnd est _
    refine half_plane (M := max M (K*D)) (η := β/3)
      (by positivity) (by positivity) (by linarith only [hb'])
      (fun z hz => (hg z hz).differentiableAt)
      (fun z hz => (hbnd z hz).trans (le_max_left ..)) ?_
    intro a ha
    refine ((hdec a ha).and_eventually (tendsto_natCast_atTop_atTop.eventually
      (disks ((s+2:ℝ):ℂ) hb))).mono ?_
    rintro T ⟨hT,hd⟩ z hz hb
    norm_cast at hd
    apply (est z hz).2.trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT _ (est z hz).1 (hd z hb)) hK.le
  obtain ⟨c, const⟩ := this
  intro z hz
  change h z = 0
  rw [const hz, ← abs_nonpos_iff]
  have lim : Tendsto (fun T : ℕ => D * Real.exp (-1 * T) / (Real.pi * 1^2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul D).div_const Real.pi
  apply ge_of_tendsto_of_frequently lim
  refine ((hdec 1 one_pos).and_eventually (tendsto_natCast_atTop_atTop.eventually
    ((eventually_closedBall_subset hs hb').and (eventually_ge_atTop (1 / β))))).mono ?_
  rintro T ⟨hT,ht⟩
  push_cast at ht
  have subdisk : closedBall (T : ℂ) 1 ⊆ closedBall (T : ℂ) (β * T) :=
    closedBall_subset_closedBall ((div_le_iff₀' hb).mp ht.2)
  have subregion := subdisk.trans ht.1
  rw [← show h T = c from const (subregion (mem_closedBall_self zero_le_one))]
  refine (P3.Potential.abs_harmonic_le one_pos (hh.mono subregion)).trans ?_
  gcongr
  exact hT _ subregion subdisk

theorem harmonic {h : ℂ → ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hb' : β < 1)
    (hh : HarmonicOnNhd h (region s))
    (growth : ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ z, closedBall z 1 ⊆ region s →
      (∫ w in closedBall z 1, |h w|) ≤ C * (1 + ‖z‖) ^ n)
    (decay : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop, ∀ z,
      closedBall z 1 ⊆ region s →
      closedBall z 1 ⊆ closedBall (T : ℂ) (β * T) →
      (∫ w in closedBall z 1, |h w|) ≤ C * Real.exp (-a * T)) :
    EqOn h 0 (region s) := by
  obtain ⟨D,hD,h⟩ := decay
  exact harmonic_frequently hs hb hb' hh growth ⟨D,hD,fun _ ha => (h _ ha).frequently⟩

theorem lower_bound {h : ℂ → ℝ} (hs : 0 ≤ s) (hb : 0 < β) (hb' : β < 1)
    (hh : HarmonicOnNhd h (region s))
    (growth : ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ z, closedBall z 1 ⊆ region s →
      (∫ w in closedBall z 1, |h w|) ≤ C * (1 + ‖z‖) ^ n)
    (hne : ¬EqOn h 0 (region s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      Real.exp (-c*t) ≤ (∫ z in closedBall (t : ℂ) (β*t), |h z|) / (Real.pi * (β*t)^2) := by
  by_contra! hl
  apply hne
  refine harmonic_frequently (β := β/2) hs (by positivity) (by linarith) hh growth
    ⟨Real.pi, Real.pi_pos, fun a ha => ?_⟩
  rw [frequently_atTop]
  intro n
  obtain ⟨t, hm, hd, hn, hb0⟩ := ((hl (a+2) (by positivity)).and_eventually
    ((eventually_closedBall_subset hs hb').and ((eventually_ge_atTop (n:ℝ)).and
      (eventually_ge_atTop (1/(β/2)))))).exists
  have ht : 0 < t := (by positivity : 0 < 1/(β/2)).trans_le hb0
  have hf := Nat.floor_le ht.le
  rw [div_lt_iff₀ (by positivity)] at hm
  refine ⟨⌊t⌋₊, Nat.le_floor hn, fun z _ hz => ?_⟩
  have hsub : closedBall z 1 ⊆ closedBall (t:ℂ) (β*t) := by
    refine hz.trans (closedBall_subset_closedBall' ?_)
    rw [← ofReal_natCast, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hf)]
    rw [div_le_iff₀ (by positivity)] at hb0
    nlinarith [Nat.lt_floor_add_one t]
  calc
    _ ≤ _ := setIntegral_mono_set
      ((hh.continuousOn.mono hd).abs.integrableOn_compact (isCompact_closedBall ..))
      (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall hsub)
    _ ≤ _ := hm.le
    _ ≤ Real.exp (-(a+2)*t) * (Real.pi * Real.exp t ^ 2) := by
      gcongr
      exact (mul_le_of_le_one_left ht.le hb'.le).trans (Real.add_one_le_exp t |>.trans' (by linarith))
    _ ≤ _ := by
      rw [mul_left_comm, ← Real.exp_nat_mul, ← Real.exp_add]
      gcongr
      push_cast
      nlinarith

end Unique

end BSD.P5

end
end OAI.NumberTheory.BirchSwinnertonDyer
