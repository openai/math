module

public import OAI.MeasureTheory.Integral.IntegralLpNorm

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Smoothing
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Compare
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Quarter.Stability
import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Forms


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.LorentzSpace
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.SobolevSolution
open OAI.MeasureTheory.Integral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

open Set _root_.MeasureTheory Filter Topology

namespace LerayHopf
open scoped FastVector FastLp FastSob

open SobolevSolution (lifespan solution)

section

/-! ## Truncation -/

open ENNReal (ofReal)

lemma moment {f : R3 → R3} {μ : Measure R3} {B : ℝ} (n : ℕ) (hn : n ≠ 0) (hB : 0 ≤ B)
    (h : ∫⁻ x, ‖f x‖ₑ ^ n ∂μ ≤ ofReal (B ^ n)) :
    integralLpNorm f n μ ≤ ofReal B := by
  have e := lintegral_rpow_enorm_eq_rpow_eLpNorm' (μ := μ) (f := f)
    (show 0 < (n : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hn)
  simp only [ENNReal.rpow_natCast] at e
  have hn' : (n : ENNReal) ≠ 0 := by exact_mod_cast hn
  apply (ENNReal.pow_le_pow_left_iff hn).mp
  rwa [integralLpNorm_finite hn' (ENNReal.natCast_ne_top n),
    ENNReal.toReal_natCast, ← e, ← ENNReal.ofReal_pow hB]

variable {δ : ℝ}

/-- The part below amplitude δ has small sixth moment; discard the high part
as a small error in L². -/
lemma truncate (hδ : 0 < δ) {u : H0} (hu : WeakThree u δ) :
    ∃ (v : H0) (f : Leb 6 R3), f =ᵐ[volume] v ∧ ‖u - v‖ ≤ 2 * δ ∧ ‖f‖ ≤ 2 * δ := by
  let g := HartleySpace.toL2 (E := R3) u
  have hw : WeakThree g δ := hu.congr u.toL2_ae.symm
  let A := {x | δ < ‖g x‖}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable g).norm.measurable
  let low := Aᶜ.indicator (g : R3 → R3)
  have low_w : WeakThree low δ :=
    hw.dominated (.of_forall fun x => norm_indicator_le_norm_self _ x)
  have low2 : MemLp low 2 volume := (Lp.memLp g).indicator hA.compl
  have low6 : eLpNorm low 6 volume ≤ ofReal (2 * δ) := by
    have b : ∀ x, ‖low x‖ ≤ δ := by
      intro x
      dsimp only [low]
      by_cases hx : x ∈ Aᶜ
      · rw [indicator_of_mem hx]; exact not_lt.mp hx
      rw [indicator_of_notMem hx, norm_zero]
      exact hδ.le
    have h := low_w.low low2.aestronglyMeasurable (p := 6) (by norm_num) hδ.le (.of_forall b)
    norm_num at h
    rw [← integralLpNorm_eq low2.aestronglyMeasurable]
    apply moment 6 (by decide) (by positivity)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, ← pow_add, mul_pow]
    gcongr
    norm_num
  have low6' : MemLp low 6 volume := low6.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨v, hv⟩ := HartleySpace.toL2_surjective (low2.toLp _)
  refine ⟨v, low6'.toLp _, low6'.coeFn_toLp.trans ?_, ?_, ?_⟩
  · apply low2.coeFn_toLp.symm.trans
    rw [← hv]
    exact v.toL2_ae
  · rw [← toL2_norm, map_sub, hv, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    change eLpNorm ((g : R3 → R3) - _) _ _ ≤ _
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub low2.coeFn_toLp)]
    dsimp only [low]
    rw [indicator_compl, sub_sub_cancel,
      eLpNorm_indicator_eq_eLpNorm_restrict hA]
    rw [← integralLpNorm_eq (Lp.aestronglyMeasurable g).restrict]
    apply moment 2 (by decide) (by positivity)
    apply (hw.high (Lp.memLp g).aestronglyMeasurable hδ).trans
    apply ENNReal.ofReal_le_ofReal
    field_simp
    norm_num
  · rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, Lp.enorm_def,
      eLpNorm_congr_ae low6'.coeFn_toLp]

/-! ## The split

For solenoidal u = low + g + w (low small gradient, g small L² and w small weak-L³):

* Heat-mollify low, retaining small gradient by continuity at zero (`approx_low`).
  Thus by Sobolev this mollification is small in L⁶.
* Heat-mollify the low-amplitude part of w; this too is small in L⁶, by contraction
  (`approx_truncated`).
* The sum still approximates u in L²; now project onto solenoidal fields,
  preserving both bounds up to constants.
-/

lemma proj_le :
    ∃ K > 0, ∀ u : H3, ‖toSix (HartleySpace.leray u)‖ ≤ K * ‖toSix u‖ := by
  have hp : 2 ≤ (6 : ENNReal) := by norm_num
  have e (u : H3) : ofReal ‖toSix u‖ = eLpNorm u 6 volume := by
    rw [ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae (HartleySpace.toLp_ae (by decide) hp u)]
  obtain ⟨K, hK, h⟩ := leray_lp ℝ hp (by simp)
  refine ⟨K, hK, fun u => ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hK.le, e, e]
  exact h u

lemma approx_truncated
    (hδ : 0 < δ) {w : H0} (hw : WeakThree w δ) :
    ∃ b : H3, ‖w - toH0 b‖ ≤ 3 * δ ∧ ‖toSix b‖ ≤ 2 * δ := by
  obtain ⟨v, f, hf, hv, h⟩ := truncate hδ hw
  have c := smoothTo_limit (by decide) v
  obtain ⟨t, ht, hclose⟩ := (eventually_mem_nhdsWithin.and ((Metric.tendsto_nhds.mp c) δ hδ)).exists
  change 0 < t at ht
  refine ⟨smoothTo t v, ?_, ?_⟩
  · rw [dist_comm, dist_eq_norm] at hclose
    exact (norm_sub_le_norm_sub_add_norm_sub _ v _).trans
      ((add_le_add hv hclose.le).trans (by linarith only))
  · rw [toSix, smoothTo_leb (by norm_num) ht hf]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_heatLp_real_le (𝕜 := ℝ) _ ht.le) f).trans
      (by rwa [one_mul])

lemma approx_low (hδ : 0 < δ) {u : H1} (hu : gradNorm u ≤ δ) :
    ∃ a : H3, ‖toH0 u - toH0 a‖ ≤ δ ∧ gradNorm (toH1 a) ≤ 2 * δ := by
  have c := smoothTo_limit (by decide) u
  have c' := continuous_gradNorm.continuousAt.tendsto.comp c
  have h : gradNorm u < 2 * δ := by linarith
  obtain ⟨t, hg, hclose⟩ := ((c'.eventually (gt_mem_nhds h)).and
    ((Metric.tendsto_nhds.mp c) δ hδ)).exists
  refine ⟨smoothTo t u, ?_, le_of_lt hg⟩
  rw [dist_comm, dist_eq_norm] at hclose
  rw [← toH0_toH1, ← map_sub]
  exact (norm_toH0_le _).trans hclose.le

theorem initial_split {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f : H0}, Solenoidal f → Near f δ →
      ∃ b : H3, Solenoidal b ∧ ‖f - toH0 b‖ ≤ ε ∧ ‖toSix b‖ ≤ ε := by
  obtain ⟨K, hK, hK'⟩ := proj_le
  obtain ⟨C, hC, hC'⟩ := sobolev

  have small (f : ℝ → ℝ) (fc : Continuous f) (fz : f 0 = 0) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), f δ ≤ ε :=
    fc.continuousWithinAt.eventually (ge_mem_nhds (by rwa [fz]))
  obtain ⟨δ, hδ, he, hb⟩ := (eventually_mem_nhdsWithin.and
    ((small (fun δ => δ + δ + 3 * δ) (by fun_prop) (by simp)).and
     (small (fun δ => K * (C * (2 * δ) + 2 * δ)) (by fun_prop) (by simp)))).exists
  change 0 < δ at hδ

  refine ⟨δ, hδ, ?_⟩
  rintro f sol ⟨low, g, w, hf, hl, hg, hw⟩
  obtain ⟨a, ha, hga⟩ := approx_low hδ hl
  obtain ⟨b, hb₂, hb₆⟩ := approx_truncated hδ hw
  refine ⟨HartleySpace.leray (a + b), HartleySpace.solenoidal_leray _, ?_, ?_⟩
  · rw [HartleySpace.solenoidal_iff] at sol
    rw [← HartleySpace.leray_toWeight (Weight.polynomial_mono (by decide)), ← sol, ← map_sub]
    apply (HartleySpace.norm_leray_le _).trans
    rw [hf, map_add, add_sub_add_comm, add_sub_right_comm]
    apply (norm_add_le ..).trans
    exact (add_le_add ((norm_add_le ..).trans (add_le_add ha hg)) hb₂).trans he
  · apply (hK' _).trans
    rw [map_add]
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
      ((hC' a).trans (mul_le_mul_of_nonneg_left hga hC.le)) hb₆)) hK.le

end

/-! ## Two passes -/

/-- A regular restart close in sup norm. -/
def Hit (u : ℝ → H0) (φ : H3) (ε : ℝ) : Prop :=
  ∃ s ∈ Ioc (0 : ℝ) ε, ∃ g : H3, ‖toSup (g - φ)‖ ≤ ε ∧
    IsSolution 1 (toH0 g) (fun t => u (s + t))

variable {f : H0} {u : ℝ → H0} {φ : H3} {ε : ℝ}

/-- Promote L² convergence to H³ convergence after a brief time,
for data bounded in L² ∩ L⁸. -/
lemma regularize {g : ℕ → H3} {B} (hb : ∀ᶠ n in atTop, SobolevSolution.maxL2L8Norm (g n) ≤ B)
    (hc : CauchySeq (fun n => toH0 (g n))) :
    ∃ D > 0, ∀ t ∈ Ioc (0 : ℝ) D, CauchySeq (fun n => solution 1 1 (g n) t) := by
  obtain ⟨_, D, q⟩ := SobolevSolution.smooth_short one_pos 1 B
  refine ⟨D, q.pos, fun t ht => Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
  have good := SobolevSolution.good_polynomial (k := 3) (by decide)
  obtain ⟨τ, hτ, δ, hδ, step⟩ := q.stable ℝ good good ht.1 (half_pos hε)
  obtain ⟨n₁, hn₁⟩ := hb.exists_forall_of_atTop
  obtain ⟨n₂, hn₂⟩ := Metric.cauchySeq_iff.mp hc δ hδ
  have hc' : |(1 : ℝ)| ≤ 1 := le_of_eq (abs_of_pos one_pos)
  refine ⟨max n₁ n₂, fun i hi j hj => ?_⟩
  obtain ⟨hi, hi'⟩ := max_le_iff.mp hi
  obtain ⟨hj, hj'⟩ := max_le_iff.mp hj
  have bi := hn₁ i hi
  have bj := hn₁ j hj
  rw [dist_eq_norm, ← SobolevSolution.solLift_self _ _
    (g i), ← SobolevSolution.solLift_self _ _ (g j)]
  refine lt_of_le_of_lt (step le_rfl hc' bi bj ?_ t ⟨le_rfl, ht.2⟩) (half_lt_self hε)
  refine (HartleySpace.norm_heat_le hτ.le _).trans ?_
  rw [map_sub, ← dist_eq_norm]
  exact (hn₂ i hi' j hj').le

/-- Recover a regular restart when H³ comparisons converge. -/
lemma hit (hu : IsSolution 1 f u) {T} (hT : T ∈ Ioc (0 : ℝ) ε)
    (g : ℕ → H3) (hl : ∀ᶠ n in atTop, T < lifespan 1 1 (g n))
    (conv : ∀ t ∈ Icc (T / 2) T, Tendsto (fun n => toH0 (solution 1 1 (g n) t)) atTop (𝓝 (u t)))
    (near : ∀ t ∈ Icc (T / 2) T, ∀ᶠ n in atTop, ‖toSup (solution 1 1 (g n) t - φ)‖ ≤ ε) :
    Hit u φ ε := by
  have hw : 2 ≤ (Weight.polynomial 3).order := by decide
  -- Obtain an L² ∩ L⁸ bound at the midpoint a.
  let a := T / 2
  have ha : 0 < a := half_pos hT.1
  have ha' : a < T := half_lt_self hT.1
  let v n := solution 1 1 (g n) a
  let B := max (‖u a‖ + 1) (ε + ‖toSup φ‖)
  have cv := conv a ⟨le_rfl, ha'.le⟩
  have bound : ∀ᶠ n in atTop, SobolevSolution.maxL2L8Norm (v n) ≤ B := by
    filter_upwards [cv.norm.eventually (ge_mem_nhds (lt_add_one _)), near a ⟨le_rfl, ha'.le⟩]
      with n l r
    rw [map_sub] at r
    apply SobolevSolution.maxL2L8Norm_bound hw
    · rw [physical]
      exact le_max_of_le_left l
    rw [← eLpNorm_congr_ae (HartleySpace.toLp_ae hw le_top (v n)),
      ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (le_max_of_le_right ((norm_le_norm_sub_add _ _).trans (add_le_add_left r _)))
  obtain ⟨D, hD, step⟩ := regularize bound cv.cauchySeq
  obtain ⟨s, hs, hr⟩ := hu.restart_in ha.le (lt_min ha' (lt_add_of_pos_right _ hD))
  obtain ⟨hsT, hsD⟩ := le_min_iff.mp hs.2

  -- Improve convergence after any further short time. Here s is
  -- picked so the Leray solution has an admissible restart there.
  have hs' : s - a ∈ Ioc 0 D := ⟨sub_pos.mpr hs.1, sub_le_iff_le_add'.mpr hsD⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (step _ hs')
  have hz' : Tendsto (fun n => solution 1 1 (g n) s) atTop (𝓝 z) := by
    apply hz.congr'
    filter_upwards [hl] with n hn
    unfold v
    rw [← SobolevSolution.restart hw one_pos ha.le hs'.1.le, add_sub_cancel]
    rw [add_sub_cancel]
    exact (EReal.coe_le_coe hsT).trans_lt hn
  have e := tendsto_nhds_unique (conv s ⟨hs.1.le, hsT⟩) ((toH0.continuous.tendsto z).comp hz')
  refine ⟨s, ⟨ha.trans hs.1, hsT.trans hT.2⟩, z, ?_, e ▸ hu.restart hr⟩
  exact le_of_tendsto ((toSup.continuous.tendsto _).comp (hz'.sub_const φ)).norm
    (near s ⟨hs.1.le, hsT⟩)

/-- The second pass. Now the error is small in H¹. -/
lemma second (φ : H3) (hε : 0 < ε) :
    ∃ δ > 0, ∃ σ > 0, ∀ {f u}, IsSolution 1 f u → ∀ {a : H3} {d : H1},
      f - toH0 a = toH0 d → Solenoidal a → ‖toSup (a - φ)‖ ≤ δ → ‖d‖ < σ → Hit u φ ε := by
  obtain ⟨T, hT, M, δ, hδ, stab⟩ := Quarter.entry φ hε
  obtain ⟨K, hK, emb⟩ := sobolev
  refine ⟨δ, hδ, δ / K, div_pos hδ hK, fun {f u} hu {a d} eq ha near hd => ?_⟩
  have sol : Solenoidal d := by
    rw [← toH0_coe d, ← eq]
    exact solenoidal_sub hu.sol_init (by rwa [toH0_coe])
  obtain ⟨b, hb, cv⟩ := approx_H3 (by decide) sol
  let g n := a + b n
  have close : ∀ᶠ n in atTop, ‖toSix (b n)‖ ≤ δ := by
    filter_upwards [cv.norm.eventually (ge_mem_nhds hd)] with n hn
    exact (emb _).trans ((le_div_iff₀' hK).mp ((gradNorm_le _).trans hn))
  have step (n) := stab (show g n - φ = (a - φ) + b n from add_sub_right_comm ..) near

  refine hit hu hT g (close.mono fun n hn => (step n hn).1)
    (fun t ht => ?_) (fun t ht => close.mono fun n hn => (step n hn).2.2 t ht)
  refine hu.tendsto_strong hT.1 M ?_ ?_ ⟨(half_pos hT.1).le.trans ht.1, ht.2⟩
  · rw [sub_eq_iff_eq_add'.mp eq]
    apply (((toH0.continuous.tendsto d).comp cv).const_add (toH0 a)).congr
    intro n
    change toH0 a + toH0 (toH1 (b n)) = toH0 (a + b n)
    rw [toH0_toH1, map_add]
  · filter_upwards [close] with n hn
    obtain ⟨life', disc, -⟩ := step n hn
    exact ⟨solenoidal_add ha (hb n), life', disc⟩

public theorem place {φ : H3} (hφ : Solenoidal φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {f : H0} {u}, Near (f - toH0 φ) δ → IsSolution 1 f u →
      ∃ s ∈ Ioc (0 : ℝ) ε, ∃ g : H3, Solenoidal g ∧ ‖(g - φ).toLp ⊤‖ ≤ ε ∧
        ∀ {t : ℝ}, 0 ≤ t → t < SobolevSolution.lifespan 1 1 g → u
          (s + t) = toH0 (SobolevSolution.solution 1 1 g t) := by
  obtain ⟨α, hα, σ, hσ, finish⟩ := second φ (half_pos hε)

  -- First pass.
  obtain ⟨T, hT, M, β, hβ, stab⟩ := Quarter.entry φ (lt_min (half_pos hε) hα)
  obtain ⟨C, hC, comp⟩ := comparison one_pos hT.1 M
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hβ (div_pos hσ hC))
  obtain ⟨δ, hδ, split⟩ := initial_split hr

  refine ⟨δ, hδ, ?_⟩
  intro f u near hu
  obtain ⟨b, hb, small, six⟩ := split (solenoidal_sub hu.sol_init (by rwa [toH0_coe])) near
  let g := φ + b
  have sg := solenoidal_add hφ hb
  obtain ⟨hl, disc, close⟩ := stab (show g - φ = 0 + b by rw [zero_add, add_sub_cancel_left])
    (by rw [map_zero, norm_zero]; exact hβ.le)
    (six.trans (hr'.le.trans (min_le_left ..)))
  have often := (comp hu.toEnergySolution sg hl disc).2
  obtain ⟨s, ⟨hs, d, eq, bound⟩, rest⟩ := (often.and_eventually hu.ae_restart).exists

  -- At s we can apply the second pass.
  have sol := (lwp one_pos 1).solenoidal sg rest.1 ((EReal.coe_le_coe hs.2).trans_lt hl)
  have hd : ‖d‖ < σ := by
    apply bound.trans_lt
    apply (lt_div_iff₀' hC).mp
    rw [map_add, ← sub_sub]
    exact small.trans_lt (hr'.trans_le (min_le_right ..))
  obtain ⟨t, ht, z, hz, hz'⟩ :=
    finish (hu.restart rest) eq sol ((close s hs).trans (min_le_right ..)) hd

  refine ⟨s + t, ⟨add_pos_of_nonneg_of_pos rest.1 ht.1, ?_⟩, z,
    by rw [← toH0_coe]; exact hz'.sol_init, hz.trans (half_lt_self hε).le, ?_⟩
  · exact (add_le_add (hs.2.trans (hT.2.trans (min_le_left ..))) ht.2).trans_eq (add_halves ε)
  · intro r hr lr
    rw [add_assoc]
    exact agree_strong hz'.toEnergySolution hr lr

end LerayHopf

end OAI.MathematicalPhysics.NavierStokes
