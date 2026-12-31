module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp

/-!
# Frozen estimates for velocity averaging

Key Fourier bounds for the gas smoothing argument (V C1.4-5).
The desired gain of regularity will be seen in a *translation
difference* of the moment. Test against a trigonometric
polynomial `P` in spacetime. In a small cap where the metric
can be frozen, we want to write the translation difference
of `P` as (frozen null streaming) of some `H` plus a
remainder small in L² on phase space.

* Aperture bound for each spacetime frequency.
* A multiplier giving the potential `H`. The displacement
  bound and the aperture bound let us control it and its
  derivatives, and still obtain an L² gain on the remainder.
* Sum by orthogonality in spacetime.

Everything is on a fixed cell, for use in rescaled coordinates.
L² gauges here are used for domination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Avg

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open MeasureTheory _root_.Filter _root_.Set Bichar Micro
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Aperture

For the angular sublevel bound project a wave covector to
a vector orthogonal to k. Its metric square is small on the
sublevel set; as a function of spatial momentum this is a
nonzero quadratic form. Use an elementary line bound.
-/

namespace Aperture

variable {g : Mat 4 4} {k : V 4} {p : V 3}

def t : V 4 := Pi.single 0 1

def proj (g : Mat 4 4) (k : V 4) : V 4 →ₗ[ℝ] V 4 where
  toFun v := bil g⁻¹ k t • v - bil g⁻¹ k v • t
  map_add' _ _ := by rw [smul_add, bil_add_right, add_smul, add_sub_add_comm]
  map_smul' r v := by
    rw [bil_smul_right, mul_smul, RingHom.id_apply, smul_sub, smul_comm _ r]

def P (g : Mat 4 4) (k : V 4) : V 3 →ₗ[ℝ] V 4 where
  toFun p := proj g k (tx 0 p)
  map_add' _ _ := by rw [← map_add, ← tx_add, zero_add]
  map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul, ← tx_smul, mul_zero]

def Q (g : Mat 4 4) (k : V 4) (p : V 3) := bil g⁻¹ (P g k p) (P g k p)

lemma P_sp (v : V 4) :
    P g k (sp v) = bil g⁻¹ k t • v - bil g⁻¹ k v • t := by
  change proj g k (tx 0 (sp v)) = proj g k v
  have ht : proj g k t = 0 := sub_self _
  have he : tx 0 (sp v) = v - v 0 • t := by
    ext i; cases i using Fin.cases <;> simp [t, sp_apply]
  rw [he, map_sub, map_smul, ht, smul_zero, sub_zero]

lemma nonzero (hg : Sliced g) (hk : k ≠ 0) :
    ∃ p, Q g k p ≠ 0 := by
  have ht : bil g⁻¹ t t < 0 := hg.speedMetric.neg
  have hp := hg.inv.neg_iff_perp_pos.mp ht
  by_cases he : bil g⁻¹ k t = 0
  · have hk' := hp k ((hg.inv.bil_comm ..).trans he) hk
    refine ⟨sp k, ?_⟩
    rw [Q, P_sp, he, zero_smul, zero_sub, bil_neg_left, bil_neg_right, neg_neg,
      bil_smul_left, bil_smul_right]
    exact mul_ne_zero hk'.ne' (mul_ne_zero hk'.ne' ht.ne)
  let L : V 3 →ₗ[ℝ] ℝ := {
    toFun p := bil g⁻¹ t (P g k p)
    map_add' _ _ := by rw [map_add, bil_add_right]
    map_smul' _ _ := by rw [map_smul, bil_smul_right]; rfl }
  obtain ⟨p, h, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp [V]))
  refine ⟨p, (hp _ h ?_).ne'⟩
  exact fun hh => smul_ne_zero he ne (by
    simpa [P, proj, t, sp_sub, sp_smul, sp_single_zero] using congrArg sp hh)

def factor (g : Mat 4 4) (k : V 4) (p : V 3) : ℝ :=
  aff g p * (bil g⁻¹ k (wav g p) * bil g⁻¹ t t -
    2 * (bil g⁻¹ k t * bil g⁻¹ (wav g p) t))

lemma Q_factor (hg : Sliced g) (hp : p ≠ 0) :
    Q g k p = k ⬝ᵥ tang g p * factor g k p := by
  have he : P g k p = _ := (congrArg (P g k) (sp_wav g p)).symm.trans (P_sp _)
  have eq : bil g⁻¹ k (wav g p) = aff g p * (k ⬝ᵥ tang g p) := by
    rw [bil, raise_wav hg hp, dotProduct_smul]; rfl
  rw [Q, he, bil_sub_self hg.inv.isSymm, factor]
  simp only [bil_smul_left, bil_smul_right, (wav_spec hg hp).null, mul_zero, eq]
  ring

lemma Q_tendsto (hg : Sliced g) (k : V 4) (p : V 3) :
    Tendsto (fun a : Mat 4 4 × V 4 => Q a.1 a.2 p) (𝓝 (g, k)) (𝓝 (Q g k p)) := by
  have hb := (continuous_fst.tendsto (g, k)).matrix_inv hg.det_ne
  have hp : Tendsto (fun a => P a.1 a.2 p) (𝓝 (g, k)) (𝓝 (P g k p)) :=
    ((hb.bil continuousAt_snd tendsto_const_nhds).smul tendsto_const_nhds).sub
      ((hb.bil continuousAt_snd tendsto_const_nhds).smul tendsto_const_nhds)
  exact hb.bil hp hp

lemma cont_factor (hg : Sliced g) (hp : p ≠ 0) (k : V 4) :
    ContinuousAt (fun a : (Mat 4 4 × V 4) × V 3 => factor a.1.1 a.1.2 a.2) ((g, k), p) := by
  have hx := continuous_fst.fst.tendsto ((g, k), p)
  have hy := continuous_fst.snd.tendsto ((g, k), p)
  have b := hx.matrix_inv hg.det_ne
  have d := hx.prodMk_nhds continuousAt_snd
  have w := (cd_wav (n := 0) hg hp).continuousAt.tendsto.comp d
  exact ((cd_aff (n := 0) hg hp).continuousAt.tendsto.comp d).mul
    (((b.bil hy w).mul (b.bil tendsto_const_nhds tendsto_const_nhds)).sub
      (tendsto_const_nhds.mul
        ((b.bil hy tendsto_const_nhds).mul (b.bil w tendsto_const_nhds))))

lemma small_square {w d r : ℝ} (hr : 0 ≤ r) (h : |w ^ 2 - d| ≤ r) :
    |w - √d| ≤ √r ∨ |w + √d| ≤ √r := by
  by_cases hd : d ≤ 0
  · left
    rw [Real.sqrt_eq_zero_of_nonpos hd, sub_zero, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (((sub_zero (w ^ 2)).symm.le.trans (sub_le_sub_left hd _)).trans
      ((le_abs_self _).trans h))
  by_contra! hn
  have hc := mul_lt_mul'' hn.2 hn.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt hr, ← abs_mul, ← sq_sub_sq, Real.sq_sqrt (not_le.mp hd).le] at hc
  exact hc.not_ge h

lemma line {a : ℝ} (ha : a ≠ 0) (b c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume {x | |a * x ^ 2 + 2 * b * x + c| ≤ r * |a|} ≤ ENNReal.ofReal (4 * √r) := by
  let z := b / a
  let d := z ^ 2 - c / a
  let h1 := Metric.closedBall (√d - z) (√r)
  let h2 := Metric.closedBall (-(z + √d)) (√r)
  refine le_trans (measure_mono (t := h1 ∪ h2) ?_) ((measure_union_le ..).trans ?_)
  · intro x hx
    have hi : |(x + z) ^ 2 - d| ≤ r := by
      rw [← mul_le_mul_iff_left₀ (abs_pos.mpr ha), ← abs_mul]
      rw [show ((x + z) ^ 2 - d) * a = a * x ^ 2 + 2 * b * x + c by
        dsimp only [d, z]; field_simp; ring]
      exact hx
    simpa only [mem_union, h1, h2, Metric.mem_closedBall, Real.dist_eq,
      sub_sub_eq_add_sub, sub_neg_eq_add, ← add_assoc] using small_square hr hi
  · unfold h1 h2
    rw [Real.volume_closedBall, Real.volume_closedBall,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
    exact le_of_eq (by norm_num)

lemma of_lines (e : V 3) {J : Set (V 3)} (hJ : IsCompact J) :
    ∃ C, 0 ≤ C ∧ ∀ (S : Set (V 3)), MeasurableSet S → S ⊆ J →
      ∀ r, 0 ≤ r → (∀ x, volume {t : ℝ | x + t • e ∈ S} ≤ ENNReal.ofReal r) →
        volume S ≤ ENNReal.ofReal (C * r) := by
  let I : Set ℝ := Icc 0 1
  let U := (fun z => z.1 - z.2 • e) '' (J ×ˢ I)
  have hU : IsCompact U :=
    (hJ.prod isCompact_Icc).image (continuous_fst.sub (continuous_snd.smul continuous_const))
  refine ⟨volume.real U, measureReal_nonneg, fun S ms sub r hr h => ?_⟩
  let T : Set (V 3 × ℝ) := {z | z.1 + z.2 • e ∈ S}
  have m : MeasurableSet T :=
    ms.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  let μ := volume.restrict U
  let ν := volume.restrict I
  have low : volume S ≤ (μ.prod ν) T := by
    rw [Measure.prod_apply_symm m]
    have hi : (∫⁻ _ : ℝ, volume S ∂ν) = volume S := by simp [ν, I]
    rw [← hi]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono ?_)
    intro t ht
    dsimp only [μ]
    rw [Measure.restrict_apply' hU.measurableSet]
    exact (measure_preimage_add_right _ (t • e) S).symm.le.trans
      (measure_mono fun x hx => ⟨hx, (x + t • e, t), ⟨sub hx, ht⟩, add_sub_cancel_right ..⟩)
  refine low.trans ?_
  rw [Measure.prod_apply m]
  refine (lintegral_mono fun x => (Measure.restrict_le_self _).trans (h x)).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ, mul_comm _ r, ENNReal.ofReal_mul hr,
    ofReal_measureReal hU.measure_ne_top]

lemma line_Q {e : V 3} (hg : Sliced g) (he : Q g k e ≠ 0) (p : V 3)
    {r : ℝ} (hr : 0 ≤ r) :
    volume {x : ℝ | |Q g k (p + x • e)| ≤ r * |Q g k e|} ≤ ENNReal.ofReal (4 * √r) := by
  have eq (x : ℝ) :
      Q g k (p + x • e) =
      Q g k e * x ^ 2 + 2 * bil g⁻¹ (P g k p) (P g k e) * x + Q g k p := by
    unfold Q
    rw [map_add, map_smul, bil_add_self hg.inv.isSymm, bil_smul_right,
      bil_smul_left, bil_smul_right]
    ring
  simp only [eq]
  exact line he _ _ hr

lemma aperture {S : Set (Mat 4 4 × V 4)} (hs : IsCompact S)
    (hg : ∀ a ∈ S, Sliced a.1 ∧ a.2 ≠ 0)
    {J : Set (V 3)} (hJ : IsCompact J) (hne : ∀ p ∈ J, p ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ a ∈ S, ∀ r : ℝ, 0 ≤ r →
      volume {p ∈ J | |a.2 ⬝ᵥ tang a.1 p| ≤ r} ≤ ENNReal.ofReal (C * √r) := by
  have hf : ContinuousOn (fun z => factor z.1.1 z.1.2 z.2) (S ×ˢ J) :=
    fun _ hz => (cont_factor (hg _ hz.1).1 (hne _ hz.2) _).continuousWithinAt
  obtain ⟨B, b⟩ := (hs.prod hJ).exists_bound_of_continuousOn hf
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, by simp⟩
  · rintro _ _ sub ⟨C, hc, h⟩
    exact ⟨C, hc, fun a ha => h a (sub ha)⟩
  · rintro _ _ ⟨C, hc, f⟩ ⟨D, _, g⟩
    refine ⟨max C D, hc.trans (le_max_left ..), fun a ha r hr => ?_⟩
    rcases ha with ha | ha
    · exact (f a ha r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left ..))
    · exact (g a ha r hr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right ..))
  intro a ha
  obtain ⟨e, he⟩ := nonzero (hg a ha).1 (hg a ha).2
  obtain ⟨δ, hδ, hd⟩ := exists_between (abs_pos.mpr he)
  refine ⟨{y | δ < |Q y.1 y.2 e|} ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds
    ((Q_tendsto (hg _ ha).1 _ e).abs.eventually (lt_mem_nhds hd))) self_mem_nhdsWithin, ?_⟩
  obtain ⟨C, hC, h⟩ := of_lines e hJ
  let R := |B| / δ
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨C * (4 * √R), by positivity, fun y hy r hr => ?_⟩
  have ne := abs_pos.mp (hδ.trans hy.1)
  have g := (hg y hy.2).1
  rw [mul_assoc, mul_assoc, ← Real.sqrt_mul hR]
  apply h _ _ (fun _ hp => hp.1) _ (by positivity)
  · intro x
    refine le_trans (measure_mono ?_) (line_Q g ne x (mul_nonneg hR hr))
    intro u hu
    let p := x + u • e
    have hb : |factor y.1 y.2 p| ≤ |B| :=
      (b (y, p) ⟨hy.2, hu.1⟩).trans (le_abs_self _)
    change |Q _ _ p| ≤ _
    rw [Q_factor g (hne p hu.1), abs_mul, mul_right_comm R, mul_comm _ r]
    exact mul_le_mul hu.2 (hb.trans
      ((div_mul_cancel₀ _ hδ.ne').symm.le.trans (mul_le_mul_of_nonneg_left hy.1.le hR)))
      (abs_nonneg _) hr
  · have hc : ContinuousOn (fun p => |y.2 ⬝ᵥ tang y.1 p|) J :=
      fun p hp => ContinuousAt.continuousWithinAt
        (tendsto_const_nhds.dotProduct
          ((cd_tang (n := 0) g (hne p hp)).continuousAt.tendsto.comp
          (tendsto_const_nhds.prodMk_nhds tendsto_id))).abs
    exact (hc.preimage_isClosed_of_isClosed hJ.isClosed isClosed_Iic).measurableSet

end Aperture

/-! ## Orthogonal superposition -/

open Gauge Ultra

def cell : Set (V 4) := Metric.closedBall 0 (1 / 2)

lemma cell_compact : IsCompact cell := isCompact_closedBall ..

structure Poly where
  modes : Finset (Λ 4)
  amp : Λ 4 → ℂ
  bound : ∑ k ∈ modes, ‖amp k‖ ^ 2 ≤ 1

instance : Nonempty Poly := ⟨⟨∅, 0, by simp⟩⟩

abbrev Z := V 4 × V 3

lemma cell_l2 (S : Finset (Λ 4)) (a : Λ 4 → ℂ) :
    L2 (volume.restrict cell) (fun x => ∑ k ∈ S, osc k x * a k)
      (√(∑ k ∈ S, ‖a k‖ ^ 2)) := by
  simp only [← synth_proj]
  let b := projOp (↑S) a
  have hz k (hk : k ∉ S) : b k = 0 := by simp [b, projOp_apply, hk]
  have hs : Summable b := (hasSum_sum_of_ne_finset_zero hz).summable
  have m := hasSum_analyze_sq (memLp_tvol (continuous_synth hs) _)
  rw [analyze_synth hs] at m
  have p : TPer (fun x => ‖synth b x‖ ^ 2) :=
    fun x k => by dsimp only; rw [tper_synth b x k]
  have h := Gauge.ball.lof_integrable_sq
    (((continuous_synth hs).norm.pow 2).continuousOn.integrableOn_compact
      (μ := volume) cell_compact)
  rw [cell, p.integral_closedBall, ← m.tsum_eq,
    tsum_eq_sum (fun k hk => by rw [hz k hk]; simp)] at h
  rw [Finset.sum_congr rfl (g := fun k => ‖a k‖ ^ 2)
    (fun k hk => by simp [b, projOp_apply, hk])] at h
  exact h

variable {J : Set (V 3)}

lemma frame_std (P : Poly) (hJ : IsCompact J)
    {u : Z → ℂ} (hu : ContinuousOn u (cell ×ˢ J))
    {a : Λ 4 → V 3 → ℂ}
    (he : ∀ p ∈ J, ∀ x, u (x, p) = ∑ k ∈ P.modes, osc k x * (P.amp k * a k p))
    {r} (hr : 0 ≤ r) (ha : ∀ k, L2 (volume.restrict J) (a k) r) :
    L2 (volume.restrict (cell ×ˢ J)) u r := by
  let E k p := ‖P.amp k * a k p‖ ^ 2
  have b k : L1 (volume.restrict J) (E k) ((‖P.amp k‖ * r) ^ 2) :=
    ((ha k).lscale (norm_nonneg _) fun _ => (norm_mul ..).le).lsq
  have d := L_valid.sum (t := P.modes) (fun k _ => b k)
  simp only [mul_pow, ← Finset.sum_mul] at d
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  apply Gauge.ball.lswap (v := fun z => u z.swap)
  have e : L2 (volume.restrict J) (fun p => √(∑ k ∈ P.modes, E k p)) r := by
    refine Gauge.ball.lof_sq hr ((d.ldom ?_).lmono
      (mul_le_of_le_one_left (sq_nonneg _) P.bound))
    intro p
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Finset.sum_nonneg
      (fun k _ => sq_nonneg _)), Finset.sum_apply]
  apply e.lunslice
  · rw [Measure.prod_restrict]
    exact (hu.comp continuous_swap.continuousOn
      (fun _ hz => show _ ∈ cell ×ˢ J from ⟨hz.2, hz.1⟩)).aestronglyMeasurable
        (hJ.prod cell_compact).measurableSet
  filter_upwards [ae_restrict_mem hJ.measurableSet] with p hp
  simp only [Prod.swap_prod_mk, he p hp, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact cell_l2 ..

/-! ## The potential symbol

With small scale parameter r, take the difference over displacement
of size r^20. Invert the frozen streaming at mode k with dimensionless
damping r^5: this avoids the angular set where the symbol is small.
-/

def diff (k : Λ 4) (h : V 4) : ℂ := osc k h - 1

def axis (k : Λ 4) : V 4 :=
  if freq k = 0 then Aperture.t else ‖freq k‖⁻¹ • freq k

lemma axis_unit (k : Λ 4) : ‖axis k‖ = 1 := by
  unfold axis
  split
  · simp [Aperture.t, Pi.norm_single]
  · rename_i h
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma axis_freq (k : Λ 4) : ‖freq k‖ • axis k = freq k := by
  unfold axis
  split
  · rename_i h; simp [h]
  · rename_i h; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

lemma diff_le (k : Λ 4) (h : V 4) : ‖diff k h‖ ≤ 2 := by
  simpa [diff, one_add_one_eq_two] using norm_sub_le (osc k h) (1 : ℂ)

def speed (g : Mat 4 4) (k : V 4) (p : V 3) : ℝ := k ⬝ᵥ tang g p

def imagSpeed (g : Mat 4 4) (k : V 4) (p : V 3) : ℂ :=
  Complex.I * speed g k p

def base (h : V 4) (k : Λ 4) : ℂ := diff k h / ‖freq k‖

lemma base_mul (h : V 4) (k : Λ 4) : base h k * ‖freq k‖ = diff k h := by
  by_cases e : freq k = 0
  · simp [e, diff, osc]
  exact div_mul_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr e)

lemma base_le (h : V 4) (k : Λ 4) : ‖base h k‖ ≤ (4 : ℕ) * ‖h‖ := by
  by_cases e : freq k = 0
  · simp [e, base]
  rw [base, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ (norm_pos_iff.mpr e),
    mul_right_comm, diff, osc, ← cis_zero]
  exact (norm_cis_sub_le _ 0).trans (by rw [sub_zero]; exact norm_dotProduct_le ..)

lemma ispeed_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {G : E → Mat 4 4} {κ : E → V 4} {P : E → V 3}
    (hG : ContDiffAt ℝ 1 G x) (hk : ContDiffAt ℝ 1 κ x)
    (hP : ContDiffAt ℝ 1 P x) (hg : Sliced (G x)) (hp : P x ≠ 0) :
    ContDiffAt ℝ 1 (fun y => imagSpeed (G y) (κ y) (P y)) x :=
  contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hk.dotProduct (by exact (cd_tang hg hp).comp (f := fun y => (G y, P y)) x (hG.prodMk hP))))

structure Freeze where
  g : Mat 4 4
  h : V 4
  r : ℝ

namespace Freeze

variable (d : Freeze) (k : Λ 4) (p : V 3)

def denom := imagSpeed d.g (axis k) p + ((d.r ^ 5 : ℝ) : ℂ)
def c := base d.h k / d.denom k p
def cx (v : V 4) := Complex.I * (freq k ⬝ᵥ v : ℝ) * d.c k p
def cp (v : V 3) := fderiv ℝ (d.c k) p v
def rem := diff k d.h - d.cx k p (tang d.g p)

lemma re_le : d.r ^ 5 ≤ ‖d.denom k p‖ := by
  simpa [denom, imagSpeed, -Complex.ofReal_pow] using Complex.re_le_norm (d.denom k p)
lemma im_le : |speed d.g (axis k) p| ≤ ‖d.denom k p‖ := by
  simpa [denom, imagSpeed, -Complex.ofReal_pow] using Complex.abs_im_le_norm (d.denom k p)
lemma ne (hr : 0 < d.r) : d.denom k p ≠ 0 :=
  norm_pos_iff.mp ((pow_pos hr _).trans_le (d.re_le k p))
lemma c_eq (hr : 0 < d.r) : d.c k p * d.denom k p = base d.h k :=
  div_mul_cancel₀ _ (d.ne k p hr)

lemma cx_eq (v : V 4) (hr : 0 < d.r) :
    d.cx k p v * d.denom k p = diff k d.h * (Complex.I * (axis k ⬝ᵥ v : ℝ)) := by
  have eq := congrArg (· ⬝ᵥ v) (axis_freq k)
  rw [smul_dotProduct, smul_eq_mul] at eq
  rw [cx, mul_assoc, d.c_eq k p hr, ← eq, ← base_mul, Complex.ofReal_mul]
  ac_rfl

lemma rem_eq (hr : 0 < d.r) :
    d.rem k p * d.denom k p = diff k d.h * ((d.r ^ 5 : ℝ) : ℂ) := by
  rw [rem, sub_mul, d.cx_eq k p _ hr, denom, mul_add, imagSpeed, speed, add_sub_cancel_left]

lemma denom_cd (hg : Sliced d.g) (hp : p ≠ 0) : ContDiffAt ℝ 1 (d.denom k) p :=
  (ispeed_cd contDiffAt_const contDiffAt_const contDiffAt_id hg hp).add contDiffAt_const

lemma c_cd (hr : 0 < d.r) (hg : Sliced d.g) (hp : p ≠ 0) : ContDiffAt ℝ 1 (d.c k) p := by
  unfold c; simp only [div_eq_mul_inv]
  exact contDiffAt_const.mul ((d.denom_cd k p hg hp).inv (d.ne k p hr))

lemma cp_eq (v : V 3) (hr : 0 < d.r) (hg : Sliced d.g) (hp : p ≠ 0) :
    d.cp k p v * d.denom k p =
      -(d.c k p * fderiv ℝ (imagSpeed d.g (axis k)) p v) := by
  have e := fderiv_mul ((d.c_cd k p hr hg hp).differentiableAt one_ne_zero)
    ((d.denom_cd k p hg hp).differentiableAt one_ne_zero)
  have z : d.c k * d.denom k = fun _ => base d.h k := funext fun p => d.c_eq k p hr
  rw [z, fderiv_fun_const, show fderiv ℝ (d.denom k) p = _ from fderiv_add_const _] at e
  rw [mul_comm, eq_neg_iff_add_eq_zero, add_comm]
  exact DFunLike.congr_fun e.symm v

lemma cancel (hr : 0 < d.r) {z : ℂ} {b : ℝ} (hz : ‖z * d.denom k p‖ ≤ b * d.r ^ 5) :
    ‖z‖ ≤ b := by
  rw [norm_mul] at hz
  exact (mul_le_mul_iff_left₀ (pow_pos hr 5)).mp
    ((mul_le_mul_of_nonneg_left (d.re_le k p) (norm_nonneg _)).trans hz)

lemma c_bd (hr : 0 < d.r) (hh : ‖d.h‖ ≤ d.r ^ 20) :
    ‖d.c k p‖ ≤ (4 : ℕ) * d.r ^ 15 := by
  apply d.cancel k p hr
  rw [d.c_eq k p hr, mul_assoc, ← pow_add]
  exact (base_le ..).trans (mul_le_mul_of_nonneg_left hh (by positivity))

lemma cx_bd (v : V 4) (hr : 0 < d.r) :
    ‖d.cx k p v‖ ≤ 2 * ((4 : ℕ) * ‖v‖) * (d.r ^ 5)⁻¹ := by
  apply d.cancel k p hr
  rw [d.cx_eq k p v hr, mul_assoc _ (_⁻¹), inv_mul_cancel₀ (pow_pos hr 5).ne', mul_one,
    norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  exact mul_le_mul (diff_le ..) (by simpa [axis_unit] using norm_dotProduct_le (axis k) v)
    (norm_nonneg _) (by norm_num)

lemma cp_bd (v : V 3) (hr : 0 < d.r) (hh : ‖d.h‖ ≤ d.r ^ 20) (hg : Sliced d.g) (hp : p ≠ 0)
    {B} (hb : ‖fderiv ℝ (imagSpeed d.g (axis k)) p v‖ ≤ B) :
    ‖d.cp k p v‖ ≤ (4 : ℕ) * B * d.r ^ 10 := by
  apply d.cancel k p hr
  rw [d.cp_eq k p v hr hg hp, norm_neg, norm_mul, mul_assoc _ (_ ^ 10), ← pow_add,
    mul_right_comm _ B]
  exact mul_le_mul (d.c_bd k p hr hh) hb (norm_nonneg _) (by positivity)

lemma rem_mul (hr : 0 < d.r) :
    ‖d.rem k p * d.denom k p‖ ≤ 2 * d.r ^ 5 := by
  rw [d.rem_eq k p hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hr _).le]
  exact mul_le_mul_of_nonneg_right (diff_le ..) (pow_pos hr _).le

lemma rem_bd (hr : 0 < d.r) : ‖d.rem k p‖ ≤ 2 := d.cancel k p hr (d.rem_mul k p hr)

lemma rem_good (hr : 0 < d.r) (h : d.r ^ 4 < |speed d.g (axis k) p|) :
    ‖d.rem k p‖ ≤ 2 * d.r := by
  rw [← mul_le_mul_iff_left₀ (pow_pos hr 4)]
  refine (mul_le_mul_of_nonneg_left (h.le.trans (d.im_le k p)) (norm_nonneg _)).trans ?_
  rw [← norm_mul, mul_assoc, ← pow_succ']
  exact d.rem_mul k p hr

lemma lbound {f : V 3 → ℂ} (hJ : IsCompact J) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ p ∈ J, ‖f p‖ ≤ b) :
    L2 (volume.restrict J) f (√(volume.real J) * b) := by
  let : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hJ.measure_lt_top⟩
  simpa only [OneTwo.root_two, Measure.real, Measure.restrict_apply_univ] using
    Gauge.ball.lbound (p := .two) hb ((ae_restrict_mem hJ.measurableSet).mono h)

lemma rem_l2 (hr : 0 < d.r) (hJ : IsCompact J)
    {C} (hc : 0 ≤ C)
    (ap : volume {p ∈ J | |speed d.g (axis k) p| ≤ d.r ^ 4} ≤
      ENNReal.ofReal (C * √(d.r ^ 4))) :
    L2 (volume.restrict J) (d.rem k) ((√C * 2 + √(volume.real J) * 2) * d.r) := by
  let U := toMeasurable volume {p ∈ J | |speed d.g (axis k) p| ≤ d.r ^ 4}
  have m : MeasurableSet U := measurableSet_toMeasurable ..
  have hu : volume U ≤ ENNReal.ofReal (C * d.r ^ 2) := by
    simpa [U, show d.r ^ 4 = (d.r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)] using ap
  have : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hu.trans_lt ENNReal.ofReal_lt_top⟩
  have poor : L2 (volume.restrict U) (d.rem k) (√C * 2 * d.r) := by
    refine (Gauge.ball.lbound (by norm_num) (.of_forall fun p => d.rem_bd k p hr)).lmono ?_
    rw [OneTwo.root_two, Measure.real, Measure.restrict_apply_univ, mul_right_comm _ 2 d.r]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    simpa [Real.sqrt_mul hc, Real.sqrt_sq hr.le] using
      Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hu)
  have good := lbound (f := fun _ => ((2 * d.r : ℝ) : ℂ)) hJ
    (by positivity : 0 ≤ 2 * d.r) (fun _ _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  rw [add_mul, mul_assoc (√(volume.real J)) 2 d.r]
  refine (poor.lindicator m).lrestrict.lpair_ae good ?_
  filter_upwards [ae_restrict_mem hJ.measurableSet] with p hp
  by_cases h : p ∈ U
  · rw [indicator_of_mem h]
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact (d.rem_good k p hr (not_le.mp (fun e => h (subset_toMeasurable _ _ ⟨hp, e⟩)))).trans
    (le_add_of_nonneg_left (norm_nonneg _))

end Freeze

/-! ## The potential for a polynomial test -/

namespace Poly

variable (P : Poly) (d : Freeze)

def wave (x : V 4) := ∑ k ∈ P.modes, osc k x * P.amp k

lemma wave_per : TPer P.wave := by
  intro x k; simp only [wave, fun l => tper_osc l x k]

lemma wave_cont : Continuous P.wave := continuous_finsetSum _ fun k _ =>
  (continuous_osc k).mul continuous_const

def H (z : Z) := ∑ k ∈ P.modes, osc k z.1 * (P.amp k * d.c k z.2)

def residue (z : Z) :=
  P.wave (z.1 + d.h) - P.wave z.1 - fderiv ℝ (P.H d) z (tang d.g z.2, 0)

variable (hr : 0 < d.r) (hg : Sliced d.g)
include hr hg

lemma cd {z : Z} (hp : z.2 ≠ 0) : ContDiffAt ℝ 1 (P.H d) z :=
  ContDiffAt.sum fun k _ => ((contDiff_osc k).contDiffAt.comp z contDiffAt_fst).mul
    (contDiffAt_const.mul ((d.c_cd k _ hr hg hp).comp z contDiffAt_snd))

variable (x : V 4) {p : V 3}

lemma deriv (hp : p ≠ 0) (v : V 4) (w : V 3) :
    fderiv ℝ (P.H d) (x, p) (v, w) =
      ∑ k ∈ P.modes, osc k x * (P.amp k * (d.cp k p w + d.cx k p v)) := by
  have h : HasFDerivAt (P.H d) _ (x, p) := HasFDerivAt.fun_sum (u := P.modes) fun k _ =>
    ((((contDiff_osc (k := 1) k).differentiable one_ne_zero x).hasFDerivAt.comp
      (f := Prod.fst) (x, p) hasFDerivAt_fst).mul
      ((((d.c_cd k p hr hg hp).differentiableAt one_ne_zero).hasFDerivAt.comp
        (f := Prod.snd) (x, p) hasFDerivAt_snd).const_mul (P.amp k)))
  rw [h.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq : fderiv ℝ (osc k) x v = Complex.I * (freq k ⬝ᵥ v : ℝ) * osc k x :=
    fderiv_cis_dot ..
  change osc k x * (P.amp k * d.cp k p w) +
    (P.amp k * d.c k p) * fderiv ℝ (osc k) x v = _
  rw [eq, Freeze.cx, mul_add (P.amp k), mul_add]
  ac_rfl

lemma dx (hp : p ≠ 0) (v : V 4) :
    fderiv ℝ (P.H d) (x, p) (v, 0) =
      ∑ k ∈ P.modes, osc k x * (P.amp k * d.cx k p v) := by
  simp [deriv P d hr hg x hp, Freeze.cp]

lemma dp (hp : p ≠ 0) (w : V 3) :
    fderiv ℝ (P.H d) (x, p) (0, w) =
      ∑ k ∈ P.modes, osc k x * (P.amp k * d.cp k p w) := by
  simp [deriv P d hr hg x hp, Freeze.cx]

lemma residue_sum (hp : p ≠ 0) :
    P.residue d (x, p) = ∑ k ∈ P.modes, osc k x * (P.amp k * d.rem k p) := by
  rw [residue, wave, wave, P.dx d hr hg x hp, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [osc_at_add, Freeze.rem, diff]; ring

end Poly

lemma frame_bd (P : Poly) (hJ : IsCompact J)
    {u : Z → ℂ} (hu : ContinuousOn u (cell ×ˢ J))
    {a : Λ 4 → V 3 → ℂ}
    (he : ∀ p ∈ J, ∀ x, u (x, p) = ∑ k ∈ P.modes, osc k x * (P.amp k * a k p))
    {b r} (hr : 0 ≤ b * r) (ha : ∀ k, ∀ p ∈ J, ‖a k p‖ ≤ b * r) :
    L2 (volume.restrict (cell ×ˢ J)) u (√(volume.real J) * b * r) := by
  rw [mul_assoc]
  exact frame_std P hJ hu he (by positivity)
    (fun k => Freeze.lbound hJ hr (ha k))

lemma bound_of_const {α : Type} [MeasurableSpace α] {μ : Hy (Measure α)} {u : Hy (α → ℂ)}
    {r : Hy ℝ} (b : ℝ) (h : Ev (L2 μ u (b * r))) :
    u ≲g[L2 μ] r :=
  ⟨_, h, Budget.base.of_bound ((Bound.refl r).const_mul b)⟩

structure Frost (K : Set (Mat 4 4)) (J : Set (V 3)) (d : Hy Freeze) : Prop where
  cK : IsCompact K
  sliced : ∀ g ∈ K, Sliced g
  cJ : IsCompact J
  away : ∀ p ∈ J, p ≠ 0
  good : Ev (d.g ∈ K ∧ 0 < d.r ∧ ‖d.h‖ ≤ d.r ^ 20)

namespace Frost

variable {K : Set (Mat 4 4)} {d : Hy Freeze} (f : Frost K J d) (P : Hy Poly)
include f
lemma cd : Ev (∀ z : Z, z.2 ∈ J → ContDiffAt ℝ 1 (P.H d) z) :=
  f.good.mono (fun h _ hz => Poly.cd _ _ h.2.1 (f.sliced _ h.1) (f.away _ hz))

lemma cont_d (v : Z) :
    Ev (ContinuousOn (fun z => fderiv ℝ (P.H d) z v) (cell ×ˢ J)) :=
  (f.cd P).mono (fun h _ hz =>
    (((h _ hz.2).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt)

lemma bound :
    P.H d ≲g[L2 (volume.restrict (cell ×ˢ J))] d.r ^ 15 := by
  apply bound_of_const (√(volume.real J) * (4 : ℕ))
  filter_upwards [f.cd P, f.good] with i hc h
  have hr := h.2.1
  exact frame_bd P f.cJ (fun z hz => (hc _ hz.2).continuousAt.continuousWithinAt)
    (a := d.c) (fun _ _ _ => rfl) (by positivity) (fun _ _ _ => d.c_bd _ _ hr h.2.2)

lemma dx (v : V 4) :
    (fun z => fderiv ℝ (P.H d) z (v, 0)) ≲g[L2 (volume.restrict (cell ×ˢ J))] (d.r ^ 5)⁻¹ := by
  apply bound_of_const (√(volume.real J) * (2 * ((4 : ℕ) * ‖v‖)))
  filter_upwards [f.cont_d P (v, 0), f.good] with i hc h
  have hr := h.2.1
  exact frame_bd P f.cJ hc
    (fun p hp x => P.dx d hr (f.sliced _ h.1) x (f.away _ hp) v) (by positivity)
    (fun k p _ => d.cx_bd k p v hr)

lemma dp (v : V 3) :
    (fun z => fderiv ℝ (P.H d) z (0, v)) ≲g[L2 (volume.restrict (cell ×ˢ J))] d.r ^ 10 := by
  have c : ContinuousOn (fun y => fderiv ℝ (imagSpeed y.1.1 y.1.2) y.2 v)
      ((K ×ˢ Metric.sphere 0 1) ×ˢ J) := by
    intro y hy
    have h : ContDiffAt ℝ 0 (fun y => fderiv ℝ (imagSpeed y.1.1 y.1.2) y.2) y :=
      ContDiffAt.fderiv (n := 1)
        (ispeed_cd contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd contDiffAt_snd
          (f.sliced _ hy.1.1) (f.away _ hy.2)) contDiffAt_snd (by simp)
    exact (h.continuousAt.clm_apply continuousAt_const).continuousWithinAt
  obtain ⟨B, b⟩ := ((f.cK.prod (isCompact_sphere ..)).prod f.cJ).exists_bound_of_continuousOn c
  apply bound_of_const (√(volume.real J) * ((4 : ℕ) * |B|))
  filter_upwards [f.cont_d P (0, v), f.good] with i hc h
  have hr := h.2.1
  have hg := f.sliced _ h.1
  exact frame_bd P f.cJ hc
    (fun p hp x => P.dp d hr hg x (f.away _ hp) v) (by positivity)
    (fun k p hp => d.cp_bd k p v hr h.2.2 hg (f.away _ hp)
      ((b ((d.g, axis k), p) ⟨⟨h.1, mem_sphere_zero_iff_norm.mpr (axis_unit k)⟩, hp⟩).trans
        (le_abs_self _)))

lemma residue :
    P.residue d ≲g[L2 (volume.restrict (cell ×ˢ J))] d.r := by
  obtain ⟨C, hC, ap⟩ := Aperture.aperture (f.cK.prod (isCompact_sphere 0 1))
    (fun _ hy => ⟨f.sliced _ hy.1,
      ne_zero_of_norm_one (mem_sphere_zero_iff_norm.mp hy.2)⟩) f.cJ f.away
  apply bound_of_const (√C * 2 + √(volume.real J) * 2)
  filter_upwards [f.cd P, f.good] with i hc h
  have hr := h.2.1
  have hg := f.sliced _ h.1
  refine frame_std P f.cJ (u := P.residue d) (a := d.rem) ?_
    (fun p hp x => P.residue_sum d hr hg x (f.away _ hp))
    (by positivity) (fun k => d.rem_l2 k hr f.cJ hC
      (ap (d.g, axis k) ⟨h.1, mem_sphere_zero_iff_norm.mpr (axis_unit k)⟩ _ (by positivity)))
  unfold Poly.residue
  intro z hz
  have t : ContinuousAt (fun y : Z => tang d.g y.2) z :=
    (cd_tang (n := 0) hg (f.away _ hz.2)).continuousAt.comp (x := z) (f := fun y : Z => (d.g, y.2))
      (continuousAt_const.prodMk continuousAt_snd)
  exact (((P.wave_cont.comp (continuous_fst.add continuous_const)).sub
    (P.wave_cont.comp continuous_fst)).continuousAt.sub
      (((hc z hz.2).continuousAt_fderiv one_ne_zero).clm_apply
        (t.prodMk continuousAt_const))).continuousWithinAt

end Frost

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Avg
