module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral.Affinity
import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral.EnergyLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Support
import OAI.MathematicalPhysics.NewtonianGravity.Five.Free
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate FourierTransform InnerProductSpace Real Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral
open Hamilton
open scoped FastWave FastNormed

variable {r h : ℝ}

/-! ### Vector Fourier averaging -/

section

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def avg (r : ℝ) (p : ℝ → H) (b : ℝ → ℝ) : ℝ → H :=
  𝓕 ((Ioo 0 r).indicator (fun t => (b t : ℂ) • p t))

variable {p : ℝ → H} {b : ℝ → ℝ}

lemma avg_mass (hp : Continuous p) (hb : Continuous b) (r : ℝ) :
    Integrable (fun ξ => ‖avg r p b ξ‖ ^ 2) ∧
    ∫ ξ, ‖avg r p b ξ‖ ^ 2 = ∫ t in Ioo 0 r, b t ^ 2 * ‖p t‖ ^ 2 := by
  simpa only [avg, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using
    plancherel_cut (f := fun t => (b t : ℂ) • p t) (by fun_prop) 0 r

def ω (ξ : ℝ) : ℝ := -2 * π * ξ

def phase (ξ t : ℝ) := Complex.exp (↑(ω ξ * t) * Complex.I)

@[fun_prop] lemma phase_cont (ξ : ℝ) : Continuous (phase ξ) := by unfold phase; fun_prop

omit [CompleteSpace H] in
lemma avg_eq (hr : 0 < r) (ξ : ℝ) :
    avg r p b ξ = ∫ t in 0..r, phase ξ t • (b t : ℂ) • p t := by
  rw [avg, Real.fourier_eq', intervalIntegral.integral_of_le hr.le,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases h : t ∈ Ioo 0 r <;> simp [h, phase, ω, mul_assoc]

lemma map_avg (hr : 0 < r) (hp : Continuous p) (hb : Continuous b)
    (B : H →L[ℂ] G) (ξ : ℝ) :
    B (avg r p b ξ) = avg r (fun t => B (p t)) b ξ := by
  rw [avg_eq hr, avg_eq hr, ← B.intervalIntegral_comp_comm]
  · simp only [map_smul]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

local notation "i" => Complex.I

lemma ibp (hr : 0 < r) (hh : 0 < h)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (-i / h * g t) t) (ξ : ℝ) :
    avg r g (sine 0 r) ξ =
      (↑(h * ω ξ) : ℂ) * avg r f (sine 0 r) ξ - (i * h) * avg r f (sine' 0 r) ξ := by
  let w := phase ξ
  let b t : ℂ := sine 0 r t
  let b' t : ℂ := sine' 0 r t
  let F := fun t => i * h * (w t * (b t * f t))
  let X := fun t => w t * (b t * g t)
  let Y := fun t => (↑(h * ω ξ) : ℂ) * (w t * (b t * f t))
  let Z := fun t => i * h * (w t * (b' t * f t))
  have hw : Continuous w := phase_cont _
  have hb : Continuous b := Complex.continuous_ofReal.comp (sine_continuous ..)
  have hb' : Continuous b' := Complex.continuous_ofReal.comp (sine'_continuous ..)
  have hd' (t : ℝ) : HasDerivAt F (X t - (Y t - Z t)) t := by
    have ht : HasDerivAt w (w t * (ω ξ * i)) t := by
      simpa only [phase, w, mul_one] using!
        ((((hasDerivAt_id' t).const_mul (ω ξ)).ofReal_comp).mul_const i).cexp
    have ht' : HasDerivAt b (b' t) t := (sine_deriv ..).ofReal_comp
    refine ((ht.mul (ht'.mul (hd t))).const_mul (i * h)).congr_deriv ?_
    simp only [X, Y, Z, Pi.mul_apply, Complex.ofReal_mul]
    have e : i * h * (-i / h) = 1 := by
      rw [mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hh.ne'), mul_neg,
        Complex.I_mul_I, neg_neg]
    linear_combination
      (h * w t * f t * ω ξ * b t) * Complex.I_sq + (w t * b t * g t) * e
  have ix : IntervalIntegrable X volume 0 r := (hw.mul (hb.mul hg)).intervalIntegrable ..
  have iy : IntervalIntegrable Y volume 0 r :=
    (continuous_const.mul (hw.mul (hb.mul hf))).intervalIntegrable ..
  have iz : IntervalIntegrable Z volume 0 r :=
    (continuous_const.mul (hw.mul (hb'.mul hf))).intervalIntegrable ..
  rw [avg_eq hr, avg_eq hr, avg_eq hr, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← sub_eq_zero]
  change (∫ t in 0..r, X t) - ((∫ t in 0..r, Y t) - (∫ t in 0..r, Z t)) = 0
  rw [← intervalIntegral.integral_sub iy iz,
    ← intervalIntegral.integral_sub ix (iy.sub iz),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd' t) (ix.sub (iy.sub iz))]
  have : sine 0 r r = 0 := by simpa using sine_right 0 hr
  simp [F, b, this, sine_left]

variable {A : H → H → Prop} {U : ℝ → H ≃ₗᵢ[ℂ] H}

omit [CompleteSpace H] in
lemma deriv_test (he : IsEvolution A h U) (v : H)
    {x y : H} (hx : A x y) (t : ℝ) :
    HasDerivAt (fun s => ⟪x, U s v⟫_ℂ) (-i / h * ⟪y, U t v⟫_ℂ) t := by
  have e (s : ℝ) (z : H) : ⟪z, U s v⟫_ℂ = ⟪U (-s) z, v⟫_ℂ := by
    rw [← (U (-s)).inner_map_map, ← he.add, neg_add_cancel, he.zero]
  simp_rw [e]
  have ht := (he.equation hx _).scomp t ((hasDerivAt_id' t).neg)
  refine (ht.inner ℂ (hasDerivAt_const t v)).congr_deriv ?_
  rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left, inner_smul_left]
  simp [neg_div]

/-- Graph identity tested against graph vectors. -/
lemma avg_graph (hr : 0 < r) (hh : 0 < h) (ha : SelfAdjointGraph A)
    (he : IsEvolution A h U) (v : H) (ξ : ℝ) :
    let p t := U t v
    let u := avg r p (sine 0 r) ξ
    A u ((↑(h * ω ξ) : ℂ) • u - (i * h) • avg r p (sine' 0 r) ξ) := by
  dsimp only
  rw [ha.iff_adjoint]
  intro x y hx
  rw [inner_sub_right, inner_smul_right, inner_smul_right]
  have hp := he.continuous v
  simp_rw [← innerSL_apply_apply, map_avg hr hp (sine_continuous ..),
    map_avg hr hp (sine'_continuous ..)]
  exact ibp hr hh (continuous_const.inner hp) (continuous_const.inner hp)
    (deriv_test he v hx) ξ

omit [CompleteSpace H] in
lemma graph_smul (ha : SelfAdjointGraph A) {x y : H} (hx : A x y) (c : ℂ) :
    A (c • x) (c • y) := by
  rw [ha.iff_adjoint] at hx ⊢
  intro u v hu
  rw [inner_smul_right, inner_smul_right, hx u v hu]

lemma select_freq {N R W : ℝ → ℝ} {d k : ℝ} (hd : 0 < d)
    (hN : Integrable (fun ξ => N ξ ^ 2) ∧ ∫ ξ, N ξ ^ 2 = 1)
    (hR : Integrable (fun ξ => R ξ ^ 2) ∧ ∫ ξ, R ξ ^ 2 = k ^ 2)
    (hW : Integrable (fun ξ => W ξ ^ 2) ∧ ∫ ξ, W ξ ^ 2 < d ^ 2) :
    ∃ ξ, N ξ ≠ 0 ∧
      |R ξ / N ξ| ≤ √(k ^ 2 + d) ∧
      (W ξ / N ξ) ^ 2 ≤ d * (k ^ 2 + d) := by
  have hx : ∃ ξ, d * R ξ ^ 2 + W ξ ^ 2 < d * (k ^ 2 + d) * N ξ ^ 2 := by
    by_contra! h
    have e := integral_mono (hN.1.const_mul _) ((hR.1.const_mul d).add hW.1) h
    simp only [Pi.add_apply] at e
    rw [integral_add (hR.1.const_mul d) hW.1, integral_const_mul, integral_const_mul,
      hN.2, hR.2] at e
    est [e, hW.2]
  obtain ⟨ξ, hξ⟩ := hx
  have h : N ξ ≠ 0 := by est [hd, hξ]
  refine ⟨ξ, h, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs, div_pow, div_le_iff₀ (sq_pos_of_ne_zero h), ← mul_le_mul_iff_right₀ hd]
    est [hξ]
  · rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero h)]
    est [hξ, hd]

lemma normalized (hr : 0 < r) (hh : 0 < h) (ha : SelfAdjointGraph A)
    (he : IsEvolution A h U) (v : H) (hv : ‖v‖ = 1) (B : H →L[ℂ] G)
    {d : ℝ} (hd : 0 < d)
    (hcost : ∫ t in Ioo 0 r, (sine 0 r t) ^ 2 * ‖B (U t v)‖ ^ 2 < d ^ 2) :
    ∃ x y : H, ∃ c : ℝ, ‖x‖ = 1 ∧ A x y ∧
      ‖y - (c:ℂ) • x‖ ≤ √((π / r) ^ 2 + d) * h ∧ ‖B x‖ ^ 2 ≤ d * ((π / r) ^ 2 + d) := by
  let p t := U t v
  let u := avg r p (sine 0 r)
  let w := avg r p (sine' 0 r)
  have hp : Continuous p := he.continuous _
  have hn t : ‖p t‖ = 1 := (U t).norm_map v |>.trans hv
  obtain ⟨nu, eu⟩ := avg_mass hp (sine_continuous 0 r) r
  obtain ⟨nw, ew⟩ := avg_mass hp (sine'_continuous 0 r) r
  simp only [hn, one_pow, mul_one] at eu ew
  obtain ⟨nb, eb⟩ := avg_mass (p := fun t => B (p t)) (B.continuous.comp hp)
    (sine_continuous 0 r) r
  simp_rw [← map_avg hr hp (sine_continuous ..)] at nb eb
  obtain ⟨ξ, hξ, hw, hb⟩ := select_freq (N := fun ξ => ‖u ξ‖) (R := fun ξ => ‖w ξ‖)
    (W := fun ξ => ‖B (u ξ)‖) (k := π / r) hd
    ⟨nu, eu.trans (by simpa using sine_normalized 0 hr)⟩
    ⟨nw, ew.trans (by simpa using sine'_mass 0 hr)⟩ ⟨nb, eb.trans_lt hcost⟩
  let s := (↑‖u ξ‖ : ℂ)⁻¹
  have hs : ‖s‖ = ‖u ξ‖⁻¹ := by simp [s]
  let c := h * ω ξ
  have hg : A (u ξ) ((c:ℂ) • u ξ - (i * h) • w ξ) := avg_graph hr hh ha he v ξ
  refine ⟨_, _, c, ?_, graph_smul ha hg s, ?_, ?_⟩
  · rw [norm_smul, hs, inv_mul_cancel₀ hξ]
  · rw [smul_comm (c:ℂ), ← smul_sub, sub_sub_cancel_left, norm_smul, norm_neg,
      norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hh.le,
      one_mul, hs, mul_comm h, ← mul_assoc, ← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hw) hh.le
  · rw [map_smul, norm_smul, hs, ← div_eq_inv_mul]
    exact hb

end

/-! ### The semiclassical family -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {S : System E}

local notation "small" => 𝓝[>] (0 : ℝ)

/-- Quasimodes at scaled error at most k in the limit. -/
structure Mode (S : System E) (k : ℝ) where
  x : ℝ → Wave E
  norm (h : ℝ) : ‖x h‖ = 1
  y : ℝ → Wave E
  graph {h : ℝ} : 0 < h → Hamilton.graph S.pot h (x h) (y h)
  c : ℝ → ℝ
  bound : ℝ → ℝ
  resid {h : ℝ} : 0 < h → ‖y h - (c h : ℂ) • x h‖ ≤ bound h * h
  tendsto_bound : Tendsto bound small (𝓝 k)

variable {k : ℝ}

def Mode.ψ (m : Mode S k) (h : ℝ) := Ensemble.pure (m.x h) (m.norm h)

def Mode.μ (m : Mode S k) (h : ℝ) := husimi h (m.ψ h)

open Kinetic

def T (h : ℝ) : Wave E →L[ℂ] Wave (E × E) :=
  Packet.transform h (Packet.gaussian h)

lemma norm_T (h : ℝ) (x : Wave E) : ‖T h x‖ = ‖x‖ := by
  rw [T, Packet.norm_transform, Packet.norm_gaussian, one_mul]

def B (W : C(K E, ℝ)) (h : ℝ) := smbl 1 W ∘L T h

lemma norm_B (W : C(K E, ℝ)) (h : ℝ) (x : Wave E) (hx : ‖x‖ = 1) :
    ‖B W h x‖ ≤ ‖W‖ :=
  (ContinuousLinearMap.le_of_opNorm_le _ (smbl_norm 1 W) (T h x)).trans
    (by rw [norm_T, hx, mul_one])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma scale_one (z : E × E) : K.scaleEmb 1 z = K.emb z := by
  rw [K.scaleEmb, inv_one, one_smul]

lemma cost_B (W : C(K E, ℝ)) (h : ℝ) (x : Wave E) (hx : ‖x‖ = 1) :
    ‖B W h x‖ ^ 2 = ∫ z, W z ^ 2 ∂K.push (husimi h (Ensemble.pure x hx)) := by
  rw [K.push, ProbabilityMeasure.toMeasure_map,
    integral_map K.continuous_emb.measurable.aemeasurable
      (show Continuous fun z => W z ^ 2 from W.continuous.pow 2).aestronglyMeasurable,
    husimi, packetLaw_pure]
  change ‖mult _ (T h x)‖ ^ 2 = _
  rw [norm_mult_sq_eq_integral (smbl_mem 1 W)]
  simp only [T, scale_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

def coherent (z : E × E) (h : ℝ) := Packet.packet h (Packet.gaussian h) z

lemma norm_coherent (z : E × E) (h : ℝ) : ‖coherent z h‖ = 1 := by
  rw [coherent, Packet.norm_packet, Packet.norm_gaussian]

def cost (S : System E) (z : E × E) (W : C(K E, ℝ)) (h t : ℝ) :=
  ‖B W h (evolution S.pot h t (coherent z h))‖ ^ 2

variable {z : E × E} {W : C(K E, ℝ)}

theorem integral_limit {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {ι : Type} {l : Filter ι}
    {u : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hu : Tendsto u l (𝓝 μ))
    {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ x, f x ∂u i) l (𝓝 (∫ x, f x ∂μ)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hu (.mkOfCompact ⟨f, hf⟩)

lemma cost_small (hf : S.FiniteTheory)
    {t : ℝ} (hz : t ∈ S.vf.times z) (hW : W (K.emb (S.vf.flow t z)) = 0) :
    Tendsto (fun h => cost S z W h t) small (𝓝 0) := by
  let μ : ProbabilityMeasure _ := ⟨Measure.dirac z, inferInstance⟩
  let ψ h := Ensemble.pure (coherent z h) (norm_coherent ..)
  have hi : Initial small id ψ μ := ⟨tendsto_id, Packet.coherent_limit _⟩
  have hg : ∀ᵐ x ∂μ.toMeasure, x ∈ S.good t :=
    by rw [ProbabilityMeasure.coe_mk, ae_dirac_eq]; exact Or.inl hz
  have ht := integral_limit (hf.tendsto hi hg tendsto_const_nhds).1
    (f := fun x => W x ^ 2) (W.continuous.pow _)
  rw [S.classical_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk,
    Measure.map_dirac, integral_dirac, S.F_of_mem hz, hW,
    zero_pow two_ne_zero] at ht
  refine ht.congr (fun h => ?_)
  dsimp only [ψ, System.joint, id_eq, cost]
  rw [S.evolve_pure, ← cost_B]

def mass (S : System E) (z : E × E) (W : C(K E, ℝ)) (r h : ℝ) :=
  ∫ t in Ioo 0 r, (sine 0 r t) ^ 2 * cost S z W h t

lemma zero_limit : Tendsto (fun h => h) small (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma pos : ∀ᶠ h in small, 0 < h := self_mem_nhdsWithin

variable (hw : ∀ h, 0 < h → WellPosed S.pot h) (hf : S.FiniteTheory)
    (hz : ∀ t ∈ Ioo 0 r, t ∈ S.vf.times z)
    (hW : ∀ t ∈ Ioo 0 r, W (K.emb (S.vf.flow t z)) = 0)
include hw hf hz hW

lemma mass_small : Tendsto (mass S z W r) small (𝓝 0) := by
  unfold mass
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioo 0 r)) (G := ℝ)]
  have hs := (sine_continuous 0 r).pow 2
  have hi : IntegrableOn (fun t => sine 0 r t ^ 2 * ‖W‖ ^ 2) (Ioo 0 r) :=
    (hs.mul (continuous_const (y := ‖W‖ ^ 2))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (sine 0 r t) ^ 2 * ‖W‖ ^ 2)
    (pos.mono fun h hh => ?_) (.of_forall fun h => .of_forall fun t => ?_)
    hi ?_
  · have hc := (hw _ hh).isEvolution.continuous (coherent z h)
    exact (hs.mul (((B W h).continuous.comp hc).norm.pow 2)).aestronglyMeasurable
  · rw [cost, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_B _ _ _ ((LinearIsometryEquiv.norm_map _ _).trans (norm_coherent ..))) _) (sq_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [mul_zero] using
      (cost_small hf (hz _ ht) (hW _ ht)).const_mul ((sine 0 r t) ^ 2)

/-- The averaging construction gives quasimodes optimized at scale r,
while forcing phase concentration in the penalty sense. -/
theorem exists_mode (hr : 0 < r) :
    ∃ m : Mode S (π / r),
      Tendsto (fun h => ∫ z, W z ^ 2 ∂K.push (m.μ h)) small (𝓝 0) := by
  let d h := √(|mass S z W r h| + h)
  have hd : Tendsto d small (𝓝 0) := by
    simpa only [abs_zero, add_zero, Real.sqrt_zero] using
      ((mass_small hw hf hz hW).abs.add zero_limit).sqrt
  let q h := (π / r) ^ 2 + d h
  have hq : Tendsto q small (𝓝 ((π / r) ^ 2)) := by simpa using hd.const_add ((π / r) ^ 2)
  have hex (h : ℝ) : ∃ x y : Wave E, ∃ c : ℝ, ‖x‖ = 1 ∧ (0 < h →
      graph S.pot h x y ∧ ‖y - (c:ℂ) • x‖ ≤ √(q h) * h ∧ ‖B W h x‖ ^ 2 ≤ d h * q h) := by
    by_cases hh : 0 < h
    · have hd' : 0 < d h := by unfold d; positivity
      obtain ⟨x, y, c, hn, hs⟩ := normalized hr hh (hw h hh).selfAdjoint
        (hw h hh).isEvolution _ (norm_coherent z h) (B W h) hd'
        (show mass S z W r h < _ by
          unfold d
          rw [Real.sq_sqrt (by positivity)]
          exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ hh))
      exact ⟨x, y, c, hn, fun _ => hs⟩
    · exact ⟨_, 0, 0, norm_coherent z h, fun hh' => (hh hh').elim⟩
  choose x y c hn hs using hex
  refine ⟨⟨x, hn, y, fun hh => (hs _ hh).1, c, fun h => √(q h),
    fun hh => (hs _ hh).2.1, ?_⟩, ?_⟩
  · simpa only [Real.sqrt_sq (show 0 ≤ π / r by positivity)] using hq.sqrt
  · have ht := hd.mul hq
    rw [zero_mul] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) (pos.mono fun h hh => ?_)
    dsimp only [Mode.μ, Mode.ψ]
    rw [← cost_B]
    exact (hs _ hh).2.2

omit hw hf hz hW

/-! ### Identifying energy -/

def quant (h : ℝ) (f : C(K E, ℝ)) := (T h).adjoint ∘L smbl 1 f

namespace Mode

variable (m : Mode S k) {ν : ProbabilityMeasure (E × E)}

lemma u_norm (h : ℝ) (f : C(K E, ℝ)) (u : Wave (E × E) →L[ℂ] Wave E) :
    ‖u (T h (m.x h))‖ ≤ ‖u - quant h f‖ + ‖f‖ := by
  apply (u.le_opNorm _).trans
  rw [norm_T, m.norm, mul_one]
  have hT : ‖T (E := E) h‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun _ => by rw [norm_T, one_mul])
  refine (norm_le_norm_sub_add u (quant h f)).trans (add_le_add le_rfl ?_)
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul hT (smbl_norm ..) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

def eval (h : ℝ) (u : Wave (E × E) →L[ℂ] Wave E) : ℝ :=
  (⟪m.x h, u (T h (m.x h))⟫_ℂ).re

lemma eval_quant (h : ℝ) (f : C(K E, ℝ)) :
    m.eval h (quant h f) = ∫ z, f (K.emb z) ∂m.μ h := by
  rw [eval, quant, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    μ, ψ, husimi, packetLaw_pure, smbl,
    ← integral_sqLaw_eq_inner (smbl_mem 1 f), integral_complex_ofReal]
  simp only [T, scale_one, Complex.ofReal_re]

lemma eval_limit (hm : Tendsto m.μ small (𝓝 ν))
    (f : C(K E, ℝ)) (u : ℝ → Wave (E × E) →L[ℂ] Wave E)
    (hu : Tendsto (fun h => u h - quant h f) small (𝓝 0)) :
    Tendsto (fun h => m.eval h (u h)) small (𝓝 (∫ z, f (K.emb z) ∂ν)) := by
  have ht : Tendsto (fun h => m.eval h (quant h f)) small (𝓝 (∫ z, f (K.emb z) ∂ν)) := by
    simp_rw [eval_quant]
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
      ((BoundedContinuousFunction.mkOfCompact f).compContinuous ⟨_, K.continuous_emb⟩)
  refine ht.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun h => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hu))
  rw [dist_comm, Real.dist_eq, eval, eval, ← Complex.sub_re, ← inner_sub_right,
    ← sub_apply]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans ?_)
  rw [m.norm, one_mul]
  exact (ContinuousLinearMap.le_opNorm ..).trans (by rw [norm_T, m.norm, mul_one])

include hw

lemma dual {f : C(K E, ℝ)} {u g : ℝ → Wave (E × E) →L[ℂ] Wave E}
    (hu : Tendsto (fun h => u h - quant h f) small (𝓝 0))
    (hg : ∀ᶠ h in small, ∀ v, Hamilton.graph S.pot h (u h v) (g h v)) :
    Tendsto (fun h => dist (m.eval h (g h)) (m.c h * m.eval h (u h))) small (𝓝 0) := by
  have ht := (m.tendsto_bound.mul zero_limit).mul (hu.norm.add_const ‖f‖)
  rw [mul_zero, zero_mul] at ht
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [hg, pos] with h heg hh
  have e := ((hw h hh).selfAdjoint.iff_adjoint ..).mp (heg (T h (m.x h))) _ _ (m.graph hh)
  have hc (z : ℂ) : m.c h * z.re = (conj (m.c h : ℂ) * z).re := by simp
  rw [Real.dist_eq, eval, eval, ← e, hc, ← Complex.sub_re, ← inner_smul_left,
    ← inner_sub_left]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul (m.resid hh) (m.u_norm ..) (norm_nonneg _)
      ((norm_nonneg _).trans (m.resid hh))))

lemma c_limit (hm : Tendsto m.μ small (𝓝 ν))
    (e : ℝ) (he : ∀ᵐ z ∂ν.toMeasure, z ∈ S.omega ∧ ‖z.2‖ ^ 2 / 2 - S.pot z.1 = e) :
    Tendsto m.c small (𝓝 e) := by
  have hs : ∀ᵐ z ∂ν.toMeasure, z ∈ ν.toMeasure.support := Measure.support_mem_ae
  obtain ⟨⟨x, p⟩, ⟨hx, -⟩, hp⟩ := (he.and hs).exists
  obtain ⟨L⟩ := exists_lift (show x ∈ S.reg from hx) zero_limit
    (Packet.suitable_gaussian E tendsto_id (.of_forall fun _ => ⟨le_rfl, le_rfl⟩))
    (Or.inl ⟨rfl, rfl⟩)
  have hd : (∫ z, L.D (K.emb z) ∂ν) ≠ 0 := by
    intro hn
    have hc : Continuous (fun z => L.D (K.emb z)) := L.D.continuous.comp K.continuous_emb
    have he' := (integral_eq_zero_iff_of_nonneg_ae (f := fun z => L.D (K.emb z))
      (.of_forall fun z => L.D_nonneg z.1 z.2)
      (.of_bound hc.aestronglyMeasurable _ (.of_forall fun _ => L.D.norm_coe_le_norm _))).mp hn
    have hz : L.D (K.emb (x, p)) = 0 := Measure.support_subset_of_isClosed
      (isClosed_eq hc continuous_const) he' hp
    rw [L.D_at] at hz
    exact (show 0 < weight p by unfold weight; positivity).ne' hz
  have hn : ∫ z, L.N (K.emb z) ∂ν = e * ∫ z, L.D (K.emb z) ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with ⟨x', p'⟩ h
    rw [L.N_eq, ← h.2]
  have ht := (m.eval_limit hm L.N _ L.approxN).congr_dist
    (m.dual hw (f := L.D) L.approxD L.graph)
  rw [hn] at ht
  have ht' := m.eval_limit hm L.D _ L.approxD
  have hl := ht.div ht' hd
  rw [mul_div_cancel_right₀ _ hd] at hl
  exact hl.congr' ((ht'.eventually_ne hd).mono fun _ hn' => mul_div_cancel_right₀ _ hn')

/-- For quasimodes, convergence to a regular phase law supported
on one energy forces convergence of mean measured energy. -/
theorem mean (hm : Tendsto m.μ small (𝓝 ν)) (e : ℝ)
    (he : ∀ᵐ z ∂ν.toMeasure, z ∈ S.omega ∧ ‖z.2‖ ^ 2 / 2 - S.pot z.1 = e) :
    Tendsto (fun h => ∫ x, x ∂law S h (m.ψ h)) small (𝓝 e) := by
  have ht := m.tendsto_bound.mul zero_limit
  rw [mul_zero] at ht
  refine (m.c_limit hw hm e he).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (pos.mono fun h hh => ?_) ht)
  rw [dist_comm, Real.dist_eq]
  exact (spread_pure (hw _ hh) hh (m.norm h) (m.graph hh) (m.c h)).2.2.trans (m.resid hh)

theorem scaled_le (hh : 0 < h) :
    scaled S h (m.ψ h) ≤ ENNReal.ofReal (m.bound h) :=
  (spread_pure (hw _ hh) hh (m.norm h) (m.graph hh) (m.c h)).2.1.trans
    (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hh).mpr (m.resid hh)))

end Mode

/-! ### Extracting laws -/

lemma uncompact {u : ℕ → ProbabilityMeasure (E × E)} {ν : ProbabilityMeasure (E × E)}
    (ht : Tendsto (fun n => K.push (u n)) atTop (𝓝 (K.push ν))) : Tendsto u atTop (𝓝 ν) := by
  refine tendsto_of_forall_isOpen_le_liminf' (fun G hG => ?_)
  have ho := K.isOpenEmbedding_emb.isOpenMap G hG
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho
  simpa only [K.push, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply K.continuous_emb.measurable ho.measurableSet,
    preimage_image_eq _ K.isOpenEmbedding_emb.injective] using h

lemma extract {Γ : Set (E × E)} (hc : IsCompact Γ)
    (hW : ∀ x, W x = 0 ↔ x ∈ K.emb '' Γ) {u : ℕ → ProbabilityMeasure (E × E)}
    (hu : Tendsto (fun n => ∫ z, W z ^ 2 ∂K.push (u n)) atTop (𝓝 0)) :
    ∃ ν : ProbabilityMeasure (E × E), (∀ᵐ z ∂ν.toMeasure, z ∈ Γ) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨ρ, φ, hm, ht⟩ := CompactSpace.tendsto_subseq (fun n => K.push (u n))
  have hi : Continuous (fun z => W z ^ 2) := W.continuous.pow _
  have h := tendsto_nhds_unique (integral_limit ht hi) (hu.comp hm.tendsto_atTop)
  have hs : ∀ᵐ z ∂ρ.toMeasure, z ∈ K.emb '' Γ :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h).mono
      fun z hz => (hW z).mp (sq_eq_zero_iff.mp hz)
  let f := Function.extend K.emb id (fun _ => (0 : E × E))
  have hf : Measurable f :=
    K.isOpenEmbedding_emb.measurableEmbedding.measurable_extend measurable_id measurable_const
  have he z : f (K.emb z) = z := K.isOpenEmbedding_emb.injective.extend_apply ..
  let ν := ρ.map f
  have hp : K.push ν = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [K.push, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map K.continuous_emb.measurable hf]
    refine Eq.trans (Measure.map_congr ?_) Measure.map_id
    filter_upwards [hs] with x hx
    obtain ⟨z, -, rfl⟩ := hx
    rw [Function.comp_apply, he, id_eq]
  refine ⟨ν, ?_, φ, hm, uncompact (by rw [hp]; exact ht)⟩
  refine (ae_map_iff hf.aemeasurable hc.measurableSet).mpr ?_
  filter_upwards [hs] with x hx
  obtain ⟨z, hz, rfl⟩ := hx
  rwa [he]

lemma penalty {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {s : Set X} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ W : C(X, ℝ), ∀ x, W x = 0 ↔ x ∈ s := by
  let := TopologicalSpace.metrizableSpaceMetric X
  exact ⟨⟨_, Metric.continuous_infDist_pt s⟩, fun _ => (hs.mem_iff_infDist_zero hne).symm⟩

/-! ### Arc law -/

def path (S : System E) (z : E × E) (t : ℝ) := S.vf.flow t z

lemma path_meas (S : System E) (z : E × E) : Measurable (path S z) :=
  S.vf.measurable_flow.comp (measurable_id.prodMk measurable_const)

omit [MeasurableSpace E] [BorelSpace E] in
lemma path_cont {t : ℝ} (ht : t ∈ S.vf.times z) : ContinuousAt (path S z) t :=
  (S.vf.hasDerivAt_flow ht).continuousAt

def arc (S : System E) (z : E × E) (hr : 0 < r) : ProbabilityMeasure (E × E) :=
  let μ : ProbabilityMeasure ℝ := ⟨profile 0 r, profile_probability 0 hr⟩
  μ.map (path S z)

omit [BorelSpace E] in
lemma arc_eq (S : System E) (z : E × E) (hr : 0 < r) :
    (arc S z hr).toMeasure = (profile 0 r).map (path S z) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma explosion_shift (he : z ∈ S.explosion .future) {t : ℝ} (ht : t ∈ S.vf.times z) :
    path S z t ∈ S.explosion .future := by
  refine ⟨S.vf.flow_mem ht, mt (S.vf.life_flow_eq_top _ ht).mp he.2.1, ?_⟩
  have ht' : Tendsto (· + t) (S.vf.endFilter .future (S.vf.flow t z))
      (S.vf.endFilter .future z) := (S.vf.map_endFilter .future ht).le
  refine (he.2.2.comp ht').congr' ?_
  filter_upwards [S.vf.eventually_time_mem_times .future (S.vf.flow_mem ht)] with s hs
  change ‖(S.vf.flow (s + t) z).1‖ = ‖(S.vf.flow s (S.vf.flow t z)).1‖
  rw [(S.vf.flow_add_pair ht (show s ∈ _ from hs.2)).2]

variable {a : ℝ}

include hw hf in
/-- Width and equality on a compact arc identify both the spread and the law. -/
lemma identify (m : Mode S (π / r))
    (hr : 0 < r) (ha : 0 ≤ a) (he : z ∈ S.explosion .future)
    (ht : (S.vf.life .future z).toReal = a + r)
    (hp : ∀ t ∈ Icc 0 r, t ∈ S.vf.times z)
    {h : ℕ → ℝ} (hh : Tendsto h atTop small)
    {ν : ProbabilityMeasure (E × E)} (hv : Tendsto (m.μ ∘ h) atTop (𝓝 ν))
    (hs : ∀ᵐ y ∂ν.toMeasure, y ∈ path S z '' Icc 0 r) :
    ν = arc S z hr ∧ Tendsto (fun i => scaled S (h i) (m.ψ (h i))) atTop
      (𝓝 (ENNReal.ofReal (π / r))) := by
  have hx : explosive S ν := hs.mono (by rintro _ ⟨t, h, rfl⟩; exact explosion_shift he (hp t h))
  have hl t (h : t ∈ Icc 0 r) :
      (S.vf.life .future (path S z t)).toReal = a + r - t := by
    rw [path, S.vf.toReal_life_flow he.2.1 (hp t h), ht]
    rfl
  have hs' : ∀ᵐ y ∂ν.toMeasure, (S.vf.life .future y).toReal ∈ Icc a (a + r) := by
    refine hs.mono ?_
    rintro _ ⟨t, h, rfl⟩
    rw [hl _ h]
    exact ⟨by est [h.2], sub_le_self _ h.1⟩
  have hi : Initial atTop h (m.ψ ∘ h) ν := ⟨hh, hv⟩
  obtain ⟨hlo, heq⟩ := (limit hw hf hi).width hx ha hr hs'
  have hup : limsup (fun i => scaled S (h i) (m.ψ (h i))) atTop ≤ ENNReal.ofReal (π / r) :=
    le_trans (limsup_le_limsup (v := fun i => ENNReal.ofReal (m.bound (h i)))
      ((hh.eventually pos).mono fun _ hp => m.scaled_le hw hp))
      (ENNReal.tendsto_ofReal (m.tendsto_bound.comp hh)).limsup_eq.le
  unfold D at hlo
  have hlim := tendsto_of_le_liminf_of_limsup_le hlo hup
  refine ⟨ProbabilityMeasure.toMeasure_injective ?_, hlim⟩
  rw [arc_eq, ← profile_reflect a hr, ← heq hlim.liminf_eq, hx.finitePart_eq,
    Measure.map_map (path_meas S z) (measurable_const_sub _),
    Measure.map_map ((path_meas S z).comp (measurable_const_sub _))
      (ENNReal.measurable_toReal.comp (S.vf.measurable_life _))]
  refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
  filter_upwards [hs] with y hy
  obtain ⟨t, h, rfl⟩ := hy
  simp [hl _ h]

def observed (S : System E) (h : ℝ) (ψ : State E) :=
  ((husimi h ψ, scaled S h ψ), ∫ x : ℝ, x ∂law S h ψ)

def target (S : System E) (z : E × E) (hr : 0 < r) :=
  ((arc S z hr, ENNReal.ofReal (π / r)), ‖z.2‖ ^ 2 / 2 - S.pot z.1)

include hw hf in
lemma compact_attain (hr : 0 < r) (ha : 0 < a) (he : z ∈ S.explosion .future)
    (ht : (S.vf.life .future z).toReal = a + r) :
    ∃ ψ, PureDomain S ψ ∧ Tendsto (fun h => observed S h (ψ h)) small (𝓝 (target S z hr)) := by
  have hp t (hs : t ∈ Icc 0 r) : t ∈ S.vf.times z :=
    (S.vf.time_mem_times_of_finite he.2.1 hs.1).mpr (by rw [ht]; est [ha, hs.2])
  have hc := isCompact_Icc.image_of_continuousOn
    (fun t hs => (path_cont (hp t hs)).continuousWithinAt)
  obtain ⟨W, hW⟩ := penalty (hc.image K.continuous_emb).isClosed
    (((nonempty_Icc.mpr hr.le).image _).image _)
  obtain ⟨m, hm⟩ := exists_mode (W := W) hw hf
    (fun _ hs => hp _ (Ioo_subset_Icc_self hs))
    (fun t hs => (hW _).mpr ⟨_, ⟨t, Ioo_subset_Icc_self hs, rfl⟩, rfl⟩) hr
  have hu : Tendsto (fun h => (m.μ h, scaled S h (m.ψ h))) small
      (𝓝 (arc S z hr, ENNReal.ofReal (π / r))) := by
    refine tendsto_of_subseq_tendsto fun h hh => ?_
    obtain ⟨ν, hs, φ, hφ, hv⟩ := extract (u := m.μ ∘ h) hc hW (hm.comp hh)
    obtain ⟨rfl, hi⟩ := identify hw hf m hr ha.le he ht hp (hh.comp hφ.tendsto_atTop) hv hs
    exact ⟨φ, hv.prodMk_nhds hi⟩
  refine ⟨m.ψ, fun h => ⟨_, m.norm _, rfl, fun hh => ⟨_, m.graph hh⟩⟩,
    hu.prodMk_nhds (m.mean hw (ν := arc S z hr) (hu.fst_nhds :) _ ?_)⟩
  have hs : ∀ᵐ y ∂(arc S z hr).toMeasure, y ∈ path S z '' Icc 0 r := by
    rw [arc_eq]
    refine (ae_map_iff (path_meas S z).aemeasurable hc.measurableSet).mpr ?_
    filter_upwards [profile_ae 0 r] with t hs
    rw [zero_add] at hs
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  refine hs.mono ?_
  rintro _ ⟨t, hs, rfl⟩
  exact ⟨S.vf.flow_mem (hp _ hs), S.energy_flow (hp _ hs)⟩

/-! ### Use the full interval -/

lemma tendsto_arc {L : ℝ} (hL : 0 < L) (hp : ∀ t ∈ Ioo 0 L, t ∈ S.vf.times z)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun n => arc S z (hb n)) atTop (𝓝 (arc S z hL)) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have he {r : ℝ} (hr : 0 < r) :
      ∫ x, f x ∂arc S z hr = ∫ t, f (path S z (r * t)) ∂profile 0 1 := by
    rw [arc_eq, integral_map (path_meas S z).aemeasurable f.continuous.aestronglyMeasurable]
    exact profile_scale hr (fun t => f (path S z t))
  simp_rw [he]
  have := profile_probability 0 one_pos
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp
      ((path_meas S z).comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (integrable_const _) (fun _ => .of_forall fun _ => f.norm_coe_le_norm _) ?_
  filter_upwards [profile_ae 0 1] with t hs
  rw [zero_add] at hs
  have hmem : L * t ∈ Ioo 0 L := ⟨mul_pos hL hs.1, by est [hL, hs.2]⟩
  exact (f.continuous.tendsto _).comp ((path_cont (hp _ hmem)).tendsto.comp (ht.mul_const t))

include hw hf

/-- Lifetime–energy theory, assembled given propagation. -/
public theorem theory_of : Theory S where
  law_spec hh := law_spec (hw _ hh)
  trace h ψ t _ e := trace S h ψ t e
  pure_moment hψ h hh := by
    obtain ⟨x, hx, e, hy⟩ := hψ h
    obtain ⟨y, hy'⟩ := hy hh
    rw [e]
    exact (spread_pure (hw _ hh) hh hx hy' 0).1
  safe_of hok := hok.mono (fun z hz => by
    refine ⟨hz.1, or_iff_not_imp_left.mpr fun ht => ?_⟩
    exact (S.dichotomy _ hz.1 ht).resolve_right hz.2)
  limits hi := limit hw hf hi
  attain {a L} ha hL z he ht := by
    obtain ⟨b, -, hb, hlim⟩ := exists_seq_strictMono_tendsto' hL
    choose ψ hψ htarget using fun n => compact_attain hw hf (hb n).1
      (a := a + L - b n) (by est [ha, (hb n).2]) he (by rwa [sub_add_cancel])
    have hp t (hs : t ∈ Ioo 0 L) : t ∈ S.vf.times z :=
      (S.vf.time_mem_times_of_finite he.2.1 hs.1.le).mpr (by rw [ht]; est [hs.2, ha])
    have hu : Tendsto (fun n => target S z (hb n).1) atTop (𝓝 (target S z hL)) :=
      ((tendsto_arc hL hp (fun n => (hb n).1) hlim).prodMk_nhds
        (ENNReal.tendsto_ofReal (tendsto_const_nhds.div hlim hL.ne'))).prodMk_nhds
          tendsto_const_nhds
    obtain ⟨j, -, hj⟩ := diagonal_tendsto tendsto_id _ htarget hu
    have he' : ∀ᵐ y ∂(arc S z hL).toMeasure,
        y ∈ S.explosion .future ∧ (S.vf.life .future y).toReal ∈ Icc a (a + L) := by
      rw [arc_eq]
      have hm := (S.vf.measurable_life .future).ennreal_toReal
      refine (ae_map_iff (path_meas S z).aemeasurable
        ((S.measurableSet_explosion _).inter (hm measurableSet_Icc))).mpr ?_
      filter_upwards [profile_ae 0 L] with t ht'
      rw [zero_add] at ht'
      have ht'' := hp t ht'
      refine ⟨explosion_shift he ht'', ?_⟩
      change (S.vf.life .future (path S z t)).toReal ∈ Icc a (a + L)
      rw [path, S.vf.toReal_life_flow he.2.1 ht'', ht]
      change a + L - t ∈ Icc a (a + L)
      exact ⟨by est [ht'.2], sub_le_self _ ht'.1.le⟩
    exact ⟨fun h => ψ (j h) h, arc S z hL, fun h => hψ (j h) h,
      ⟨tendsto_id, (hj.fst_nhds.fst_nhds :)⟩, he'.mono (fun _ => And.left),
      he'.mono (fun _ => And.right), rfl,
      (hj.fst_nhds.snd_nhds :), (hj.snd_nhds :)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral
