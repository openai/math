module

public import OAI.NumberTheory.Langlands.PureSignal
public import OAI.NumberTheory.Langlands.ExactWaves
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveSeed
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.TimeMode.SmallProjection

/-!
# Construction and energy of exact waves

Exact spectral value and convergence of truncations.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Real ENNReal
open _root_.MeasureTheory TimeGroup Filter Topology
open scoped NNReal Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {M : UDual G → Measure ℝ} {p : TimeMode G}

private lemma atom_sum (μ : Measure ℝ) (h : μ.support.Countable) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂μ = ∑' t, f t * μ {t} := by
  have e := lintegral_countable (μ := μ) f h
  rw [Measure.restrict_eq_self_of_ae_mem (s := μ.support) (μ := μ) Measure.support_mem_ae] at e
  rw [e]
  refine tsum_subtype_eq_of_support_subset (s := μ.support) (f := fun t => f t * μ {t})
    (fun t ht => ?_)
  obtain ⟨_, rfl, h⟩ := Measure.nonempty_inter_support_of_pos
    (pos_iff_ne_zero.mpr (right_ne_zero_of_mul ht))
  exact h

/-- Expansion by predicted multiplicities. -/
theorem WaveSpectrum.energy (h : WaveSpectrum M) (F : TimeGroup G → ℂ) :
    spectralEnergy M F =
      ∑' p : TimeMode G, ENNReal.ofReal (p.predicted M / 2 * ‖atMode F p‖ ^ 2) := by
  unfold spectralEnergy
  rw [← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ ENNReal.tsum_prod'.symm
  apply tsum_congr
  intro ρ
  have := h.locallyFinite ρ
  rw [atom_sum _ (h.countable ρ), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro t
  rw [hsSq_eq_sq_norm, show M ρ {t} = ENNReal.ofReal ((M ρ).real {t}) from
    (ENNReal.ofReal_toReal measure_singleton_lt_top.ne).symm,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [TimeMode.predicted, atMode, TimeMode.dim]
  ring

variable {P : LProfile G}

theorem PureWave.energy (h : PureWave M p P) (hs : WaveSpectrum M) :
    spectralEnergy M P.csig =
      ENNReal.ofReal (p.cost M * (‖P.coord p‖ ^ 2 / p.dim)) := by
  classical
  let f (r : TimeMode G) := r.predicted M / 2 * ‖atMode P.csig r‖ ^ 2
  have nn (r) : 0 ≤ f r := mul_nonneg (by have := r.predicted_nonneg M; positivity) (sq_nonneg _)
  have hd : f p.dual = f p := by
    unfold f
    rw [hs.predicted_dual, ← norm_atMode_conj p P.integrable_csig, P.csig_conj]
  rw [hs.energy, tsum_eq_sum (s := {p, p.dual})]
  · change ∑ r ∈ _, ENNReal.ofReal (f r) = _
    have e : p.cost M * (‖P.coord p‖ ^ 2 / p.dim) = p.orbitCard * f p := by
      unfold f
      rw [atMode_csig, norm_star, TimeMode.cost]
      have := p.dim_pos_real
      field_simp
    rw [e, TimeMode.orbitCard]
    split
    next hc =>
      rw [p.selfDual_iff.mp hc]
      simp
    next hc =>
      have hp : p ≠ p.dual := Ne.symm (mt p.selfDual_iff.mpr hc)
      rw [Finset.sum_insert (by simpa), Finset.sum_singleton, hd,
        ← ENNReal.ofReal_add (nn p) (nn p)]
      simp [two_mul]
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rcases (r.predicted_nonneg M).eq_or_lt with hc | hc
    · simp [← hc]
    · simp [h.csig.vanishes r hr.1 hr.2 (mul_pos r.weight_pos hc)]

theorem PureWave.hasEnergy (h : PureWave M p P) (hs : WaveSpectrum M) :
    P.HasEnergy M (ENNReal.ofReal (p.cost M * (‖P.coord p‖ ^ 2 / p.dim))) := by
  have eqn (T) : (fun z => ((P.trunc T).signal z : ℂ)) = clip 0 T P.csig := by
    funext z
    rw [P.signal_trunc, Set.indicator_apply, clip, sub_zero]
    simp [LProfile.csig, apply_ite (Complex.ofReal)]
  rw [← h.energy hs]
  constructor
  · intro T
    rw [eqn]
    exact h.csig.clip.clip_energy_lt_top hs.decay _ _
  · simp_rw [eqn]
    exact h.csig.clip.tendsto_energy hs.decay _

/-!
## Construction

Pick a window with zero samples at all nonresonant frequencies needed
for a given mode. Modulate and multiply by matrix coefficients. For
a real-algebra value, take the real part (adjusting by orbit size).
For positivity add a slower strictly positive wave at the trivial mode,
chosen to vanish also at the target nontrivial mode.
-/

namespace WaveSpectrum

open Analysis.Langlands

open Real TimeMode
open scoped ComplexConjugate

variable (hs : WaveSpectrum M)
include hs

private lemma filtered {a : ℝ} (ha : 1 < a)
    (p q : TimeMode G) (A : p.Mat) :
    ∃ w, IsWindow a w ∧ PureSignal M p (seed p A w) ∧ atMode (seed p A w) p = A ∧
      ∀ r, r ≠ p → r = q ∨ 0 < r.cost M → atMode (seed p A w) r = 0 := by
  let T := (M p.1).support
  have : Countable T := (hs.countable _).to_subtype
  let s : T ⊕ Unit → ℝ := Sum.elim (fun t => t.val - p.2) (fun _ => q.2 - p.2)
  obtain ⟨w, hw, hz⟩ := exists_window (zero_lt_one.trans ha) s
    (Summable.sum _ (hs.summable p.1 p.2) (hasSum_fintype _).summable)
  have vanish (r : TimeMode G) (hr : r ≠ p) (hr' : r = q ∨ 0 < r.cost M) :
      atMode (seed p A w) r = 0 := by
    by_cases h : r.1 = p.1
    swap
    · exact sample_seed_ne p A hw.integrable h r.2
    have ne : r.2 - p.2 ≠ 0 := sub_ne_zero.mpr fun e => hr (TimeMode.ext h e)
    have ft : angFT (fun x => (w x : ℂ)) (r.2 - p.2) = 0 := by
      rcases hr' with rfl | hc
      · exact hz (.inr ()) ne
      · have ht : r.2 ∈ (M p.1).support := h ▸ (hs.costly r).mpr hc
        exact hz (.inl ⟨r.2, ht⟩) ne
    rw [atMode, sample_seed _ _ hw.integrable, ft, zero_smul]
  refine ⟨w, hw, {
    continuous := continuous_seed p A hw.continuous
    clip := clipBounds_seed p A (by linarith) hw
    vanishes := fun r hr _ hc => vanish _ hr (.inr hc)
    fast := ?_ }, sample_seed_eq _ _ hw, vanish⟩
  obtain ⟨C, hC⟩ := hw.upper
  have hC0 : 0 < C := by simpa using (hw.pos 0).trans_le (hC 0)
  refine ⟨a, ha, C * (‖p.1.poly A‖ + 1), by positivity, fun z => ?_⟩
  apply (norm_seed p A z).trans
  rw [mul_right_comm, abs_of_pos (hw.pos _)]
  exact mul_le_mul (hC _) (by linarith) (norm_nonneg _) (by positivity)

/-- Complex selector; also avoids one extra mode q, whether or not in the support. -/
theorem complex_selector (p q : TimeMode G) (A : p.Mat) :
    ∃ F, PureSignal M p F ∧ atMode F p = A ∧
      ∀ r, r ≠ p → r = q ∨ 0 < r.cost M → atMode F r = 0 := by
  obtain ⟨w, _, h⟩ := filtered hs (by norm_num : (1 : ℝ) < 2) p q A
  exact ⟨_, h⟩

private lemma conjugate_selector (p : TimeMode G) (A : p.Mat) :
    ∃ F, PureSignal M p F ∧ atMode F p = A ∧
      (¬ p.SelfDual → atMode (fun z => conj (F z)) p = 0) := by
  obtain ⟨F, h, hA, hz⟩ := hs.complex_selector p p.dual A
  refine ⟨F, h, hA, fun hp => norm_eq_zero.mp ?_⟩
  rw [norm_atMode_conj _ h.int, hz _ (mt p.selfDual_iff.mpr hp) (.inl rfl), norm_zero]

private lemma symmetrize (p : TimeMode G) (A : p.Mat) (hA : A ∈ p.alg) :
    ∃ F, PureSignal M p F ∧ atMode F p = A ∧ ∀ z, (F z).im = 0 := by
  classical
  let c : ℝ := if p.SelfDual then 2⁻¹ else 1
  obtain ⟨F, h, hF, hz⟩ := conjugate_selector hs p (c • A)
  refine ⟨_, h.add (h.conjugate hs), ?_, by simp⟩
  rw [atMode_add _ h.int (integrable_conjugate h.int), hF]
  by_cases hp : p.SelfDual
  · have hc := conjPair_atMode p p h.int
    rw [hF] at hc
    have e := URep.ConjPair.right_unique hp.conj_char hc
      ((conjPair_self hA).ofReal_smul c)
    rw [e, ← add_smul, show c + c = 1 by norm_num [c, hp], one_smul]
  · rw [hz hp]
    simp [c, hp]

private lemma baseline {a : ℝ} (ha : 1 < a) (p : TimeMode G) :
    ∃ N, PureWave M p N ∧
      atMode N.csig (triv G) = 1 ∧
      (p ≠ triv G → atMode N.csig p = 0) ∧
      (∀ z, 0 < N z) ∧
      ∃ c > 0, ∀ z, c * exp (-a * |z.1.toAdd|) ≤ N.signal z := by
  obtain ⟨w, hw, h, he, hv⟩ := filtered hs ha (triv G) p 1
  have eqn (z) : seed (triv G) 1 w z = w z.1.toAdd := by
    rw [seed, UDual.poly_one_apply]
    simp
  obtain ⟨N, hN, hF⟩ := h.exists_profile fun z => by
    rw [eqn, Complex.norm_real, Real.norm_of_nonneg (hw.pos _).le]
  have hw' (z) : N.signal z = w z.1.toAdd :=
    Complex.ofReal_injective ((congrFun hF z).trans (eqn z))
  refine ⟨N, {hN.csig with vanishes := ?_}, by rwa [hF],
    fun hp => by rw [hF, hv p hp (.inl rfl)],
    fun z => ?_, _, hw.pos 0, fun z => ?_⟩
  · intro r _ _ hc
    have hr : r ≠ triv G := by rintro rfl; rw [hs.gap] at hc; exact lt_irrefl _ hc
    rw [hF]
    exact hv r hr (.inr hc)
  · exact pos_of_mul_pos_right
      (show 0 < N.signal z by rw [hw']; exact hw.pos _) (sqrt_nonneg _)
  · rw [hw', mul_comm]
    simpa using hw.lip 0 z.1.toAdd

theorem selector (p : TimeMode G) (hp : p ≠ triv G) (A : p.Mat) (hA : A ∈ p.alg) :
    ∃ P, PureWave M p P ∧ atMode P.csig p = A := by
  obtain ⟨F, h, hA, hr⟩ := symmetrize hs p A hA
  obtain ⟨a, ha, C, hC, hb⟩ := h.fast
  obtain ⟨N, hN, _, hz, _, c, hc, hl⟩ := baseline hs ha p
  let r := C / c
  have hu := hN.csig.smul (r : ℂ)
  have nn (z) : (F + (r : ℂ) • N.csig) z = (‖(F + (r : ℂ) • N.csig) z‖ : ℂ) := by
    have he : - (F z).re ≤ r * N.signal z := calc
      _ ≤ ‖F z‖ := by simpa using Complex.re_le_norm (-F z)
      _ ≤ _ := (hb z).trans (by
        unfold r
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc]
        gcongr
        rw [mul_comm]
        exact hl z)
    have eqn : (F + (r : ℂ) • N.csig) z = (((F z).re + r * N.signal z : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [LProfile.csig, hr]
    rw [eqn, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨P, hP, e⟩ := (h.add hu).exists_profile nn
  exact ⟨P, hP, by rw [e, atMode_add _ h.int hu.int, atMode_smul,
    hz hp, smul_zero, add_zero, hA]⟩

/-- All group-valued selectors, including trivial mode. -/
theorem group_selector (p : TimeMode G) (z : TimeGroup G) :
    ∃ P, PureWave M p P ∧ atMode P.csig p = p.ρ z := by
  by_cases hp : p = triv G
  · subst p
    obtain ⟨N, h, e, _⟩ := baseline hs (by norm_num : (1 : ℝ) < 2) (triv G)
    exact ⟨N, h, by rw [e, ρ_triv]⟩
  · exact hs.selector p hp _ (p.ρ_mem_alg z)

theorem exactWaves (hp : p ≠ triv G) : ExactWaves p (PureWave M p) where
  zero := PureWave.zero ..
  add := PureWave.add
  smul r _ h := h.smul r
  right := PureWave.right
  rev := PureWave.rev
  continuous := PureWave.continuous
  onto {X} hX := by
    obtain ⟨P, h, e⟩ := hs.selector p hp (star X) (star_mem hX)
    rw [atMode_csig] at e
    exact ⟨P, h, star_injective e⟩
  slack {P} h {ε} hε := by
    obtain ⟨a, ha, C, hC, hb⟩ := h.csig.fast
    obtain ⟨b, hb1, hba⟩ := exists_between ha
    obtain ⟨N, hN, _, hz, hn, c, hc, hl⟩ := baseline hs hb1 p
    let d := max N.mass N.moment + 1
    have hdm : N.mass < d := (le_max_left ..).trans_lt (lt_add_one _)
    have hd : 0 < d := N.mass_nonneg.trans_lt hdm
    let r : ℝ≥0 := ⟨ε / d, by positivity⟩
    have hr : 0 < (r : ℝ) := div_pos hε hd
    have tiny (x) (hx : x < d) : (r : ℝ) * x < ε :=
      (mul_lt_mul_of_pos_left hx hr).trans_eq (div_mul_cancel₀ ε hd.ne')
    have ht : Tendsto (fun t => exp ((a - b) * t)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hba))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (ht.eventually
      (eventually_gt_atTop (C / (r * c))))
    refine ⟨r • N, hN.smul r, ?_, ?_, ?_, fun z => mul_pos hr (hn z), T, fun z htz => ?_⟩
    · have e := hz hp
      rw [atMode_csig, star_eq_zero] at e
      rw [LProfile.coord_smul, e, smul_zero]
    · rw [LProfile.mass_smul]; exact tiny _ hdm
    · rw [LProfile.moment_smul]; exact tiny _ ((le_max_right ..).trans_lt (lt_add_one _))
    · rw [← mul_lt_mul_iff_right₀ (sqrt_pos.mpr (scale_pos z))]
      change P.signal z < (r • N).signal z
      rw [LProfile.signal_smul]
      calc
        P.signal z ≤ ‖P.csig z‖ := Complex.re_le_norm (P.csig z)
        _ ≤ _ := hb z
        _ < (r : ℝ) * (c * exp (-b * |z.1.toAdd|)) := by
          rw [← mul_assoc, ← mul_lt_mul_iff_left₀ (exp_pos (a * |z.1.toAdd|)),
            mul_assoc, mul_assoc _ (exp _), ← exp_add, ← exp_add,
            ← add_mul, ← add_mul, neg_add_cancel, zero_mul, exp_zero, mul_one]
          rw [add_comm (-b), ← sub_eq_add_neg]
          exact (div_lt_iff₀' (by positivity)).mp (hT _ htz)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hl z) hr.le

theorem waves : Waves M where
  nullEnergy := by
    obtain ⟨N, h, _, _, hpos, _⟩ := baseline hs (by norm_num : (1 : ℝ) < 2) (triv G)
    exact ⟨N, h.continuous, hpos, by
      simpa only [hs.gap, zero_mul, ENNReal.ofReal_zero] using h.hasEnergy hs⟩
  waves p hc := by
    have hp : p ≠ triv G := by rintro rfl; rw [hs.gap] at hc; exact lt_irrefl _ hc
    exact ⟨_, hs.exactWaves hp, fun _ h => h.hasEnergy hs⟩
  projection p := by
    refine small_projection_of_selector p.dim_pos fun A => ?_
    obtain ⟨F, h, hA, hz⟩ := conjugate_selector hs p A
    exact ⟨_, hA ▸ conjPair_atMode p p h.int, hz⟩

end WaveSpectrum

theorem exactWavesTheory : ExactWavesTheory where
  of_spectrum h := (waveSpectrum h).waves

end OAI.NumberTheory.Langlands.FundamentalCurve
