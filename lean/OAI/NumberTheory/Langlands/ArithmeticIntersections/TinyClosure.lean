module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TinyTheory.TinySpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCutoff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy

/-!
# Positive profile of tiny energy
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Filter
open Real TimeGroup ThetaCutoff
open scoped ContDiff Topology

universe u

namespace TinyAux

open Analysis.Langlands MeasureTheory.Langlands

private def base (d x : ℝ) := d * (exp (-x/2) * thetaB x)
private def v (d T x : ℝ) := exp (-x/2) * cut d T x

private lemma v_eq (d T x : ℝ) : v d T x = χ T x * base d x := by
  unfold v base cut
  ring

private lemma v_smooth (d T : ℝ) : ContDiff ℝ ∞ (v d T) :=
  (contDiff_id.neg.div_const 2).exp.mul (cut_smooth d T)

private lemma v_nonneg {d : ℝ} (hd : 0 < d) (T x : ℝ) : 0 ≤ v d T x := by
  rw [v_eq, base]
  have := thetaB_pos x
  have := nonneg T x
  positivity

private lemma exists_base (R : ℝ) : ∃ d > 0, ∀ x, |x| ≤ R → 1 ≤ base d x := by
  obtain ⟨c, hc, b⟩ := (isCompact_closedBall 0 R).exists_forall_le'
    (f := fun x : ℝ => exp (-x/2) * thetaB x)
    (((continuous_id.neg.div_const 2).rexp.mul thetaB_smooth.continuous).continuousOn)
    (fun x _ => mul_pos (exp_pos _) (thetaB_pos x))
  refine ⟨c⁻¹, by positivity, fun x hx => ?_⟩
  rw [base, le_inv_mul_iff₀ hc, mul_one]
  exact b x (by simpa using hx)

private lemma exists_bound {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T x,
      v d T x ≤ C * exp (-|x|) ∧
      exp x * v d T x ≤ C * exp (-|x|) := by
  obtain ⟨K, hK, b⟩ := thetaB_exp_decay 0 2
  rw [iteratedDeriv_zero] at b
  refine ⟨d*K, by positivity, fun T x => ?_⟩
  rw [v_eq, base]
  have hv : χ T x * (d * (exp (-x/2) * thetaB x)) ≤
      d*K * exp (-x/2 + -2*|x|) := by
    apply (mul_le_of_le_one_left _ (le_one T x)).trans
    · rw [exp_add]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (b x)) (exp_pos _).le) hd.le).trans_eq (by ring)
    · have := thetaB_pos x
      positivity
  have aux : |x| ≥ x ∧ |x| ≥ -x := ⟨le_abs_self _, neg_le_abs _⟩
  constructor
  · apply hv.trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp_of_le (by linarith)) (by positivity)
  · apply (mul_le_mul_of_nonneg_left hv (exp_pos x).le).trans
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp_of_le (by linarith)) (by positivity)

private lemma compact_window (G : Type*) [TopologicalSpace G] [CompactSpace G] (T : ℝ) :
    IsCompact (window G T) := by
  have k : IsCompact {x : Multiplicative ℝ | |x.toAdd| ≤ T} := by
    change IsCompact {x : ℝ | |x| ≤ T}
    simpa [Metric.closedBall] using isCompact_closedBall (0:ℝ) T
  have e : window G T = {x : Multiplicative ℝ | |x.toAdd| ≤ T} ×ˢ (Set.univ : Set G) := by
    ext; simp [window]
  rw [e]
  exact k.prod isCompact_univ

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

omit [SecondCountableTopology G] in
private lemma energy_cut (hs : IsSpectrum S h) (d a : ℝ) :
    ∀ᶠ T in atTop,
      modeEnergy S h (fun z => cut d T z.1.toAdd) ≤ ENNReal.ofReal (exp (-a*T)) := by
  filter_upwards [cut_tiny hs.scalar_one d a, eventually_gt_atTop 0] with T ht hT
  rw [modeEnergy, spectralEnergy_scalar _ (f := fun x => (cut d T x : ℂ)) (cut_integrable d hT).ofReal]
  exact ht

private lemma tiny_aux (hs : IsSpectrum S h) (R : ℝ) :
    ∃ (C : ℝ) (b : TimeGroup G → ℝ), ∀ a : ℝ, ∀ᶠ T : ℝ in atTop,
      ∃ (f : Profile G) (u : ℝ → ℝ),
        ContDiff ℝ ∞ u ∧ (∀ z, f z = u z.1.toAdd) ∧
        (∀ z, f z ≤ C) ∧ f.mass + f.moment ≤ C ∧
        (∀ z ∈ window G R, 1 ≤ f z ∧ f z = b z) ∧ Function.support f ⊆ window G T ∧
        modeEnergy S h f.signal ≤ ENNReal.ofReal (exp (-a*T)) := by
  obtain ⟨d, hd, bd⟩ := exists_base R
  obtain ⟨C, hC, bc⟩ := exists_bound hd
  let g (z : TimeGroup G) := C * exp (-|z.1.toAdd|)
  have gi : Integrable g (kappa G) :=
    (preserving_toAdd.integrable_comp_of_integrable
      (ThetaAux.integrable_exp_neg_abs.const_mul C)).comp_fst (haarProb G)
  let D := ∫ z, g z ∂kappa G
  refine ⟨max C (D + D), (fun z => base d z.1.toAdd), fun a => ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2*R),
    energy_cut hs d a] with T hT hr he
  let p (z : TimeGroup G) := v d T z.1.toAdd
  have pk : Function.support p ⊆ window G T := by
    intro z hz
    change |z.1.toAdd| ≤ T
    by_contra! ht
    exact hz (by simp only [p, v_eq, outside hT ht.le, zero_mul])
  have pc : Continuous p :=
    (v_smooth d T).continuous.comp (show Continuous (fun z : TimeGroup G => z.1.toAdd) from
      continuous_fst)
  let f : Profile G := ⟨p, .of_continuous pc
    (HasCompactSupport.of_support_subset_isCompact (compact_window G T) pk),
    fun z => v_nonneg hd T _⟩
  refine ⟨f, v d T, v_smooth d T, fun _ => rfl, ?_, ?_, ?_, pk, ?_⟩
  · intro z
    apply (bc T z.1.toAdd).1.trans
    exact (mul_le_of_le_one_right hC (by simp)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    apply add_le_add
    · exact integral_mono_of_nonneg (Eventually.of_forall f.nonneg) gi
        (Eventually.of_forall fun z => (bc T z.1.toAdd).1)
    · unfold Profile.moment
      exact integral_mono_of_nonneg
        (Eventually.of_forall fun z => mul_nonneg (exp_pos _).le (f.nonneg z)) gi
        (Eventually.of_forall fun z => (bc T z.1.toAdd).2)
  · intro z hz
    change 1 ≤ v d T z.1.toAdd ∧ v d T z.1.toAdd = _
    change |z.1.toAdd| ≤ R at hz
    rw [v_eq, plateau hT (le_trans hz (by linarith)), one_mul]
    exact ⟨bd _ hz, rfl⟩
  · have e : (⇑f.signal) = fun z => cut d T z.1.toAdd := by
      funext z
      rw [Profile.signal_apply]
      change _ * (exp (-z.1.toAdd/2) * _) = _
      rw [← mul_assoc, ← exp_add, neg_div, add_neg_cancel, exp_zero, one_mul]
    rw [e]
    exact he

private def T (n : ℕ) : ℝ := n + 1
private def mass := ∫ x, base 1 x
private def norming (n : ℕ) := ∫ x, v 1 (T n) x
private def ξ (x : ℝ) := mass⁻¹ * base 1 x
private def u (n : ℕ) (x : ℝ) := (norming n)⁻¹ * v 1 (T n) x

private lemma T_pos (n : ℕ) : 0 < T n := by unfold T; positivity

private lemma T_lim : Tendsto T atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private lemma base_pos (x : ℝ) : 0 < base 1 x :=
  mul_pos one_pos (mul_pos (exp_pos _) (thetaB_pos _))

private lemma base_cont : Continuous (base 1) := by
  unfold base
  have := thetaB_smooth.continuous
  fun_prop

private lemma base_neg (x : ℝ) : base 1 (-x) = exp x * base 1 x := by
  simp only [base, thetaB_even, neg_neg, one_mul]
  rw [← mul_assoc, ← exp_add, show x + -x/2 = x/2 by ring]

private lemma base_int : Integrable (base 1) := by
  have hi : Integrable (fun x => (base 1 x : ℂ)) := by
    simpa [base, LaplaceIntegrable, smul_eq_mul, div_eq_mul_inv, mul_comm]
      using thetaB_laplaceIntegrable_deriv 0 (-(1/2))
  simpa using hi.re

private lemma mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero base_cont base_int
    (fun x => (base_pos x).le) (base_pos 0).ne'

private lemma v_compact (n : ℕ) : HasCompactSupport (v 1 (T n)) := by
  apply HasCompactSupport.mul_left
  exact .of_support_subset_isCompact (isCompact_closedBall ..) (cut_support _ (T_pos n))

private lemma norming_pos (n : ℕ) : 0 < norming n := by
  have hc := (v_smooth 1 (T n)).continuous
  refine integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (v_compact n)) (v_nonneg one_pos _) (x := 0) ?_
  rw [v_eq, plateau (T_pos n) (by simpa using div_nonneg (T_pos n).le (show (0:ℝ) ≤ 2 by norm_num)), one_mul]
  exact (base_pos 0).ne'

private lemma norming_lim : Tendsto norming atTop (𝓝 mass) := by
  apply tendsto_integral_of_dominated_convergence (base 1)
    (fun n => (v_smooth ..).continuous.aestronglyMeasurable) base_int
  · exact fun n => Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (v_nonneg one_pos _ _), v_eq]
      exact mul_le_of_le_one_left (base_pos _).le (le_one ..)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [T_lim.eventually (eventually_ge_atTop (2*|x|))] with n hn
      rw [v_eq, plateau (T_pos n) (by linarith), one_mul])

private lemma local_lim : TendstoLocallyUniformly u ξ atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have hc : Continuous ξ := continuous_const.mul base_cont
  refine (((hc.tendsto x).comp tendsto_snd).prodMk_nhds ?_).mono_right (nhds_le_uniformity _)
  refine ((norming_lim.inv₀ mass_pos.ne').comp tendsto_fst |>.mul
    ((base_cont.tendsto x).comp tendsto_snd)).congr' ?_
  have hx : ∀ᶠ y in 𝓝 x, |y| < |x|+1 :=
    (continuous_abs.tendsto x).eventually (gt_mem_nhds (by linarith))
  filter_upwards [tendsto_fst.eventually (T_lim.eventually (eventually_ge_atTop (2*(|x|+1)))),
    tendsto_snd.eventually hx] with ⟨n, y⟩ hn hy
  simp only [Function.comp_apply, u, v_eq, plateau (T_pos n) (show |y| ≤ T n/2 by linarith), one_mul]

omit [SecondCountableTopology G] in
private lemma energy_lim (hs : IsSpectrum S h) :
    Tendsto (fun n => modeEnergy S h (fun z => exp (z.1.toAdd / 2) * u n z.1.toAdd))
      atTop (𝓝 0) := by
  let F n (z : TimeGroup G) := cut 1 (T n) z.1.toAdd
  have hF : Tendsto (fun n => modeEnergy S h (F n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ => zero_le) (T_lim.eventually (energy_cut hs 1 1))
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp T_lim))
  let c (n : ℕ) := Complex.ofReal ((norming n)⁻¹)
  have hc : Tendsto c atTop (𝓝 (mass⁻¹ : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (norming_lim.inv₀ mass_pos.ne')
  have ht : Tendsto (fun n => ‖c n‖ₑ ^ 2 * modeEnergy S h (F n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul (ENNReal.Tendsto.pow (n := 2) hc.enorm) (.inr (by simp)) hF (.inr (by finiteness))
  refine ht.congr fun n => ?_
  rw [modeEnergy, ← spectralEnergy_smul, modeEnergy]
  congr 1
  funext z
  simp only [F, c, u, v, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
  rw [mul_left_comm (exp _), ← mul_assoc (exp _), ← exp_add, neg_div, add_neg_cancel,
    exp_zero, one_mul]

end TinyAux

open TinyAux

public theorem tinyTheory : TinyTheory.{u} where
  tiny hs R := by
    obtain ⟨C, b, hb⟩ := TinyAux.tiny_aux hs R
    refine ⟨C, fun a => ?_⟩
    filter_upwards [hb a] with T hT
    obtain ⟨f, v, vd, ve, vC, vm, vw, vs, en⟩ := hT
    exact ⟨f, v, vd, ve, vC, vm, fun z hz => (vw z hz).1, vs, en⟩
  sequence hs R := by
    obtain ⟨C, b, hb⟩ := TinyAux.tiny_aux hs R
    obtain ⟨t, ht⟩ := eventually_atTop.mp (hb 1)
    let T (n : ℕ) := max t (n : ℝ)
    have htend : Tendsto T atTop atTop :=
      tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_natCast_atTop_atTop
    choose f v d e bound m w s en using fun n => ht (T n) (le_max_left _ _)
    refine ⟨C, f, v, fun n => ⟨d n, e n, m n,
      fun z hz => ⟨(w n z hz).1, (w n z hz).2.trans (w 0 z hz).2.symm⟩⟩, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ => zero_le) en
    simpa [Function.comp_def] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htend))
  unit := by
    have hmass : ∫ x, ξ x = 1 :=
      (integral_const_mul ..).trans (inv_mul_cancel₀ mass_pos.ne')
    refine ⟨ξ, continuous_const.mul base_cont, fun x =>
      mul_pos (inv_pos.mpr mass_pos) (base_pos x), hmass, ?_, fun hs =>
      ⟨u, fun n => ?_, local_lim, energy_lim hs⟩⟩
    · have he x : exp x * ξ x = ξ (-x) := by unfold ξ; rw [base_neg, mul_left_comm]
      simp_rw [he]
      rw [integral_neg_eq_self, hmass]
    · have hm : ∫ x, u n x = 1 :=
        (integral_const_mul ..).trans (inv_mul_cancel₀ (norming_pos n).ne')
      refine ⟨contDiff_const.mul (v_smooth ..), (v_compact n).mul_left, fun x =>
        mul_nonneg (inv_pos.mpr (norming_pos n)).le (v_nonneg one_pos _ _), hm, ?_⟩
      have he x : exp x * u n x = u n (-x) := by
        simp only [u, v_eq, base_neg, χ, neg_div, bump.neg]; ring
      simp_rw [he]
      rw [integral_neg_eq_self, hm]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
