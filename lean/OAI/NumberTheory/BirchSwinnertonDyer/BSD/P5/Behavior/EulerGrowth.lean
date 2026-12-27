module
import Mathlib.Analysis.Analytic.Polynomial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CommonEulerDefs

/-!
Euler factors: normalization and growth. We only need bounds centered at zero.
Consider a single denominator D and write P = log |D|. It is periodic in
Im z, locally integrable, O(|z|) for |Re z| large. Hence
mean abs P = O(R). The atoms repeat on arithmetic progressions within a
fixed strip; in disks, total mass (even counting absolute values) and count O(R).
We thus have more than the growth bounds we need.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Real Asymptotics Function Metric Set
open scoped Topology

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

variable {P : ℂ → ℝ}

private lemma integral_const_disk (z : ℂ) {R : ℝ} (hR : 0 < R) (c : ℝ) :
    (∫ _ in closedBall z R, c : ℝ) = π * R^2 * c := by
  exact integral_harmonic_closedBall hR (fun _ _ => InnerProductSpace.harmonicAt_const _)

private lemma fold (X : ℝ) (t : ℂ) (tre : t.re = 0) (tim : 0 < t.im) :
    ∃ C > 0, ∀ᶠ R in atTop, ∃ I : Finset ℤ,
      (I.card : ℝ) ≤ C*R ∧ ∀ z ∈ closedBall (0:ℂ) R, |z.re| ≤ X →
        ∃ n ∈ I, z - n • t ∈ closedBall 0 (X + t.im) := by
  refine ⟨4/t.im, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t.im] with R hR
  let a := ⌊-R/t.im⌋
  let b := ⌊R/t.im⌋
  refine ⟨Finset.Icc a b, ?_, ?_⟩
  · have hab : a ≤ b := Int.floor_mono (by gcongr; linarith)
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    have ha : -R/t.im - 1 < a := Int.sub_one_lt_floor _
    have hb : b ≤ R/t.im := Int.floor_le _
    rw [neg_div] at ha
    rw [show 4 / t.im * R = 4 * (R/t.im) by ring]
    linarith [show 1 ≤ R/t.im by rwa [one_le_div tim]]
  intro z hz hre
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.mp hz))
  refine ⟨⌊z.im / t.im⌋, Finset.mem_Icc.mpr ⟨Int.floor_mono ?_,Int.floor_mono ?_⟩, ?_⟩
  · gcongr; exact hi.1
  · gcongr; exact hi.2
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [zsmul_eq_mul, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, tre, mul_zero,
    zero_mul, sub_zero, add_zero]
  refine add_le_add hre ?_
  rw [abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ tim)]
  exact (Int.sub_floor_div_mul_lt _ tim).le

variable {X A : ℝ} {t : ℂ}

/-- Periodicity bound on the disk integral (mass and count handled separately). -/
private lemma area (tre : t.re = 0) (tim : 0 < t.im)
    (hp : Periodic P t) (hi : LocallyIntegrable P) (a : 0 ≤ A)
    (ho : ∀ z : ℂ, X < |z.re| → |P z| ≤ A*‖z‖) :
    (fun R => ∫ z in closedBall 0 R, |P z|) =O[atTop] fun R => R^3 := by
  let K := closedBall (0:ℂ) (X+t.im)
  have hK : IsCompact K := isCompact_closedBall ..
  let g := K.indicator (fun z => |P z|)
  have gi : Integrable g :=
    (integrable_indicator_iff hK.measurableSet).mpr (hi.integrableOn_isCompact hK).abs
  have gn (z) : 0 ≤ g z := indicator_nonneg (fun _ _ => abs_nonneg _) z
  let B := ∫ z, g z
  have b : 0 ≤ B := integral_nonneg gn
  obtain ⟨C,c,f⟩ := fold X t tre tim
  refine (bigO_pow (fun R => integral_nonneg fun z => abs_nonneg _) _).mpr ⟨π*A+C*B,?_⟩
  filter_upwards [f, eventually_ge_atTop 1] with R f hR
  obtain ⟨I,nI,hit⟩ := f
  have hD := isCompact_closedBall (0:ℂ) R
  let G (n : ℤ) (z) := g (z - n • t)
  have Gi (n) : Integrable (G n) :=
    ((measurePreserving_sub_right volume _).integrable_comp gi.aestronglyMeasurable).mpr gi
  have si : IntegrableOn (fun z => ∑ n ∈ I, G n z) (closedBall 0 R) :=
    integrable_finsetSum _ fun n _ => (Gi n).integrableOn
  calc
    _ ≤ ∫ z in closedBall (0:ℂ) R, A*R + ∑ n ∈ I, G n z := by
      refine setIntegral_mono_on (hi.integrableOn_isCompact hD).abs
        ((continuousOn_const.integrableOn_compact hD).add si) hD.measurableSet fun z hz => ?_
      rcases lt_or_ge X |z.re| with h|h
      · exact (ho z h).trans (le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) a)
          (Finset.sum_nonneg fun _ _ => gn _))
      obtain ⟨n,hn,hk⟩ := hit z hz h
      have : |P z| = G n z := by
        change _ = K.indicator _ _
        rw [indicator_of_mem (show _ ∈ K from hk), hp.sub_zsmul_eq]
      rw [this]
      apply le_add_of_nonneg_of_le (by positivity)
      exact Finset.single_le_sum (f := fun n => G n z) (fun _ _ => gn _) hn
    _ ≤ π*R^2*(A*R) + ∑ _n ∈ I, B := by
      rw [integral_add (continuousOn_const.integrableOn_compact hD) si,
        integral_const_disk _ (by positivity),
        integral_finsetSum _ (fun n _ => (Gi n).integrableOn)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun n _ => ?_)
      exact (setIntegral_le_integral (Gi n) (.of_forall fun _ => gn _)).trans
        ((measurePreserving_sub_right volume _).integral_comp
          (Homeomorph.subRight _).measurableEmbedding g).le
    _ ≤ π*R^2*(A*R) + (C*R^3)*B := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (nI.trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hR (by decide)) c.le)) b)
    _ = _ := by ring

/-- Atoms in a disk come from a fixed finite set by integer translates.
Both count and absolute mass are therefore at most linear. -/
private lemma count (tre : t.re = 0) (tim : 0 < t.im)
    (ha : Atomic P) (hp : Periodic (residue P) t)
    (ho : ∀ z : ℂ, X < |z.re| → residue P z = 0) :
    ((fun R => ((closedBall 0 R ∩ support (residue P)).ncard : ℝ)) =O[atTop] fun R => R^1) ∧
      ((fun R => ∑ᶠ z ∈ closedBall 0 R, |residue P z|) =O[atTop] fun R => R^1) := by
  let S R := closedBall 0 R ∩ support (residue P)
  have sf (R) : (S R).Finite := ha.finite_residues (isCompact_closedBall ..) (subset_univ _)
  let Y := X+t.im
  obtain ⟨C,_,hC⟩ := fold X t tre tim
  let D := C * ((S Y).ncard : ℝ)
  obtain ⟨B,hB⟩ := ((sf Y).image (fun z => |residue P z|)).bddAbove
  have main : ∀ᶠ R in atTop, ((S R).ncard : ℝ) ≤ D * R^1 ∧
      ∑ᶠ z ∈ closedBall 0 R, |residue P z| ≤ D*|B| * R^1 := by
    filter_upwards [hC] with R hC
    obtain ⟨I,nI,hit⟩ := hC
    have cover (z) (hz : z ∈ S R) : ∃ n ∈ I, z - n • t ∈ S Y := by
      obtain ⟨n,hn,hk⟩ := hit z hz.1 (le_of_not_gt (fun h => hz.2 (ho z h)))
      exact ⟨n,hn,hk,by rw [mem_support, hp.sub_zsmul_eq]; exact hz.2⟩
    have sub : S R ⊆ (fun x => x.2 + x.1 • t) '' ((I : Set ℤ) ×ˢ S Y) := by
      intro z hz
      obtain ⟨n,hn,hk⟩ := cover z hz
      exact ⟨⟨n,z - n • t⟩, ⟨hn,hk⟩, sub_add_cancel ..⟩
    have fi := I.finite_toSet.prod (sf Y)
    have hc := (ncard_le_ncard sub (fi.image _)).trans (ncard_image_le fi)
    rw [Set.ncard_prod, Set.ncard_coe_finset] at hc
    have c : ((S R).ncard : ℝ) ≤ D * R^1 := by
      calc
        _ ≤ (I.card : ℝ) * (S Y).ncard := by exact_mod_cast hc
        _ ≤ (C*R) * (S Y).ncard := by gcongr
        _ = _ := by unfold D; ring
    refine ⟨c,?_⟩
    rw [← finsum_mem_inter_support,
      show support (fun z => |residue P z|) = support (residue P) by ext; simp,
      finsum_mem_eq_finite_toFinset_sum _ (sf R)]
    calc
      _ ≤ ∑ _z ∈ (sf R).toFinset, |B| := Finset.sum_le_sum fun z hz => by
        obtain ⟨n,_,hk⟩ := cover z ((sf R).mem_toFinset.mp hz)
        exact (hB ⟨_,hk,congrArg abs (hp.sub_zsmul_eq n)⟩).trans (le_abs_self _)
      _ ≤ D * R^1 * |B| := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ (sf R)]
        gcongr
      _ = _ := by ring
  constructor
  · exact (bigO_pow (fun R => Nat.cast_nonneg _) _).mpr ⟨_,main.mono fun _ h => h.1⟩
  · exact (bigO_pow (fun R => finsum_nonneg fun _ => finsum_nonneg fun _ => abs_nonneg _) _).mpr
      ⟨_,main.mono fun _ h => h.2⟩

variable {f g : ℂ → ℂ}

private lemma periodic_growth (hf : AnalyticOnNhd ℂ f univ)
    (tre : t.re = 0) (tim : 0 < t.im) (hp : Periodic f t) (a : 0 ≤ A)
    (ho : ∀ z : ℂ, X < |z.re| → f z ≠ 0 ∧ |log ‖f z‖| ≤ A*‖z‖) :
    FiniteGrowth (fun z => log ‖f z‖) := by
  let P z := log ‖f z‖
  have ha : Atomic P := atomicOn_log_norm hf.meromorphicOn
  have hArea := area tre tim (hp.comp (fun u => log ‖u‖)) ha.locallyIntegrable a
    (fun z hz => (ho z hz).2)
  have per : Periodic (residue P) t := by
    intro z
    have h := meromorphicOrderAt_comp_of_deriv_ne_zero (f := f)
      (show AnalyticAt ℂ (· + t) z by fun_prop) (by simp)
    rw [show f ∘ (· + t) = f from funext hp] at h
    rw [residue_log_norm (hf _ (mem_univ _)).meromorphicAt,
      residue_log_norm (hf _ (mem_univ _)).meromorphicAt, h]
  obtain ⟨hc,hm⟩ := count tre tim ha per fun z hz =>
    (AtomicAt.of_harmonic_eq ((hf z (mem_univ _)).harmonicAt_log_norm (ho z hz).1)
      EventuallyEq.rfl).2.1
  have pow {m n : ℕ} (h : m ≤ n) : (fun R : ℝ => R^m) =O[atTop] fun R => R^n := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ hR h
  exact ⟨.of_atomic ha (hArea.trans (pow (by decide))) (hm.trans (pow (by decide))), ha,
    fun z => (ha.at_point z).eventually_residue.mono fun _ h => not_not.mpr h,
    hc.trans (pow (by decide))⟩

private structure Seed (f : ℂ → ℂ) : Prop where
  growth : FiniteGrowth (fun z => log ‖f z‖)
  analytic : AnalyticOnNhd ℂ f univ
  tends : Tendsto f (comap Complex.re atTop) (𝓝 1)

private lemma Seed.nonzero (hf : Seed f) : ∀ᵐ z ∂volume, f z ≠ 0 := by
  obtain ⟨c,hc⟩ := (eventually_comap.mp (hf.tends.eventually_ne one_ne_zero)).exists
  rw [← Measure.restrict_univ (μ := volume)]
  apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
  exact hf.analytic.preimage_zero_mem_codiscreteWithin (hc c rfl) (mem_univ _) isConnected_univ

private lemma Seed.mul (hf : Seed f) (hg : Seed g) : Seed (f*g) := by
  refine ⟨(hf.growth.add hg.growth).congr ?_, hf.analytic.mul hg.analytic,
    one_mul (1:ℂ) ▸ hf.tends.mul hg.tends⟩
  filter_upwards [hf.nonzero,hg.nonzero] with z hf hg
  simp [log_mul (norm_ne_zero_iff.mpr hf) (norm_ne_zero_iff.mpr hg)]

private lemma bounded_log {w : ℂ} (ht : Tendsto f (comap Complex.re atTop) (𝓝 w))
    (hw : w ≠ 0) :
    ∃ A ≥ 0, ∃ X : ℝ, ∀ z : ℂ, X < z.re → f z ≠ 0 ∧ |log ‖f z‖| ≤ A*‖z‖ := by
  obtain ⟨A,h⟩ := exists_gt |log ‖w‖|
  have a := (abs_nonneg _).trans h.le
  obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_comap.mp ((ht.eventually_ne hw).and
    ((ht.norm.log (norm_ne_zero_iff.mpr hw)).abs.eventually (gt_mem_nhds h))))
  refine ⟨A,a,max X 1,fun z hz => ?_⟩
  obtain ⟨xz,one⟩ := max_lt_iff.mp hz
  obtain ⟨hn,hl⟩ := hX z.re xz.le z rfl
  exact ⟨hn, hl.le.trans (le_mul_of_one_le_right a (one.le.trans (Complex.re_le_norm z)))⟩

private lemma poly_exp_seed (p : Polynomial ℂ) (hp : p.eval 0 = 1) {L : ℝ} (hL : 0 < L) :
    Seed (fun z => p.eval (Complex.exp (L * -z))) := by
  let g (z : ℂ) := Complex.exp (L * -z)
  have gn (z) : g z ≠ 0 := Complex.exp_ne_zero _
  have norm (z) : ‖g z‖ = exp (L * -z.re) := by
    unfold g; rw [Complex.norm_exp]; simp
  have neg (z) : g (-z) = (g z)⁻¹ := by
    unfold g; rw [← Complex.exp_neg]; congr 1; ring
  let t := ((2*π/L : ℝ) : ℂ) * Complex.I
  have tre : t.re = 0 := by simp [t]
  have tim : 0 < t.im := by simpa [t] using (show 0 < 2*π/L by positivity)
  have per : Periodic g t := by
    intro z
    have h : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have e : (L:ℂ) * -(z+t) = L * -z - 2 * π * Complex.I := by
      unfold t
      push_cast
      field_simp
      ring
    unfold g
    rw [e, Complex.exp_periodic.sub_eq]
  have tg : Tendsto g (comap Complex.re atTop) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [norm]
    exact tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_comap).const_mul_atBot hL)
  have lim (q : Polynomial ℂ) :
      Tendsto (fun z => q.eval (g z)) (comap Complex.re atTop) (𝓝 (q.eval 0)) :=
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q 0 (mem_univ _)).continuousAt.tendsto.comp tg
  have tr := lim p
  rw [hp] at tr
  have lc : p.reverse.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    rintro rfl
    simp at hp
  obtain ⟨A,a,X,right⟩ := bounded_log tr one_ne_zero
  obtain ⟨B,b,Y,left⟩ := bounded_log (lim p.reverse) lc
  have hg : AnalyticOnNhd ℂ g univ := fun _ _ => by unfold g; fun_prop
  refine ⟨?_, hg.aeval_polynomial p, tr⟩
  refine periodic_growth (hg.aeval_polynomial p) tre tim (per.comp (fun w => p.eval w))
    (show 0 ≤ max A (B + p.natDegree * L) by positivity)
    (X := max X Y) fun z hz => ?_
  rcases lt_max_iff.mp hz with hr|hl
  · obtain ⟨hn,h⟩ := right z ((le_max_left ..).trans_lt hr)
    exact ⟨hn,h.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))⟩
  obtain ⟨hn,h⟩ := left (-z) (by rw [Complex.neg_re]; exact (le_max_right ..).trans_lt hl)
  let := invertibleOfNonzero (gn z)
  have e : p.reverse.eval (g (-z)) * g z ^ p.natDegree = p.eval (g z) := by
    rw [neg,← invOf_eq_inv]
    exact Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) _ _
  have gn' := pow_ne_zero p.natDegree (gn z)
  change p.eval (g z) ≠ 0 ∧ _
  rw [← e]
  refine ⟨mul_ne_zero hn gn', ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg z))
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr gn'),
    norm_pow, log_pow, norm, log_exp, ← mul_assoc, add_mul]
  rw [norm_neg] at h
  refine (abs_add_le ..).trans (add_le_add h ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ p.natDegree * L), abs_neg]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)

private lemma poly_seed (p : Polynomial ℂ) (hp : p.eval 0 = 1) {q : ℝ} (hq : 1 < q) :
    Seed (fun z => p.eval ((q : ℂ)^(-z))) := by
  have pos : 0 < q := by linarith
  have ne : (q : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
  simp_rw [Complex.cpow_def_of_ne_zero ne, ← Complex.ofReal_log pos.le]
  exact poly_exp_seed p hp (log_pos hq)

private lemma Seed.both (hf : Seed f) :
    FiniteGrowth (fun z => log ‖f z‖) ∧ Normalized (fun z => log ‖f z‖) := by
  have hg := hf.growth
  refine ⟨hg,hg.toDiskQuadratic.locallyIntegrable,⟨4,hg.growth⟩, 1/2,by norm_num,?_⟩
  have ht : Tendsto (fun z => log ‖f z‖) (comap Complex.re atTop) (𝓝 0) := by
    simpa using hf.tends.norm.log (by simp)
  refine isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := eventually_atTop.1 (eventually_comap.mp
    (Metric.tendsto_nhds.mp ht (ε/π) (by positivity)))
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2*T)] with R hR hR'
  rw [norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _), norm_of_nonneg (sq_nonneg _)]
  have hK := isCompact_closedBall (R:ℂ) (1/2*R)
  refine le_trans (b := ∫ _ in closedBall (R:ℂ) (1/2*R), ε/π) ?_ ?_
  · refine setIntegral_mono_on (hg.toDiskQuadratic.locallyIntegrable.integrableOn_isCompact hK).abs
      (continuousOn_const.integrableOn_compact hK) hK.measurableSet ?_
    intro z hz
    have h := Complex.re_le_norm (R-z)
    rw [Complex.sub_re, Complex.ofReal_re, ← dist_eq_norm, dist_comm] at h
    have := hT z.re (by linarith [mem_closedBall.mp hz]) z rfl
    rw [dist_zero_right] at this
    exact this.le
  · rw [integral_const_disk _ (by positivity),
      show π * (1/2 * R)^2 * (ε/π) = ε * R^2 / 4 by field_simp; ring]
    linarith [show 0 ≤ ε * R^2 by positivity]

open BSD.Common

variable {ι : Type*} [Euler.Base ι] {E : Euler ι}

private lemma D_seed (v : ι) (h : (E v).Monic) : Seed (E.D v) := by
  have hp : (E v).reverse.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_reverse]
    exact h
  unfold Euler.D
  simpa only [Complex.ofReal_natCast] using poly_seed _ hp
    (show (1:ℝ) < Euler.q v by exact_mod_cast Euler.Base.one_lt v)

theorem D_growth_proof (v : ι) (h : (E v).Monic) :
    FiniteGrowth (fun z => log ‖E.D v z‖) ∧ Normalized (fun z => log ‖E.D v z‖) :=
  (D_seed v h).both

theorem DS_growth_proof (S : Finset ι) (h : ∀ v ∈ S, (E v).Monic) :
    FiniteGrowth (fun z => log ‖E.DS S z‖) ∧ Normalized (fun z => log ‖E.DS S z‖) := by
  classical
  apply Seed.both
  unfold Euler.DS
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨by simpa using! FiniteGrowth.zero,analyticOnNhd_const,tendsto_const_nhds⟩
  | @insert v S hv ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.prod_insert hv]
    exact (D_seed v h.1).mul (ih h.2)

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
