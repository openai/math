module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.Wave
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Local test at infinity

Radial Gaussian (and one linear harmonic in the odd case).
We compute the Fourier transform by completing the square and
analytic continuation in the shift. For Mellin we just need that
log norm pushes multiplicative Haar to Lebesgue up to a constant.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.ArchTest

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
variable {K : Type} [Field K] [NumberField K] [Places K]

section Gaussian

variable (v : IPlace K)
local notation "F" => v.Completion
local notation "j" => Place.infinite v
local notation "ρ" => v.complexCompletion

private def d : ℝ := Real.pi * v.localDegree

private lemma d_one : 1 ≤ d v := one_le_mul_of_one_le_of_one_le
  (by linarith [Real.pi_gt_three]) (by exact_mod_cast v.localDegree_pos)

private def cross (x y : F) : ℝ := 2 * d v * (ρ (x*y)).re

private def G (n : ℕ) (y : F) (z : ℂ) (x : F) : ℂ :=
  ρ x ^ n * Complex.exp (-d v * (‖x‖:ℂ)^2 + z * cross v x y)

private def f (n : ℕ) (x : F) : ℂ :=
  ρ x ^ n * Complex.exp (-d v * (‖x‖:ℂ)^2)

private lemma trace (x : F) : Algebra.trace ℝ _ x = v.localDegree * (ρ x).re := by
  by_cases h : v.IsReal
  · obtain ⟨a,rfl⟩ := (v.isReal_iff_bijective.mp h).2 x
    rw [Algebra.trace_algebraMap,nsmul_eq_mul,AlgHom.commutes]
    rfl
  · rw [← Algebra.trace_eq_of_algEquiv (v.equivComplex h),Algebra.trace_complex_apply,
      v.localDegree_eq_two_iff.mpr h,Nat.cast_ofNat,v.equivComplex_apply]

private lemma wave_eq (n) (y x) :
    f v n x * Standard.ψ j (x*y) = G v n y Complex.I x := by
  rw [Standard.arch,trace,f,G,wave,cross,d, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma bar (y : F) : ∃ y', ρ y' = conj (ρ y) := by
  by_cases h : v.IsReal
  · refine ⟨y,?_⟩
    rw [← v.ofReal_equivReal h,Complex.conj_ofReal]
  · exact (v.equivComplex h).surjective _

private lemma shifted (y y' : F) (e : ρ y' = conj (ρ y)) (z : ℝ) (x : F) :
    -d v * ‖x‖^2 + z * cross v x y =
      -d v * ‖x - z • y'‖^2 + d v * z^2 * ‖y‖^2 := by
  simp only [cross, ← v.norm_complexCompletion, map_sub, Algebra.smul_def, AlgHom.commutes, map_mul,e,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private lemma G_cont (n) (y) (z) : Continuous (G v n y z) := by
  have := v.isometry_complexCompletion.continuous
  unfold G cross; fun_prop

private lemma bound (n : ℕ) (y) (A : ℝ) : ∃ C : ℝ, ∀ z : ℂ, |z.re| ≤ A → ∀ x,
    ‖G v n y z x‖ * Real.exp |cross v x y| ≤ C * Real.exp (-‖x‖) := by
  let B := 2 * d v * ‖y‖
  let H := n + (A+1)*B + 1
  refine ⟨Real.exp ((H/2)^2),fun z hz x => ?_⟩
  have d1 : 0 ≤ 2 * d v := by linarith [d_one v]
  have k : |cross v x y| ≤ B * ‖x‖ := by
    unfold cross B
    rw [abs_mul,abs_of_nonneg d1, mul_assoc _ ‖y‖, mul_comm ‖y‖, ← norm_mul,
      ← v.norm_complexCompletion]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) d1
  have l : z.re * cross v x y ≤ A * (B * ‖x‖) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hz k (abs_nonneg _) ((abs_nonneg _).trans hz))
  have p : ‖ρ x‖ ^ n ≤ Real.exp (n * ‖x‖) := by
    rw [Real.exp_nat_mul,v.norm_complexCompletion]
    gcongr
    linarith [Real.add_one_le_exp ‖x‖]
  rw [G,norm_mul,norm_pow,Complex.norm_exp,mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  simp [pow_two]
  have s := sq_nonneg (‖x‖-H/2)
  unfold H at *
  linarith [mul_le_mul_of_nonneg_right (d_one v) (sq_nonneg ‖x‖)]

variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
    (μ : Measure v.Completion) [μ.IsAddHaarMeasure]

private lemma radial (C : ℝ) : Integrable (fun x => C * Real.exp (-‖x‖)) μ := by
  apply Integrable.const_mul
  apply (integrable_fun_norm_addHaar μ (f:=fun x => Real.exp (-x))).mpr
  let n := Module.finrank ℝ F - 1
  have h := Real.GammaIntegral_convergent (show 0 < (n:ℝ)+1 by positivity)
  simp only [add_sub_cancel_right,Real.rpow_natCast] at h
  simpa [n,smul_eq_mul,mul_comm] using h

private lemma int_G (n) (y) (z) : Integrable (G v n y z) μ := by
  obtain ⟨C,h⟩ := bound v n y |z.re|
  refine (radial v μ C).mono' (G_cont ..).aestronglyMeasurable (.of_forall (fun x => ?_))
  exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (abs_nonneg _))).trans
    (h z le_rfl x)

private lemma diff (n) (y) : Differentiable ℂ (fun z => ∫ x, G v n y z x ∂μ) := by
  intro z
  obtain ⟨A,hA⟩ := exists_gt |z.re|
  obtain ⟨C,h⟩ := bound v n y A
  have mem : {w : ℂ | |w.re| ≤ A} ∈ 𝓝 z :=
    Complex.continuous_re.abs.continuousAt (ge_mem_nhds hA)
  have c : Continuous (fun x : F => (cross v x y : ℂ)) := by
    have := v.isometry_complexCompletion.continuous
    unfold cross; fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le («F»:=G v n y)
    (F':=fun z x => G v n y z x * cross v x y)
    mem (.of_forall fun _ => (G_cont v n y _).aestronglyMeasurable)
    (int_G v μ n y z) (((G_cont ..).mul c).aestronglyMeasurable)
    (.of_forall ?_) (radial v μ C) (.of_forall ?_)).2.differentiableAt
  · intro x w hw
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |cross v x y|])
      (norm_nonneg _)).trans (h w hw x)
  · intro x w _
    unfold G
    convert! (((hasDerivAt_id' w).mul_const _).const_add _).cexp.const_mul _ using 1
    ring

private lemma transform {n : ℕ} (hn : n ≤ 1) (y) :
    (fun z => ∫ x, G v n y z x ∂μ) =
      fun z => (z * conj (ρ y))^n * Complex.exp (d v * z^2 * (‖y‖:ℂ)^2) *
        ∫ x, f v 0 x ∂μ := by
  have t : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (Complex.ofReal 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.continuousAt).tendsto.mono_left nhdsWithin_le_nhds,
      (by filter_upwards [self_mem_nhdsWithin] with x hx using fun h => hx (Complex.ofReal_injective h))⟩
  refine AnalyticOnNhd.eq_of_frequently_eq
    (fun z _ => (diff v μ n y).analyticAt z)
    (fun z _ => by fun_prop) (t.frequently (Frequently.of_forall (fun z => ?_)))
  obtain ⟨u,e⟩ := bar v y
  have formula (x : F) : G v n y z (x + z • u) =
      (ρ x + z * conj (ρ y)) ^ n * Complex.exp (d v * (z:ℂ)^2 * (‖y‖:ℂ)^2) * f v 0 x := by
    rw [G,map_add, Algebra.smul_def,map_mul,AlgHom.commutes,e, ← Algebra.smul_def _ u,f]
    have s := congrArg Complex.ofReal (shifted v y u e z (x+z • u))
    rw [add_sub_cancel_right] at s
    push_cast at s
    rw [s,Complex.exp_add, Complex.coe_algebraMap]
    ring
  let g (x) := G v n y z (x + z • u)
  have ig : Integrable g μ := (int_G v μ n y z).comp_add_right _
  rw [← integral_add_right_eq_self _ (z • u)]
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  calc
    _ = (∫ x, g x ∂μ) + ∫ x, g (-x) ∂μ := by rw [integral_neg_eq_self,two_mul]
    _ = _ := by
      rw [← integral_add ig ig.comp_neg, ← mul_assoc 2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall (fun x => ?_))
      dsimp only [g]
      rw [formula,formula,map_neg]
      simp only [f,pow_zero,norm_neg]
      interval_cases n <;> ring

private lemma fourier {n : ℕ} (hn : n ≤ 1) :
    ∃ c : ℂ, ∀ y, ∫ x, f v n x * Standard.ψ j (x*y) ∂μ = c * conj (f v n y) := by
  refine ⟨Complex.I ^ n * ∫ x, f v 0 x ∂μ, fun y => ?_⟩
  refine (integral_congr_ae (.of_forall (wave_eq v n y))).trans ?_
  refine (congrFun (transform v μ hn y) _).trans ?_
  simp only [f,mul_pow,map_mul,map_pow, ← Complex.exp_conj,map_neg,Complex.conj_ofReal,
    Complex.I_sq,mul_neg_one]
  ring

private lemma dom (n : ℕ) :
    ∃ g : F → ℂ, Integrable g μ ∧
      ∀ x y, ‖x - y‖ ≤ 1 → ‖f v n x‖ ≤ ‖g y‖ := by
  obtain ⟨C,h⟩ := bound v n 0 0
  refine ⟨_,(radial v μ (|C| * Real.exp 1)).ofReal, fun x y hy => ?_⟩
  calc
    _ ≤ C * Real.exp (-‖x‖) := by simpa [G,f,cross] using h 0 (by simp) x
    _ ≤ |C| * Real.exp 1 * Real.exp (-‖y‖) := by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
      linarith [(abs_norm_sub_norm_le x y), neg_le_abs (‖x‖-‖y‖)]
    _ ≤ _ := by change _ ≤ ‖Complex.ofReal _‖; rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _

end Gaussian

private def kernel (s : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-Real.exp t + t*s)

private lemma gamma (s : ℂ) (h : 0 < s.re) :
    Integrable (kernel s) ∧ ∫ t, kernel s t = Complex.Gamma s := by
  let g (x : ℝ) := (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s-1)
  have p : ∀ x ∈ Set.univ, HasDerivWithinAt Real.exp (Real.exp x) Set.univ x :=
    fun x _ => (Real.hasDerivAt_exp _).hasDerivWithinAt
  have e : (fun x => |Real.exp x| • g (Real.exp x)) = kernel s := by
    funext x
    unfold g kernel
    rw [abs_of_pos (Real.exp_pos _),Complex.cpow_def_of_ne_zero
      (by exact_mod_cast (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,Complex.real_smul,
      Complex.ofReal_exp,Complex.ofReal_exp, ←Complex.exp_add, ←Complex.exp_add]
    push_cast
    ring_nf
  have t := integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ p Real.exp_injective.injOn g
  have j := integral_image_eq_integral_abs_deriv_smul .univ p Real.exp_injective.injOn g
  rw [e,Set.image_univ,Real.range_exp] at t j
  rw [integrableOn_univ] at t
  rw [setIntegral_univ] at j
  rw [Complex.Gamma_eq_integral h]
  exact ⟨t.mp (Complex.GammaIntegral_convergent h),j.symm⟩

variable (v : IPlace K)
local notation "F" => v.Completion
local notation "j" => Place.infinite v
local notation "ρ" => v.complexCompletion

private def size (x : Fˣ) : ℝ := Real.log (d v) + 2*Real.log ‖(x : F)‖

private lemma cont_size : Continuous (size v) := continuous_const.add
  (continuous_const.mul (Units.continuous_val.norm.log fun x => norm_ne_zero_iff.mpr x.ne_zero))

private lemma scale (t : ℝ) : ∃ a : Fˣ, 2*Real.log ‖(a : F)‖ = t := by
  refine ⟨Units.mk0 (algebraMap ℝ _ (Real.exp (t/2)))
    ((map_ne_zero _).mpr (Real.exp_pos _).ne'),?_⟩
  rw [Units.val_mk0,norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp]
  ring

private lemma compact_size (r : ℝ) : IsCompact (size v ⁻¹' Set.Icc 0 r) := by
  let k t := Real.exp ((t - Real.log (d v))/2)
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
  suffices Units.val '' (size v ⁻¹' Set.Icc 0 r) = Metric.closedBall 0 (k r) ∩ {x : F | k 0 ≤ ‖x‖} by
    rw [this]
    exact (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  have h (x : Fˣ) : size v x ∈ Set.Icc 0 r ↔ ‖(x : F)‖ ≤ k r ∧ k 0 ≤ ‖(x : F)‖ := by
    unfold k size
    have p := norm_pos_iff.mpr x.ne_zero
    rw [← Real.log_le_iff_le_exp p,← Real.le_log_iff_exp_le p,Set.mem_Icc]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  ext x
  rw [Set.mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
  exact ⟨by rintro ⟨y,hy,rfl⟩; exact (h _).mp hy,
    fun hx => ⟨Units.mk0 x (norm_pos_iff.mp ((Real.exp_pos _).trans_le hx.2)), (h _).mpr hx,rfl⟩⟩

private lemma haar [MeasurableSpace Fˣ] [BorelSpace Fˣ] (c : ℝ≥0) (pc : 0 < c) :
    ∃ ν : Measure Fˣ, ν.IsHaarMeasure ∧ ν.map (size v) = c • volume := by
  let r := (c:ℝ)⁻¹
  have pr : 0 < r := by unfold r; positivity
  have i : (interior (size v ⁻¹' Set.Icc 0 r)).Nonempty := by
    obtain ⟨a,e⟩ := scale v (r/2 - Real.log (d v))
    have mid : size v a = r/2 := by unfold size; linarith
    exact ⟨a,mem_interior_iff_mem_nhds.mpr ((cont_size v).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith)))⟩
  let ν := Measure.haarMeasure ⟨⟨_,compact_size v r⟩,i⟩
  have m := (cont_size v).measurable
  have : (ν.map (size v)).IsAddLeftInvariant := by
    constructor; intro t
    obtain ⟨a,e⟩ := scale v t
    have eq : (t + ·) ∘ size v = size v ∘ (a * ·) := by
      funext x
      simp only [Function.comp_apply,size,Units.val_mul,norm_mul]
      rw [Real.log_mul (norm_ne_zero_iff.mpr a.ne_zero) (norm_ne_zero_iff.mpr x.ne_zero)]
      linarith
    rw [Measure.map_map (by fun_prop) m, eq, ←Measure.map_map m (by fun_prop),
      (measurePreserving_mul_left ν a).map_eq]
  have s : ν.map (size v) (Set.Icc 0 r) = 1 :=
    (Measure.map_apply m measurableSet_Icc).trans Measure.haarMeasure_self
  have : (ν.map (size v)).IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior
    _ (Set.Icc 0 r) isCompact_Icc (by simp [pr]) (by rw [s]; simp) (by rw [s]; simp)
  let d := (ν.map (size v)).addHaarScalarFactor volume
  have eq : ν.map (size v) = d • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [eq, Measure.smul_apply, Real.volume_Icc, sub_zero] at s
  have de : d = c := by
    have := congrArg ENNReal.toReal s
    change ENNReal.toReal ((d:ℝ≥0∞) * _) = _ at this
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal pr.le,
      ENNReal.toReal_one] at this
    exact NNReal.eq (by
      have h : (c : ℝ) ≠ 0 := by positivity
      exact (mul_inv_eq_one₀ h).mp this)
  exact ⟨ν,inferInstance,eq.trans (by rw [de])⟩

variable (m : Ray K)

open Classical in
private def parity : ℕ := if v.localDegree = 1 ∧ m.atV j (-1) ≠ 1 then 1 else 0

private lemma phase (x : Fˣ) :
    m.atV j x * (ρ x) ^ parity v m = (‖(x:F)‖:ℂ) ^ parity v m := by
  obtain ⟨N,p,w⟩ := m.finite
  have root (x : Fˣ) (a : F) (h : a^N = x) : m.atV j x = 1 := by
    lift a to Fˣ using isUnit_iff_ne_zero.mpr (fun e => x.ne_zero (by rw [← h,e,zero_pow p.ne']))
    rw [← (Units.ext h : a^N = x),map_pow]
    exact w _
  by_cases h : v.localDegree = 1
  · have aux (x : Fˣ) (r : ℝ) (hr : 0 ≤ r) (e : algebraMap ℝ _ r = (x:F)) :
        m.atV j x * (ρ x) ^ parity v m = (‖(x:F)‖:ℂ) ^ parity v m := by
      rw [root x (algebraMap ℝ _ (r ^ (N:ℝ)⁻¹))
        (by rw [←map_pow, Real.rpow_inv_natCast_pow hr p.ne',e]), one_mul,
        ← e,AlgHom.commutes,norm_algebraMap',Real.norm_of_nonneg hr]
      rfl
    obtain ⟨r,e⟩ := (v.isReal_iff_bijective.mp (v.localDegree_eq_one_iff.mp h)).2 (x:F)
    rcases le_total 0 r with hr|hr
    · exact aux x r hr e
    have t : m.atV j (-1) * (-1) ^ parity v m = 1 := by
      have s : m.atV j (-1) ^ 2 = 1 := by rw [← map_pow,neg_one_sq,map_one]
      rcases sq_eq_one_iff.mp s with s|s <;> simp [parity,h,s]
    have l := aux (-1*x) (-r) (by linarith) (by rw [map_neg,e]; simp)
    rwa [map_mul,Units.val_mul,map_mul,Units.val_neg,Units.val_one,map_neg,map_one,
      mul_pow,mul_mul_mul_comm,t,one_mul,neg_one_mul,norm_neg] at l
  · let e := v.equivComplex (mt v.localDegree_eq_one_iff.mpr h)
    obtain ⟨a,t⟩ := IsAlgClosed.exists_pow_nat_eq (e x) p
    rw [root x (e.symm a) (by rw [←map_pow,t,e.symm_apply_apply])]
    simp [parity,h]

private def arg (s : ℂ) := (v.localDegree * s + parity v m) / 2

private lemma factor (s : ℂ) :
    (v.localDegree:ℂ) * ((d v:ℂ) ^ (-(arg v m s)) * Complex.Gamma (arg v m s)) =
      m.factor j s := by
  by_cases h : v.localDegree = 1
  · by_cases t : m.atV j (-1) = 1 <;>
      simp [Ray.factor,pos,neg,parity,h,t,d,arg,Complex.Gammaℝ_def,neg_div]
    left; ring_nf
  · have hd := v.localDegree_eq_two_iff.mpr (mt v.localDegree_eq_one_iff.mpr h)
    have a : arg v m s = s := by simp [arg,hd,parity]
    rw [a]
    simp [Ray.factor,hd,pos,neg,d,Complex.Gammaℝ_mul_Gammaℝ_add_one,Complex.Gammaℂ_def]
    rw [mul_comm _ (2:ℂ),mul_assoc]

private lemma melland (s : ℂ) (x : Fˣ) :
    m.melland j (f v (parity v m)) s x =
      (d v:ℂ) ^ (-(arg v m s)) * kernel (arg v m s) (size v x) := by
  have p := norm_pos_iff.mpr x.ne_zero
  have pd := lt_of_lt_of_le zero_lt_one (d_one v)
  have e : Real.exp (size v x) = d v * ‖(x:F)‖^2 := by
    rw [size,Real.exp_add,Real.exp_log pd, two_mul, Real.exp_add,Real.exp_log p, pow_two]
  have k : Complex.exp (parity v m * Real.log ‖(x:F)‖) = (‖(x:F)‖:ℂ) ^ parity v m := by
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log p]
  rw [Ray.melland,weight,f,mul_assoc, ← mul_assoc (m.atV j x),phase, ← k,
    ← Complex.exp_add, ← Complex.exp_add, Complex.cpow_def_of_ne_zero
      (by exact_mod_cast pd.ne'), ← Complex.ofReal_log pd.le,kernel, e, ← Complex.exp_add]
  rw [show modAt j x = ‖(x:F)‖ ^ v.localDegree from rfl,Real.log_pow,size,arg]
  push_cast
  ring_nf

lemma exists_wave [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    (D : Standard.Differentials K) : Nonempty (m.Wave D j) := by
  obtain ⟨ν,hn,hn'⟩ := haar v v.localDegree (by exact_mod_cast v.localDegree_pos)
  let μ := Measure.addHaar (G:=F)
  obtain ⟨c,hc⟩ := fourier v μ (show parity v m ≤ 1 by unfold parity; split <;> decide)
  obtain ⟨g,ig,hg⟩ := dom v μ (parity v m)
  refine ⟨{
    f := f v (parity v m)
    μ := μ, ν := ν
    scalar := c
    g := g
    haar := TranslationHaar.of_measurable (fun g ↦ measurable_const_add g)
      (map_add_left_eq_self μ)
    haar' := TranslationHaar.of_measurable (fun g ↦ measurable_const_mul g)
      (map_mul_left_eq_self ν)
    cont := show Continuous (f v _) by
      have := v.isometry_complexCompletion.continuous
      unfold f; fun_prop
    int_g := ig
    dom := hg
    zero := ?_
    pos := ?_
    fourier := ?_
    mellin := ?_
    μ_reg := False.elim
    ν_reg := False.elim
    scalar_reg := False.elim
    f_reg := False.elim
    g_reg := False.elim
    abs_reg := False.elim }⟩
  · intro h
    have t : m.atV j (-1) = 1 := by
      change m.χ _ = _
      rw [h]
      rfl
    change f v _ 0 = _
    simp [f,parity,t]
  · intro h
    have e : parity v m = 0 := by
      change f v _ 0 ≠ 0 at h
      contrapose! h
      simp [f, zero_pow h]
    rw [e]
    refine ⟨show f v 0 0 = 1 by simp [f], ?_⟩
    intro (x : F)
    exact ⟨Real.exp (-d v * ‖x‖^2),by positivity,by simp [f]⟩
  · intro y
    rw [show m.twist D j = 1 from rfl,Units.val_one,one_mul]
    exact hc y
  · intro s hs
    change Integrable (fun x : Fˣ => m.melland j _ s x) ν ∧
      ∫ x : Fˣ, m.melland j _ s x ∂ν = _
    simp_rw [melland]
    have p : 0 < (arg v m s).re := by
      have hv := v.localDegree_pos
      have : 0 < s.re := by linarith
      simp [arg]
      positivity
    obtain ⟨k,l⟩ := gamma _ p
    have i : Integrable (kernel (arg v m s)) (ν.map (size v)) := by
      rw [hn']
      exact k.smul_measure ENNReal.coe_ne_top
    have me := (cont_size v).measurable.aemeasurable (μ:=ν)
    refine ⟨(i.comp_aemeasurable me).const_mul _, ?_⟩
    rw [integral_const_mul, ← integral_map me i.aestronglyMeasurable,
      hn',integral_smul_nnreal_measure,l, ← factor]
    rw [NNReal.smul_def, NNReal.coe_natCast, Complex.real_smul,Complex.ofReal_natCast]
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray.ArchTest
