module
public import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Statement
import OAI.NumberTheory.BSD.RADCOM.ST.Shape.Moment
import OAI.NumberTheory.BSD.RADCOM.ST.RotationFacts
import OAI.NumberTheory.BSD.RADCOM.ST.ZFacts
import Mathlib.NumberTheory.Real.Irrational

/-!
# After Haar: fullness
-/

noncomputable section

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.ST

namespace Shape

variable {G : QGroup} {B : EvalBase} {R : Rotation B G} {a : Nat.Primes → ℤ}

private lemma phase_ne_one (tr : R.Trace a) (p : B.good) (ω : B.Ω p) :
    R.h p ω ≠ 1 := by
  intro e
  have he := tr p ω
  rw [e] at he
  simp only [OneMemClass.coe_one, Quaternion.re_one, mul_one] at he
  apply p.val.property.irrational_sqrt
  exact ⟨(a p : ℚ)/2, by push_cast; linarith⟩

private lemma infinite (haar : R.Haar) (tr : R.Trace a) : Infinite G := by
  rw [← not_finite_iff_infinite]
  intro h
  let U := (Z.g ⁻¹' ({1} : Set G)) ∩ Metric.ball 1 1
  have hop : IsOpen U := ((isOpen_discrete _).preimage Z.continuous_g).inter Metric.isOpen_ball
  obtain ⟨f,hzero,hone,hbound⟩ := exists_continuous_zero_one_of_isClosed hop.isClosed_compl
    (isClosed_singleton (x := (1 : Z G))) (by simp [U])
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1 : Z G) 1)
    intro z hz
    have : z ∈ U := by_contra fun hn => hz (hzero hn)
    exact Metric.ball_subset_closedBall this.2
  have hpos : 0 < ∫ z, f z ∂(kappa G) :=
    integral_pos_of_integrable_nonneg_nonzero f.continuous
      (f.continuous.integrable_of_hasCompactSupport hc)
      (fun z => (hbound z).1)
      (by rw [show f 1 = 1 from hone rfl]; norm_num)
  obtain ⟨n,hn⟩ := ((haar _ f.continuous hc).eventually (lt_mem_nhds hpos)).exists
  have e (p : B.good) (ω) : f (R.θ n ⟨p,ω⟩) = 0 :=
    hzero (fun h => phase_ne_one tr p ω h.1)
  exact hn.ne (by rw [R.integral_window (f.continuous.integrable_of_hasCompactSupport hc)]; simp [e])

private lemma taper {a : ℝ} (ha : a < 1) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, f t ≤ 1) ∧ (∀ t, t ∉ Ioo 0 1 → f t = 0) ∧
      a < ∫ t, f t := by
  let δ := (1-a)/3
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨f,hzero,hone,hbound⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isClosed_compl
    (isClosed_Icc (a := δ) (b := 1-δ))
    (Set.disjoint_left.mpr fun _ h ht => h ⟨lt_of_lt_of_le hδ ht.1, by linarith [ht.2]⟩)
  have hc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1)) fun t ht =>
      Ioo_subset_Icc_self (by_contra fun hn => ht (hzero hn))
  refine ⟨f, f.continuous, fun t => (hbound t).2, fun _ h => hzero h, ?_⟩
  apply lt_of_lt_of_le _ (setIntegral_le_integral (s := Icc δ (1-δ))
    (f.continuous.integrable_of_hasCompactSupport hc) (.of_forall fun t => (hbound t).1))
  rw [setIntegral_congr_fun measurableSet_Icc hone]
  simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Icc, smul_eq_mul, mul_one]
  exact lt_of_lt_of_le (by unfold δ; linarith) (le_max_left _ _)

private def test (f : ℝ → ℝ) (z : Z G) : ℝ := f z.t * 4 * (z.g : ℍ).re ^ 2

private lemma at_prime (tr : R.Trace a) (p : B.good) (n : ℝ) (f : ℝ → ℝ) :
    pWeight p * (∫ ω, test f (R.θ n ⟨p,ω⟩) ∂(B.μ p)) =
    f (logPrime p - n) * (logPrime p * ((a p : ℝ) / p.val.val) ^ 2) := by
  have hpos : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
  rw [← integral_const_mul]
  have e (ω : B.Ω p) :
      pWeight p * test f (R.θ n ⟨p,ω⟩) =
      f (logPrime p - n) * (logPrime p * ((a p : ℝ) / p.val.val) ^ 2) := by
    rw [← tr p ω]
    simp only [pWeight, test, Rotation.θ_t, Rotation.θ_g, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  simp_rw [e]
  simp

private lemma window_le (tr : R.Trace a) (n : ℝ)
    {f : ℝ → ℝ} (hb : ∀ t, f t ≤ 1) (hz : ∀ t, t ∉ Ioo 0 1 → f t = 0)
    (hi : Integrable (test f) (R.window n)) :
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, logPrime p ∈ Ioo n (n+1)) ∧
      (∫ z, test f z ∂(R.window n)) ≤ ∑ p ∈ s, logPrime p * ((a p : ℝ)/p.val)^2 := by
  classical
  let s := (B.bandPrimes n 0 1).filter (fun p : B.good => logPrime p - n ∈ Ioo 0 1)
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_⟩
  · intro _ hp0
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hp0
    obtain ⟨hl,hu⟩ := (Finset.mem_filter.mp hp).2
    change logPrime p ∈ Ioo _ _
    constructor <;> linarith
  rw [Finset.sum_map, R.integral_window hi]
  simp_rw [at_prime tr]
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_le_sum fun p _ => mul_le_of_le_one_left
      (mul_nonneg (logPrime_pos p).le (sq_nonneg _)) (hb _)
  · intro p hp
    rw [hz, zero_mul]
    intro h
    exact hp (Finset.mem_filter.mpr ⟨(B.mem_bandPrimes).mpr (Ioo_subset_Icc_self h), h⟩)

end Shape
open Shape

public theorem shape.{u} : Shape.{u} := by
  intro B G R a haar tr rankin
  have := infinite haar tr
  apply QGroup.full_of_moment
  by_contra! h
  obtain ⟨f, hf, hb, hz, ht⟩ := taper (a := 1 / (4 * G.moment))
    ((div_lt_iff₀ (by linarith)).mpr (by linarith))
  have cont : Continuous (test (G := G) f) := by unfold test; fun_prop
  have hc : HasCompactSupport (test (G := G) f) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (Z.isCompact_t (isCompact_Icc (a := 0) (b := 1)))
    intro z h
    apply Ioo_subset_Icc_self
    by_contra hn
    exact h (by simp [test, hz z.t hn])
  have hlim : 1 < ∫ z, test f z ∂(kappa G) := by
    rw [integral_kappa (cont.integrable_of_hasCompactSupport hc)]
    simp only [test, integral_const_mul]
    rw [integral_mul_const, integral_mul_const, mul_assoc]
    exact (div_lt_iff₀ (by linarith : 0 < 4*G.moment)).mp ht
  obtain ⟨c,hc₁,hc₂⟩ := exists_between hlim
  apply rankin c hc₁
  filter_upwards [((haar _ cont hc).comp tendsto_natCast_atTop_atTop).eventually
    (lt_mem_nhds hc₂)] with n hn
  obtain ⟨s,hs,hle⟩ := window_le tr n hb hz (cont.integrable_of_hasCompactSupport hc)
  exact ⟨s,hs,le_trans (le_of_lt hn) hle⟩

end OAI.NumberTheory.BSD.RADCOM.ST
