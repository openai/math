module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Theta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Standard.Standard

/-!
# Local test functions for Tate's method: specification

A test for a ray character has precise support and moment properties
at almost all places, and the Fourier, growth and Mellin properties below
at all places. We allow an arbitrary scalar on the transform side; this
will avoid computing Gauss sums.

Also here we construct the argument twist: different times local
conductor.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT

open Topology Filter RestrictedProduct

open MeasureTheory
open scoped ComplexConjugate
variable {K : Type} [Field K] [NumberField K] [Places K]

namespace Ray
variable (m : Ray K) (D : Standard.Differentials K)

def twist : ∀ v : Place K, v.Completionˣ
  | .finite v => D.d v * DVR.π v ^ m.exponent v
  | .infinite _ => 1

lemma twist_tail : ∀ᶠ v in cofinite, m.twist D v ∈ U v := by
  apply Place.eventually_cofinite_iff.mpr
  filter_upwards [D.tail,m.unr_tail] with v d u
  rw [twist,(m.exp_zero v).mpr u,pow_zero,mul_one]
  exact (U_finite _ _).mpr d

def b : Ide K := ⟨m.twist D,m.twist_tail D⟩

lemma size_b : logSize (q (m.b D)) = -m.logConductor := by
  let d (v) := modAt (.finite v) (D.d v)
  let p (v) := ((v.q:ℝ)⁻¹) ^ m.exponent v
  have fs : Function.HasFiniteMulSupport d := by
    change ∀ᶠ v in cofinite, d v = 1
    filter_upwards [D.tail] with v hv
    change ‖(D.d v : v.Completion)‖ ^ _ = 1
    rw [hv,one_pow]
  have gs : Function.HasFiniteMulSupport p := by
    change ∀ᶠ v in cofinite, p v = 1
    filter_upwards [m.unr_tail] with v hv
    unfold p; rw [(m.exp_zero _).mpr hv,pow_zero]
  have pd : ∏ᶠ v, d v = |(NumberField.discr K : ℝ)|⁻¹ := D.prod
  have e (v) : modAt (.finite v) ((m.b D) _) = d v * p v := by
    change modAt (.finite v) (D.d v * DVR.π v ^ m.exponent v) = _
    rw [map_mul,map_pow,DVR.mod v (DVR.π v),DVR.ord_pi,zpow_neg,zpow_one]
  have pp (v) : 0 < p v := pow_pos (inv_pos.mpr (by exact_mod_cast v.q_pos)) _
  rw [logSize,modulus_q,Place.finprod_split _ (modAt_finite _),
    finprod_eq_one_of_forall_eq_one (f:=fun v => modAt (.infinite v) (m.b D _))
      (fun v => map_one (modAt (.infinite v))),mul_one,
    finprod_congr e, finprod_mul_distrib fs gs,
    Real.log_mul (finprod_ne_zero (fun _ => (modAt_pos _ _).ne')) (finprod_ne_zero fun v => (pp v).ne'),
    pd,Real.log_inv,Real.log_finprod pp, logConductor]
  simp only [p,Real.log_pow,Real.log_inv,mul_neg,finsum_neg_distrib,neg_add]

def weight (v : Place K) (s : ℂ) (x : v.Completionˣ) : ℂ :=
  Complex.exp (s * Real.log (modAt v x)) * m.atV v x

def melland (v : Place K) (f : v.Completion → ℂ) (s : ℂ) (x : v.Completionˣ) : ℂ :=
  m.weight v s x * f x

lemma cont_weight (v) (s) : Continuous (m.weight v s) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp ((modAt_cont v).log fun x => (modAt_pos v x).ne'))).cexp.mul
    (m.cont_at v)

lemma weight_tail : ∀ᶠ v in cofinite, ∀ (s) (x), x ∈ U v → m.weight v s x = 1 := by
  filter_upwards [modAt_tail,m.tail] with v h g s x hx
  simp [weight,h x hx,g x hx]

lemma weight_prod (s) (x : Ide K) :
    ∏ᶠ v, m.weight v s (x v) = Complex.exp (s * logSize (q x)) * m.χ (q x) := by
  have fs : {v | modAt v (x v) ≠ 1}.Finite := modAt_finite x
  let S := fs.toFinset
  have gs : Function.mulSupport (fun v => Complex.exp (s * Real.log (modAt v (x v)))) ⊆ S :=
    fun v h => fs.mem_toFinset.mpr (fun e => h (by simp [e]))
  rw [logSize,modulus_q,finprod_eq_prod_of_mulSupport_subset (s:=S) (fun v => modAt v (x v)) (by
    exact fun _ h => fs.mem_toFinset.mpr h)]
  unfold weight
  rw [finprod_mul_distrib (S.finite_toSet.subset gs) (m.tail_one x), m.product,
    finprod_eq_prod_of_mulSupport_subset _ gs,Real.log_prod (fun _ _ => (modAt_pos _ _).ne'),
    Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]

/-- A regular place for purposes of test properties. -/
def regular : Place K → Prop
  | .finite v => m.Unr v
  | _ => False

lemma regular_tail : ∀ᶠ v in cofinite, m.regular v := Place.eventually_cofinite_iff.mpr m.unr_tail

/-- Local test function, with local choices of Haar measures. -/
structure Wave (v : Place K) [MeasurableSpace v.Completion]
    [MeasurableSpace v.Completionˣ] where
  f : v.Completion → ℂ
  μ : Measure v.Completion
  ν : Measure v.Completionˣ
  scalar : ℂ
  g : v.Completion → ℂ
  haar : TranslationHaar (· + ·) μ
  haar' : TranslationHaar (· * ·) ν
  cont : Continuous f
  int_g : Integrable g μ
  -- domination on translates
  dom : ∀ x y : v.Completion, ‖x - y‖ ≤ 1 → ‖f x‖ ≤ ‖g y‖
  zero : m.χ = 1 → f 0 = 1
  pos : f 0 ≠ 0 → f 0 = 1 ∧ ∀ x, ∃ r : ℝ, 0 ≤ r ∧ f x = (r:ℂ)
  fourier (y) :
    ∫ x, f x * Standard.ψ v (x*y) ∂μ = scalar * conj (f ((m.twist D v : v.Completion)*y))
  mellin : ∀ s : ℂ, 1 < s.re → Integrable (m.melland v f s) ν ∧
    ∫ x, m.melland v f s x ∂ν = m.factor v s
  μ_reg : m.regular v → μ (O v) = 1
  ν_reg : m.regular v → ν (U v) = 1
  scalar_reg : m.regular v → scalar = 1
  f_reg : m.regular v → f = (O v : Set v.Completion).indicator (fun _ => 1)
  g_reg : m.regular v → g = f
  abs_reg : m.regular v → ∀ s : ℂ, 1 < s.re →
    ∫ x, ‖m.melland v f s x‖ ∂ν = ‖(1:Ray K).factor v s.re‖

namespace Wave

attribute [instance] haar haar'

variable {m D} {v : Place K}
    [MeasurableSpace v.Completion] [MeasurableSpace v.Completionˣ]
    (W : m.Wave D v)

instance : W.μ.IsAddHaarMeasure where
  __ := W.haar.finite
  __ := W.haar.positive
  map_add_left_eq_self := W.haar.map_eq

instance : W.ν.IsHaarMeasure where
  __ := W.haar'.finite
  __ := W.haar'.positive
  map_mul_left_eq_self := W.haar'.map_eq

lemma on_O (h : m.regular v) (x) (hx : x ∈ O v) : W.f x = 1 := by
  rw [W.f_reg h,Set.indicator_of_mem hx]

/-- Scaled Fourier transform integrand. -/
def four (a : v.Completionˣ) (y x : v.Completion) : ℂ :=
  W.f (a*x) * Standard.ψ v (x*y)

lemma norm_four (a : v.Completionˣ) (y x) :
    ‖W.four a y x‖ = ‖W.f (a*x)‖ := by
  rw [four,norm_mul,show ‖Standard.ψ v _‖ = 1 from Standard.phases.norm v _,mul_one]

variable [BorelSpace v.Completion]

lemma int_four (a) (y) : Integrable (W.four a y) W.μ :=
  (int_scale v _ W.int_g a).mono
    ((W.cont.comp (continuous_const.mul continuous_id')).mul
      ((Standard.phases.cont _).comp (continuous_id'.mul continuous_const))).aestronglyMeasurable
    (.of_forall fun x => by rw [W.norm_four]; exact W.dom _ _ (by simp))

lemma four_scale (a : v.Completionˣ) (y) :
    ∫ x, W.four a y x ∂W.μ =
      (modAt v a : ℂ)⁻¹ * (W.scalar * conj (W.f (((m.twist D v / a : _ˣ):v.Completion)*y))) := by
  rw [Units.val_div_eq_div_val,div_mul_eq_mul_div,mul_div_assoc, ← W.fourier]
  rw [← integral_scale v W.μ a (fun z => W.f z * Standard.ψ v (z * _))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ a.ne_zero]
  rfl

omit [BorelSpace v.Completion] in
lemma regular_g (h : m.regular v) {a : v.Completionˣ} (ha : a ∈ U v) :
    (fun x : v.Completion => W.g (a*x)) = (O v : Set v.Completion).indicator (fun _ => 1) := by
  rw [W.g_reg h,W.f_reg h]
  funext x
  by_cases k : x ∈ O v
  · rw [Set.indicator_of_mem k,Set.indicator_of_mem ((O v).mul_mem ha.1 k)]
  · have l : ↑a*x ∉ O v := fun e => k (by simpa using (O v).mul_mem ha.2 e)
    rw [Set.indicator_of_notMem k,Set.indicator_of_notMem l]

lemma regular_g_int (h : m.regular v) {a : v.Completionˣ} (ha : a ∈ U v) :
    ∫ x : v.Completion, W.g (a*x) ∂W.μ = 1 := by
  rw [W.regular_g h ha,integral_indicator (O_open v).measurableSet,setIntegral_const]
  simp [measureReal_def, W.μ_reg h]

lemma regular_g_abs (h : m.regular v) {a : v.Completionˣ} (ha : a ∈ U v) :
    ∫ x : v.Completion, ‖W.g (a*x)‖ ∂W.μ = 1 := by
  change ∫ x, ‖(fun x : v.Completion => W.g (a*x)) x‖ ∂W.μ = _
  rw [W.regular_g h ha]
  simp only [norm_indicator_eq_indicator_norm,norm_one]
  rw [integral_indicator (O_open v).measurableSet,setIntegral_const]
  simp [measureReal_def,W.μ_reg h]

end Wave
end Ray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT
