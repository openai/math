module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Flurry inversion on the torus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc

open Filter Set MeasureTheory Complex
open scoped Real
open scoped Topology ComplexConjugate


open UnitAddTorus Polar

def turn : Row ℤ →+ Row ℤ where
  toFun v := ![-v 1,v 0]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' a b := by ext i; fin_cases i <;> simp [add_comm]

lemma turn_turn (v) : turn (turn v) = -v := by
  ext i; fin_cases i <;> simp [turn]

/-- Fourier monomial with the determinant convention. -/
def wave (v : Row ℤ) : C(Tor, ℂ) :=
  mFourier (turn v)

lemma wave_norm (v) : ‖wave v‖ = 1 := mFourier_norm

lemma wave_zero : wave 0 = 1 := by rw [wave,map_zero,mFourier_zero]

lemma wave_add (v w x) : wave (v+w) x = wave v x * wave w x := by
  rw [wave,map_add,mFourier_add]; rfl

lemma wave_proj (v x) :
    wave v (proj x) =
      exp (2 * π * I * (v 0 * (x 1 : ℂ) - v 1 * (x 0 : ℂ))) := by
  simp [wave,mFourier,turn,Fin.prod_univ_two,proj_apply,map_ofNat,← exp_conj,← exp_add]
  congr 1
  ring

lemma wave_at_zero (v) : wave v 0 = 1 := by
  simpa using wave_proj v 0

lemma wave_at_add (v x y) : wave v (x+y) = wave v x * wave v y := by
  obtain ⟨x,rfl⟩ := proj_surjective x
  obtain ⟨y,rfl⟩ := proj_surjective y
  rw [← map_add, wave_proj, wave_proj, wave_proj, ← exp_add]
  congr 1
  simp only [Pi.add_apply,ofReal_add]
  ring

lemma wave_norm_at (v x) : ‖wave v x‖ = 1 := by
  simp [wave,mFourier,fourier_apply]

lemma wave_neg (v x) : wave (-v) x = (wave v x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← wave_add,neg_add_cancel,wave_zero]; rfl)

lemma wave_at_neg (v x) : wave v (-x) = (wave v x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← wave_at_add,neg_add_cancel,wave_at_zero])

lemma wave_spot {D : ℕ} [NeZero D] (M : Label D) (P) (v) :
    wave (-v) (spot M P) = flash M P v := by
  change wave (-v) (mark D (display M P)) = frost (display M P) (tile D v)
  rw [← tile_reprTile (display M P), mark_cast, wave_proj, frost_cast]
  simp [box]
  congr 1
  ring

private lemma wave_nontrivial {v} (hv : v ≠ 0) : ∃ x, wave v x = -1 := by
  by_cases h : v 0 = 0
  · have k : v 1 ≠ 0 := fun e => hv (funext fun i => by fin_cases i <;> assumption)
    refine ⟨proj ![-(1:ℝ)/(2*v 1),0],?_⟩
    rw [wave_proj, ← exp_pi_mul_I]
    congr 1
    simp
    field_simp [show (v 1 : ℂ) ≠ 0 by exact_mod_cast k]
  · refine ⟨proj ![0,(1:ℝ)/(2*v 0)],?_⟩
    rw [wave_proj, ← exp_pi_mul_I]
    congr 1
    simp
    field_simp [show (v 0 : ℂ) ≠ 0 by exact_mod_cast h]

lemma wave_mean {v} (hv : v ≠ 0) : ∫ x, wave v x = 0 := by
  obtain ⟨p,hp⟩ := wave_nontrivial hv
  have e := integral_add_left_eq_self (μ:=volume) (wave v) p
  simp_rw [wave_at_add,hp] at e
  rw [integral_const_mul] at e
  linear_combination -e/2

/-- Coefficient: integral against the opposite character. -/
def cf (f : Tor → ℂ) (v : Row ℤ) := ∫ x, f x * wave (-v) x

variable {f g : Tor → ℂ}

lemma i_test (hi : Integrable f) (g : C(Tor,ℂ)) :
    Integrable (fun x => f x * g x) :=
  integrableOn_univ.mp ((integrableOn_univ.mpr hi).mul_continuousOn g.continuous.continuousOn
    isCompact_univ)

def tester (hi : Integrable f) : C(Tor,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, f x * g x
      map_add' g k := by
        simp_rw [ContinuousMap.add_apply,mul_add]
        exact integral_add (i_test hi _) (i_test hi _)
      map_smul' c g := by
        simp_rw [ContinuousMap.smul_apply,mul_smul_comm,integral_smul]
        rfl }
    (∫ x, ‖f x‖)
    (fun g => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hi.norm.mul_const _) (.of_forall fun x => by
        change ‖f x * g x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _)))

lemma cf_sub (hf : Integrable f) (hg : Integrable g) (v) :
    cf (fun x => f x - g x) v = cf f v - cf g v := by
  simp_rw [cf,sub_mul]
  exact integral_sub (i_test hf _) (i_test hg _)

lemma cf_factor (c : ℂ) (f : Tor → ℂ) (v) :
    cf (fun x => c * f x) v = c * cf f v := by
  simp_rw [cf,mul_assoc,integral_const_mul]

lemma cf_shift (f : Tor → ℂ) (p : Tor) (v) :
    cf (fun x => f (x-p)) v = cf f v * wave (-v) p := by
  unfold cf
  rw [← integral_add_right_eq_self _ p]
  simp_rw [add_sub_cancel_right,wave_at_add,← mul_assoc,integral_mul_const]

lemma continuous_int (g : C(Tor,ℂ)) : Integrable g :=
  integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ)

private lemma test_wave (g : C(Tor,ℂ)) (v) :
    tester (continuous_int (wave (-v))) g = cf g v := by
  change ∫ x, wave (-v) x * g x = _
  unfold cf
  simp [mul_comm]

private lemma test_zero (hi : Integrable f) (hc : ∀ v, cf f v = 0) :
    tester hi = 0 := by
  have d : Dense ((Submodule.span ℂ (range (mFourier (d:=Fin 2)))) : Set C(Tor,ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top
  refine ContinuousLinearMap.ext_on d ?_
  rintro _ ⟨v,rfl⟩
  have eq : mFourier v = wave (-turn v) := by rw [wave,map_neg,turn_turn,neg_neg]
  rw [eq]
  exact hc (turn v)

lemma zero_if (hi : Integrable f) (h0 : ContinuousAt f 0)
    (hc : ∀ v, cf f v = 0) : f 0 = 0 := by
  rw [← norm_eq_zero]
  apply le_antisymm _ (norm_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U,hu,hop,hx⟩ := mem_nhds_iff.mp (h0 (Metric.ball_mem_nhds _ hε))
  obtain ⟨g,hg,hg0,hn⟩ := exists_continuous_zero_one_of_isClosed hop.isClosed_compl
    (isClosed_singleton (X:=Tor)) (disjoint_singleton_right.mpr (not_not.mpr hx))
  have gi : Integrable g :=
    integrableOn_univ.mp (g.continuous.continuousOn.integrableOn_compact isCompact_univ)
  have gp : 0 < ∫ x, g x := integral_pos_of_integrable_nonneg_nonzero
    g.continuous gi (fun x => (hn x).1) (x:=0) (by rw [hg0 rfl]; simp)
  let k : C(Tor,ℂ) := ⟨fun x => g x,by fun_prop⟩
  have htest : ∫ x, f x * (g x : ℂ) = 0 := by
    change tester hi k = 0
    rw [test_zero hi hc]; rfl
  rw [zero_add]
  apply le_of_mul_le_mul_right _ gp
  have e : f 0 * (↑(∫ x, g x) : ℂ) =
      ∫ x, f 0 * (g x : ℂ) - f x * (g x : ℂ) := by
    rw [integral_sub,htest,sub_zero,integral_const_mul,integral_complex_ofReal]
    · exact gi.ofReal.const_mul _
    · exact i_test hi k
  have en := congrArg norm e
  rw [norm_mul,norm_real,Real.norm_of_nonneg gp.le] at en
  rw [en,← integral_const_mul]
  refine norm_integral_le_of_norm_le (gi.const_mul _) (.of_forall fun x => ?_)
  rw [← sub_mul, norm_mul, norm_real, Real.norm_of_nonneg (hn x).1]
  by_cases hx : x ∈ U
  · rw [← dist_eq_norm,dist_comm]
    exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp (hu hx)).le (hn x).1
  · rw [hg hx]
    simp

lemma inversion_sum (hi : Integrable f) (h0 : ContinuousAt f 0)
    (hc : Summable (cf f)) : HasSum (cf f) (f 0) := by
  obtain ⟨g,hg⟩ : Summable (fun v => cf f v • wave v) :=
    hc.norm.of_norm_bounded fun v => by rw [norm_smul,wave_norm,mul_one]
  have eq (v) : cf g v = cf f v := by
    have t := (tester (continuous_int (wave (-v)))).hasSum hg
    simp_rw [map_smul,test_wave] at t
    apply t.unique
    have w (u) : cf (wave u) v = ∫ x, wave (u-v) x := by
      simp [cf,sub_eq_add_neg,wave_add]
    simp_rw [w]
    convert! hasSum_single (f:=fun b => cf f b • ∫ x, wave (b-v) x)
      v (fun u hu => by rw [wave_mean (sub_ne_zero.mpr hu),smul_zero]) using 1
    simp [wave_zero]
  have e0 : f 0 = g 0 :=
    sub_eq_zero.mp (zero_if (hi.sub (continuous_int g))
      (h0.sub g.continuous.continuousAt)
      (fun v => (cf_sub hi (continuous_int g) v).trans (sub_eq_zero.mpr (eq v).symm)))
  rw [e0]
  simpa [wave_at_zero] using (ContinuousMap.evalCLM ℂ 0).hasSum hg

lemma inversion (hi : Integrable f) (h0 : ContinuousAt f 0)
    (hc : ∃ y, HasFlurry (cf f) y) : HasFlurry (cf f) (f 0) := by
  obtain ⟨_,ι,_,_,r,h⟩ := hc
  let w (i : ι) := wave (-r i)
  let g := avg w
  have g0 : g 0 = 1 := by
    change ContinuousMap.evalCLM ℝ 0 (avg w) = 1
    rw [map_avg]
    simp [w,wave_at_zero]
  have e (v) : cf (fun x => f x * g x) v = avg (fun i => cf f (v+r i)) := by
    rw [show cf (fun x => f x * g x) v =
      (tester (i_test hi (wave (-v)))).restrictScalars ℝ (avg w) from integral_congr_ae (.of_forall fun x =>
        mul_right_comm ..)]
    rw [map_avg]
    apply avg_congr
    intro i
    change ∫ x, f x * wave (-v) x * wave (-r i) x = _
    simp_rw [cf,neg_add,wave_add,mul_assoc]
  apply HasFlurry.of_avg r
  rw [← funext e]
  simpa only [g0,mul_one] using
    inversion_sum (i_test hi g) (h0.mul g.continuous.continuousAt)
      ((h.congr_fun e).summable)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.FiberCalc
