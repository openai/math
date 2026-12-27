module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Pair laws from nonnegative combinations

Finite Borel measures in the plane are determined by the laws of
nonnegative combinations if the first marginal has all exponential
moments. We use analyticity in the first Fourier variable.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR

open MeasureTheory Set Filter Topology

private noncomputable def twist (μ : Measure (ℝ × ℝ)) (b : ℝ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (z * x.1 + (b * x.2 : ℂ) * Complex.I) ∂μ

private lemma diff_twist {μ : Measure (ℝ × ℝ)}
    (he : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x.1)) μ)
    (b : ℝ) : Differentiable ℂ (twist μ b) := by
  let F (z : ℂ) (x : ℝ × ℝ) := Complex.exp (z * x.1 + (b * x.2 : ℂ) * Complex.I)
  have e (z : ℂ) (x : ℝ × ℝ) : ‖F z x‖ = Real.exp (z.re * x.1) := by
    simp [F,Complex.norm_exp]
  intro z
  have hn : Complex.re ⁻¹' Ioo (z.re-1) (z.re+1) ∈ 𝓝 z :=
    Complex.continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := fun z x => F z x * x.1)
    hn (.of_forall fun _ => by unfold F; fun_prop) ?_ (by unfold F; fun_prop) ?_
    ((he (z.re-2)).add (he (z.re+2))) ?_).2.differentiableAt
  · exact (he z.re).mono' (by unfold F; fun_prop) (.of_forall fun x => (e z x).le)
  · refine .of_forall fun x w ⟨hw,kw⟩ => ?_
    rw [norm_mul,e,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ Real.exp (w.re * x.1) * Real.exp |x.1| := by
        gcongr
        linarith [Real.add_one_le_exp |x.1|]
      _ ≤ _ := by
        rw [← Real.exp_add]
        rcases le_total 0 x.1 with h|h
        · rw [abs_of_nonneg h]
          refine le_add_of_nonneg_of_le (by positivity) (Real.exp_le_exp.mpr ?_)
          nlinarith
        · rw [abs_of_nonpos h]
          refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith
  · refine .of_forall fun x w _ => ?_
    dsimp [F]
    simpa only [one_mul] using (((hasDerivAt_id' w).mul_const (x.1 : ℂ)).add_const
      ((b * x.2 : ℂ) * Complex.I)).cexp

theorem planar_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x.1)) μ)
    (he' : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x.1)) ν)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      μ.map (fun x => a * x.1 + b * x.2) = ν.map (fun x => a * x.1 + b * x.2)) :
    μ = ν := by
  let G (ρ : Measure (ℝ × ℝ)) (b a : ℝ) :=
    ∫ x, Complex.exp ((a * x.1 + b * x.2 : ℝ) * Complex.I) ∂ρ
  have hG (ρ : Measure (ℝ × ℝ))
      (hk : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x.1)) ρ) (b : ℝ) :
      AnalyticOnNhd ℝ (G ρ b) univ := by
    have e : G ρ b = twist ρ b ∘ (fun a : ℝ => a * Complex.I) := by
      funext a
      simp only [G,Function.comp_apply,twist]
      refine integral_congr_ae (.of_forall fun x => ?_)
      dsimp
      push_cast
      ring_nf
    rw [e]
    intro a _
    refine ((diff_twist hk b).analyticAt _).restrictScalars.comp ?_
    exact (Complex.ofRealCLM.analyticAt a).mul analyticAt_const
  let p (a b : ℝ) (x : ℝ × ℝ) := a * x.1 + b * x.2
  have e (a b : ℝ) (m : μ.map (p a b) = ν.map (p a b)) :
      G μ b a = G ν b a := by
    have hm := congrArg (fun ρ => ∫ t : ℝ, Complex.exp (t * Complex.I) ∂ρ) m
    unfold p at hm
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)] at hm
    exact hm
  have k (b : ℝ) : G μ b = G ν b := by
    rcases le_total 0 b with hb|hb
    · refine (hG μ he b).eq_of_eventuallyEq (z₀ := (1:ℝ)) (hG ν he' b) ?_
      filter_upwards [Ici_mem_nhds zero_lt_one] with a ha
      exact e a b (h _ _ ha hb)
    · refine (hG μ he b).eq_of_eventuallyEq (z₀ := (-1:ℝ)) (hG ν he' b) ?_
      filter_upwards [Iic_mem_nhds (by norm_num : (-1:ℝ) < 0)] with a ha
      apply e
      have q : p a b = Neg.neg ∘ p (-a) (-b) := by funext x; simp [p,add_comm]
      rw [q, ← Measure.map_map (by fun_prop) (by unfold p; fun_prop),
        ← Measure.map_map (by fun_prop) (by unfold p; fun_prop)]
      rw [show μ.map (p (-a) (-b)) = _ from h _ _ (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  rw [charFunDual_apply, charFunDual_apply]
  have el (x : ℝ × ℝ) : L x = L (1,0) * x.1 + L (0,1) * x.2 := by
    conv_lhs => rw [show x = x.1 • ((1,0) : ℝ × ℝ) + x.2 • ((0,1) : ℝ × ℝ) by ext <;> simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [funext el]
  exact congrFun (k _) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.AR
