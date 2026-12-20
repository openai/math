module
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Process

/-! Translation of Gaussian space via tilting and large-deviation inequalities. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.M.Gauss

open ProbabilityTheory MeasureTheory Real Set

namespace Model

variable {ι : Type*} (S : Model ι) (X : RV ι)

/-- Translation by covariance with `X`. -/
def shift (ω : Sample ι) (i : ι) : ℝ :=
  ω i + S.c (coord i) X

@[fun_prop]
lemma shift_meas : Measurable (S.shift X) := by
  unfold shift
  fun_prop

@[simp] lemma eval_shift (Y : RV ι) (ω : Sample ι) :
    Y (S.shift X ω) = Y ω + S.c Y X := by
  induction Y using RV.induction with
  | coord => rfl
  | zero => simp
  | add Y Z h k => rw [RV.add_eval, h, k, RV.add_eval, c_add_left]; ring
  | smul r Y h => rw [RV.smul_eval, h, RV.smul_eval, c_smul_left, mul_add]

/-- Translation law = tilt by `X`, by MGFs on finite linear forms. -/
lemma shift_law :
    S.P.map (S.shift X) = S.P.tilted (fun ω => 1 * X ω) := by
  have := isProbabilityMeasure_tilted ((S.normal X).exp_int 1)
  apply sample_ext_RV
  intro Y
  rw [Measure.map_map Y.measurable (S.shift_meas X),
    show (Y : Sample ι → ℝ) ∘ S.shift X = _ from funext (S.eval_shift X Y)]
  apply map_eq_mgf (by fun_prop) (by fun_prop)
  · intro t
    rw [mgf_add_const, mgf_eq]
    positivity
  intro t
  rw [mgf_add_const, mgf_eq, tilted_mgf]
  rw [one_smul]
  change _ = mgf ((X + t • Y : RV ι) : Sample ι → ℝ) S.P 1 / _
  rw [mgf_eq, mgf_eq, ← exp_add, ← exp_sub]
  congr 1
  simp only [c_add_left, c_add_right, c_smul_left, c_smul_right, S.symm X Y]
  ring

variable {A : Set (Sample ι)}

lemma prob_shift (h : MeasurableSet A) :
    S.P.real (S.shift X ⁻¹' A) =
      ∫ ω in A, exp (X ω - S.c X X / 2) ∂S.P := by
  rw [measureReal_def, ← Measure.map_apply (S.shift_meas X) h, S.shift_law,
    tilted_mul_apply_eq_ofReal_integral_mgf' h, mgf_eq, one_pow, mul_one]
  simp_rw [one_mul, ← exp_sub]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun ω => (exp_pos _).le))

/-- Cost an event by its pullback, via likelihood lower bound. -/
lemma upper {B : Set (Sample ι)} {u : ℝ} (h : MeasurableSet A)
    (high : ∀ ω ∈ A, S.c X X / 2 - X ω ≤ u)
    (inc : ∀ ω, S.shift X ω ∈ A → ω ∈ B) :
    S.P.real A ≤ exp u * S.P.real B := by
  rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  calc
    exp (-u) * S.P.real A = ∫ _ in A, exp (-u) ∂S.P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ S.P.real (S.shift X ⁻¹' A) := by
      rw [S.prob_shift X h]
      refine setIntegral_mono_on (integrableOn_const ..) ?_ h
        (fun ω hw => exp_le_exp.mpr (by linarith [high ω hw]))
      simp_rw [exp_sub]
      apply Integrable.integrableOn
      apply Integrable.div_const
      simpa using (S.normal X).exp_int 1
    _ ≤ _ := measureReal_mono (fun ω => inc ω)

/-- Lower bound for probability of a translated event. -/
lemma lower {B : Set (Sample ι)} {u : ℝ} (h : MeasurableSet A)
    (low : ∀ ω ∈ A, u ≤ -(S.c X X / 2) - X ω)
    (inc : ∀ ω ∈ A, S.shift X ω ∈ B) :
    exp u * S.P.real A ≤ S.P.real B := by
  rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
  refine S.upper (-X) h (fun ω hw => ?_) ?_
  · simp
    linarith [low ω hw]
  · intro ω hw
    have e : S.shift X (S.shift (-X) ω) = ω := by ext; simp [shift]
    exact e ▸ inc _ hw

lemma chernoff {u : ℝ} (high : ∀ ω ∈ A, S.c X X / 2 - X ω ≤ u) :
    S.P.real A ≤ exp u := by
  let E := {ω | S.c X X / 2 - X ω ≤ u}
  refine (measureReal_mono (show A ⊆ E from fun ω => high ω)).trans ?_
  simpa using S.upper X (A := E) (B := univ) (u := u)
    (measurableSet_le (by fun_prop) (by fun_prop)) (fun _ h => h) (by simp)

lemma chernoff_at {a v : ℝ} (a0 : 0 ≤ a) (v0 : 0 < v)
    (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ X ω) :
    S.P.real A ≤ exp (-a ^ 2 / (2 * v)) := by
  refine S.chernoff ((a / v) • X) (fun ω hw => ?_)
  simp only [c_smul_left, c_smul_right, RV.smul_eval]
  calc
    _ ≤ a / v * (a / v * v) / 2 - a / v * a := by gcongr; exact high ω hw
    _ = _ := by field_simp; ring

lemma chernoff_abs {a v : ℝ} (a0 : 0 ≤ a) (v0 : 0 < v)
    (var : S.c X X ≤ v) (high : ∀ ω ∈ A, a ≤ |X ω|) :
    S.P.real A ≤ 2 * exp (-a ^ 2 / (2 * v)) := by
  rw [two_mul]
  have h : A ⊆ {ω | a ≤ X ω} ∪ {ω | a ≤ (-X) ω} :=
    fun ω hw => le_sup_iff.mp (high ω hw)
  refine (measureReal_mono h).trans ((measureReal_union_le ..).trans ?_)
  exact add_le_add
    (S.chernoff_at X a0 v0 var (fun _ h => h))
    (S.chernoff_at (-X) a0 v0 (by simpa) (fun _ h => h))

end Model
end OAI.NumberTheory.HeckeWeil.M.Gauss
