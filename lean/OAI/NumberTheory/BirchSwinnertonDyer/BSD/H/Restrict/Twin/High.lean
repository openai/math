module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Effects
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Gaussian


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2 ProbabilityTheory
open H2.IsExpense

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V : Type} {wt : V → ℝ}
variable {A : Body X wt} {B : Body Y wt} (T : Twin A B)

private lemma mini_reply (A : Body X wt) (c z) : A.mini ∅ c z = reply A.h c := by
  unfold Body.mini reply
  congr 1; funext
  rw [expense, bid, aug_empty]

lemma reply_lift {c} (hc : Bound 0 c) :
    reply B.h (T.lift c) = T.lift (reply A.h c) := by
  simpa only [mini_reply] using T.prox ∅ hc (Bound.refl _)

variable [CompleteSpace X] [CompleteSpace Y] {f : Score X}

omit [CompleteSpace Y] in
lemma price {σ : ℝ} (hf : f.Bounded) (hσ : 0 < σ) (he : f.inner f = σ^2) (t) :
    B.cost ((T.G f).level t) = (gaussianPDFReal 0 1 (t/σ) / σ).toNNReal •
      B.h (T.lift (A.point f)) := by
  have hx : dist 0 (A.point f) = σ :=
    (sq_eq_sq₀ dist_nonneg hσ.le).mp ((A.norm_sq_point hf.l2).trans he)
  rw [G,Body.cost, B.χ_level]
  apply B.ar.isExpense.gaussian_threshold (T.lift _) σ hσ
  · rw [T.norm_lift, hx]
  · rw [T.gaussian,hx]
  · intro a _
    rw [← T.lift_scale, ← A.point_scale hf.l2, T.reply_lift (A.bound_point (hf.scale _))]
    simp only [T.gaussian, T.norm_lift]

lemma gaussian_degree {σ : ℝ} (hf : f.Bounded) (hσ : 0 < σ) (he : f.inner f = σ^2) (t) :
    (T.G f).deg ((T.G f).level t) = σ * gaussianPDFReal 0 1 (t/σ) := by
  have hx : dist 0 (A.point f) = σ :=
    (sq_eq_sq₀ dist_nonneg hσ.le).mp ((A.norm_sq_point hf.l2).trans he)
  rw [G,B.deg_score,B.χ_level, pair_comm]
  have h := pair_threshold (scale σ⁻¹ (T.lift (A.point f))) (t/σ)
  rw [gaussian_normalize hσ (by rw [T.gaussian,hx]), gaussian_tail_first,
    threshold_scale _ (by positivity), pair_scale_right (by positivity)] at h
  rw [show t/σ/σ⁻¹ = t by field_simp] at h
  rwa [inv_mul_eq_iff_eq_mul₀ hσ.ne'] at h

theorem cost_high {M : ℝ} (hf : f.Bounded) (hc : A.Cheap f M)
    (hp : 0 < f.inner f) (t : ℝ) :
    B.cost ((T.G f).level t) ≤
      ↑((T.G f).deg ((T.G f).level t) / f.inner f * f.trace * M) := by
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, 0 < σ ∧ f.inner f = σ^2 :=
    ⟨_,Real.sqrt_pos.mpr hp,(Real.sq_sqrt hp.le).symm⟩
  rw [T.price hf hσ he,T.gaussian_degree hf hσ he, he]
  refine (Cost.smul_le ((T.height _).trans hc) _).trans ?_
  have hr := div_nonneg (gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero).le hσ.le
  rw [Cost.nn_smul_coe hr]
  exact le_of_eq (congrArg WithTop.some (by field_simp))

omit [CompleteSpace Y] in
theorem cost_high_crude {M : ℝ} (hf : f.Bounded) (hc : A.Cheap f M)
    (hM : 0 ≤ M) (t : ℝ) :
    B.cost ((T.G f).level t) ≤ ↑(√(size (⊤ : X)) * M) := by
  by_cases hz : A.point f = 0
  · have h : B.cost ((T.G f).level t) = 0 := by
      simp [G,hz]
      split <;> simp [Body.cost,B.ar.map_shift,B.ar.zero]
    rw [h, ← WithTop.coe_zero, WithTop.coe_le_coe]; positivity
  obtain ⟨σ,hσ,he⟩ : ∃ σ : ℝ, 0 < σ ∧ dist 0 (A.point f) = σ :=
    ⟨_, dist_pos.mpr (Ne.symm hz), rfl⟩
  have htr : f.trace ≤ √(size (⊤ : X)) * σ := by
    have h := (abs_le.mp (abs_vol_sub_le (A.point f) 0)).2
    rwa [vol_zero,sub_zero,A.vol_point hf.l2,A.mass_eq,dist_comm,he] at h
  rw [T.price hf hσ (by rw [← he,A.norm_sq_point hf.l2])]
  refine (Cost.smul_le ((T.height _).trans hc) _).trans ?_
  have hr := div_nonneg (gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero).le hσ.le
  rw [Cost.nn_smul_coe hr, WithTop.coe_le_coe, ←mul_assoc]
  gcongr
  calc
    _ ≤ (gaussianPDFReal 0 1 (t/σ) / σ) * (√(size (⊤ : X)) * σ) :=
      mul_le_mul_of_nonneg_left htr hr
    _ = gaussianPDFReal 0 1 (t/σ) * √(size (⊤ : X)) := by field_simp
    _ ≤ _ := by
      apply mul_le_of_le_one_left (by positivity)
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine (mul_le_of_le_one_left (Real.exp_pos _).le ?_).trans ?_
      · apply inv_le_one_of_one_le₀
        apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
        linarith [Real.two_le_pi]
      · rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
