module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Column expansions

Reassemble a CLM, in particular a differential, from its values on the axes.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section

open Filter Topology

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : E} {f : E → F} {k : ℕ∞}

lemma CAt.succ_of_hasFDerivAt {L : E → E →L[ℝ] F}
    (hd : ∀ᶠ y in 𝓝 x, HasFDerivAt f (L y) y)
    (h : CAt k L x) : CAt (k + 1) f x := by
  have finite (n : ℕ) (hn : n ≤ k) : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) f x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨L, ⟨_, hd, fun _ h => h⟩, by simpa only [CAt, WithTop.coe_natCast] using h.lower hn⟩
  cases k with
  | top =>
    rw [top_add]
    exact contDiffAt_infty.mpr fun n => (finite n le_top).of_le le_self_add
  | coe n =>
    simpa only [CAt, WithTop.coe_add, WithTop.coe_natCast, WithTop.coe_one] using finite n le_rfl

variable [Axes E ι]

variable (E F) in
/-- Insert a column into a CLM, other columns zero. -/
def columnL (i : ι) : F →L[ℝ] E →L[ℝ] F :=
  ContinuousLinearMap.smulRightL ℝ E F (Axes.coord i)

lemma columnL_apply (i : ι) (y : F) (x : E) : columnL E F i y x = Axes.coord i x • y := rfl

lemma pdpd (hf : CAt 2 f x) (i j : ι) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (axis E i) (axis E j) :=
  pd_clm i (ContinuousLinearMap.apply ℝ F (axis E j)) (hf.fderiv_c le_rfl).diff1

variable [Fintype ι]

lemma sum_columnL (L : E →L[ℝ] F) : ∑ i, columnL E F i (L (axis E i)) = L := by
  ext v
  conv_rhs => rw [← Axes.expansion v]
  rw [sum_apply, map_sum]
  simp only [columnL_apply, map_smul]

lemma sum_columnL_pd (f : E → F) (x : E) :
    ∑ i, columnL E F i (pd i f x) = fderiv ℝ f x :=
  sum_columnL ..

lemma fderiv_columns (f : E → F) :
    fderiv ℝ f = fun x => ∑ i, columnL E F i (pd i f x) :=
  (funext (sum_columnL_pd f)).symm

lemma CAt.of_columns {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {L : D → E →L[ℝ] F} {x : D} (h : ∀ i, CAt k (fun y => L y (axis E i)) x) :
    CAt k L x := by
  rw [← funext fun y => sum_columnL (L y)]
  exact ContDiffAt.sum fun i _ => (h i).clm _

lemma CAt.fderiv_of_pd (h : ∀ i, CAt k (StableAttractors.pd i f) x) : CAt k (fderiv ℝ f) x :=
  .of_columns h

lemma CAt.succ_of_pd (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (h : ∀ i, CAt k (StableAttractors.pd i f) x) :
    CAt (k + 1) f x :=
  .succ_of_hasFDerivAt (hd.mono fun _ hy => hy.hasFDerivAt) (.fderiv_of_pd h)

end

/-! ## Column norms on a coordinate space -/

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_le_sum_columns (L : (ι → ℝ) →L[ℝ] E) : ‖L‖ ≤ ∑ i, ‖L (axis _ i)‖ := by
  conv_lhs => rw [← sum_columnL L]
  refine norm_sum_le_of_le _ fun i _ => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [columnL_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)

lemma norm_le_of_columns {L : (ι → ℝ) →L[ℝ] E} {r : ℝ}
    (h : ∀ i, ‖L (axis _ i)‖ ≤ r) : ‖L‖ ≤ Fintype.card ι * r := by
  simpa using (norm_le_sum_columns L).trans (Finset.sum_le_sum fun i _ => h i)

lemma norm_fderiv_le_of_pd {f : (ι → ℝ) → E} {x} {r : ℝ}
    (h : ∀ i, ‖pd i f x‖ ≤ r) : ‖fderiv ℝ f x‖ ≤ Fintype.card ι * r :=
  norm_le_of_columns h

lemma norm_axis_pi (i : ι) : ‖axis (ι → ℝ) i‖ = 1 := by simp [axis_pi, Pi.norm_single]

lemma norm_pd_le (f : (ι → ℝ) → E) (i x) : ‖pd i f x‖ ≤ ‖fderiv ℝ f x‖ := by
  simpa [pd, norm_axis_pi] using (fderiv ℝ f x).le_opNorm (axis _ i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
