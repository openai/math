module

public import OAI.NumberTheory.HeckeWeil.Window.PlaneStrip
public import OAI.NumberTheory.HeckeWeil.Window.FoldMap
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Integrate by rays

Plane integrals in (vertical r, angle x) coordinates, also log slope;
and on an individual angular cell.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Set

open MeasureTheory Real

private lemma ae_ne : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]

private lemma slice {r : ℝ} (hr : r ≠ 0) (f : Orb) :
    ∫ x, |r| * f (ray r x) = ∫ w, f !₂[w, r] := by
  unfold ray
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun w => f !₂[w, r]) r,
    smul_eq_mul, abs_inv, mul_inv_cancel_left₀ (abs_ne_zero.mpr hr)]

lemma integrable_ray {f : Orb} (hm : Measurable f) (hf : Integrable f) :
    Integrable (fun z : ℝ × ℝ => |z.1| * f (ray z.1 z.2)) (volume.prod volume) := by
  have hi : Integrable (fun z : ℝ × ℝ => f !₂[z.1, z.2]) (volume.prod volume) :=
    (volume_plane.integrable_comp hm.aestronglyMeasurable).mpr hf
  rw [integrable_prod_iff]
  swap
  · exact (measurable_fst.norm.mul (hm.comp continuous_ray.measurable)).aestronglyMeasurable
  constructor
  · filter_upwards [hi.prod_left_ae, ae_ne] with r i ne
    exact (i.comp_mul_left' ne).const_mul _
  · refine hi.norm.integral_prod_right.congr ?_
    filter_upwards [ae_ne] with r ne
    simpa [abs_mul] using (slice ne (fun z => ‖f z‖)).symm

lemma integral_ray {f : Orb} (hm : Measurable f) (hf : Integrable f) :
    ∫ z, f z = ∫ x, ∫ r, |r| * f (ray r x) := by
  have hi : Integrable (fun z : ℝ × ℝ => f !₂[z.1, z.2]) (volume.prod volume) :=
    (volume_plane.integrable_comp hm.aestronglyMeasurable).mpr hf
  have eq : ∫ z, f z = ∫ z : ℝ × ℝ, f !₂[z.1, z.2] ∂volume.prod volume := by
    simpa only [volume_plane.map_eq] using!
      integral_map (μ := volume) volume_plane.measurable.aemeasurable hm.aestronglyMeasurable
  rw [eq, integral_prod_symm _ hi,
    ← integral_prod_symm _ (integrable_ray hm hf), integral_prod _ (integrable_ray hm hf)]
  exact integral_congr_ae (ae_ne.mono fun r ne => (slice ne f).symm)

/-- Positive half-plane integration leaves this integral on each angle (Jacobian r). -/
def rayIntegral (f : Orb) (x : ℝ) := ∫ r in Ioi 0, r * f (ray r x)

lemma integrable_integral_pos_ray {f : Orb} (hm : Measurable f) (hf : Integrable f)
    (hs : ∀ z : Plane, z 1 ≤ 0 → f z = 0) :
    Integrable (rayIntegral f) ∧ ∫ z, f z = ∫ x, rayIntegral f x := by
  have eq : rayIntegral f = fun x => ∫ r, |r| * f (ray r x) := by
    ext x
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun r hr => show |r| * f (ray r x) = 0 by rw [hs (ray r x) (le_of_not_gt hr), mul_zero])]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
    rw [abs_of_pos (show 0 < r from hr)]
  rw [eq]
  exact ⟨(integrable_ray hm hf).integral_prod_right, integral_ray hm hf⟩

lemma rayIntegral_log (f : Orb) (x) :
    rayIntegral f x = ∫ s, exp (-s) ^ 2 * f (ray (exp (-s)) x) := by
  have e : (fun s => exp (-s)) '' univ = Ioi 0 := by
    ext r
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨by rintro ⟨s, rfl⟩; exact exp_pos _, fun hr => ⟨-log r, by simp [exp_log hr]⟩⟩
  unfold rayIntegral
  rw [← e, integral_image_eq_integral_abs_deriv_smul (f := fun s => exp (-s))
    (f' := fun s => exp (-s) * -1) .univ
    (fun s _ => ((hasDerivAt_id' s).neg.exp).hasDerivWithinAt)
    ((exp_injective.comp neg_injective).injOn)]
  simp [abs_of_pos, exp_pos, pow_two, mul_assoc]

namespace Cell

variable (c : Cell)

lemma injective : Function.Injective c.coord :=
  fun _ _ h => mul_left_cancel₀ c.slope (add_left_cancel h)

lemma deriv (x) : HasDerivAt c.coord c.b x := by
  simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul c.b).const_add c.a

@[fun_prop] lemma continuous_coord : Continuous c.coord :=
  continuous_iff_continuousAt.mpr fun x => (c.deriv x).continuousAt

lemma measurableSet_interval : MeasurableSet c.interval :=
  measurableSet_Ioo.image_of_continuousOn_injOn c.continuous_coord.continuousOn c.injective.injOn

lemma integral_interval (g : ℝ → ℝ) :
    ∫ x in c.interval, g x = ∫ y in cell, |c.b| * g (c.coord y) := by
  rw [cell, integral_Icc_eq_integral_Ioo]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x _ => (c.deriv x).hasDerivWithinAt) c.injective.injOn g

lemma integrableOn_cell {g : ℝ → ℝ} (hi : Integrable g) :
    IntegrableOn (fun y => |c.b| * g (c.coord y)) cell :=
  (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun x _ => (c.deriv x).hasDerivWithinAt) c.injective.injOn g).mp hi.integrableOn

end Cell

/-- Lower bound for a positive angular integral by selected-cell contributions,
each with its mass as lower weight. -/
lemma Fold.lower (F : Fold) {f : Fin F.n → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) cell) (hg : Integrable g) (gn : ∀ x, 0 ≤ g x)
    (h : ∀ i, ∀ y ∈ cell, density ((F.chart i).coord y) * f i y ≤ g ((F.chart i).coord y)) :
    ∑ i, F.mass i * (∫ y in cell, f i y) ≤ ∫ x, g x := by
  refine le_trans ?_ (setIntegral_le_integral (s := ⋃ i, (F.chart i).interval)
    hg (.of_forall gn))
  rw [integral_iUnion_fintype (fun i => (F.chart i).measurableSet_interval)
    F.disjoint (fun _ => hg.integrableOn)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Cell.integral_interval, ← integral_const_mul]
  refine setIntegral_mono_on ((hf i).integrable.const_mul _) ((F.chart i).integrableOn_cell hg)
    measurableSet_Icc (fun y hy => ?_)
  rcases le_total 0 (f i y) with k | k
  · refine (mul_le_mul_of_nonneg_right (F.mass_le i y hy) k).trans ?_
    rw [Cell.jac, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i y hy) (abs_nonneg _)
  exact (mul_nonpos_of_nonneg_of_nonpos (F.mass_nonneg _) k).trans
    (mul_nonneg (abs_nonneg _) (gn _))

end OAI.NumberTheory.HeckeWeil.Win.Phys
