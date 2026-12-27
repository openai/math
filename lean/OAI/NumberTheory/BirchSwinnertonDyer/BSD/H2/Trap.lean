module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Near
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
## Trapping displacement energies

Gap area recovers squared distance iff Near; sorted pair keeps distance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory OrderDual

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X} {r s t : ℝ}


/-- Directed area. Twice integral of forward gaps. -/
def area (x y : X) := 2 * ∫ t in Ioi (0 : ℝ), gap x (shift t y)

lemma area_nonneg (x y : X) : 0 ≤ area x y :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => gap_nonneg _ _)

lemma area_of_le (h : x ≤ y) : area x y = 0 := by
  have hz := setIntegral_congr_fun measurableSet_Ioi (μ := volume)
    (show EqOn (fun t => gap x (shift t y)) (fun _ => 0) (Ioi (0 : ℝ)) from
      fun t ht => gap_of_le (h.trans (le_shift_self (le_of_lt ht) _)))
  simp [area, hz]

@[simp] lemma area_self (x : X) : area x x = 0 := area_of_le le_rfl

@[simp] lemma area_toDual (x y : X) : area (toDual x) (toDual y) = area y x := by
  simp [area, gap_shift_left]

variable [MetricSpace X] [Loose X]

/-- Elementary differentiation trick: a semiconcave envelope with
monotone candidate tangent has that derivative. -/
theorem deriv_of_quadratic_upper {f g : ℝ → ℝ} {c : ℝ}
    (hg : Monotone g)
    (hub : ∀ s t, f t ≤ f s + (t-s)*g s + (t-s)^2*c)
    (s : ℝ) : HasDerivAt f (g s) s := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hl : Tendsto (fun t => |t-s| * c) (𝓝 s) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 s) (𝓝 s)).sub_const s).abs.mul_const c
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with t ht
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ (t-s)^2*c := by
      refine abs_le.mpr ⟨?_, by linarith only [hub s t]⟩
      have hs : 0 ≤ (t-s)*(g t - g s) := by
        rcases le_total s t with l|l
        · exact mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (hg l))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr (hg l))
      linarith only [hs, hub t s]
    _ = |t-s| * c*|t-s| := by rw [← sq_abs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)

/-- Derivative of squared distance to principal filter. -/
lemma deriv_dist_sq_sup (x y : X) (s : ℝ) :
    HasDerivAt (fun t => dist (shift t x) (shift t x ⊔ y)^2)
      (-2*gap y (shift s x)) s := by
  refine deriv_of_quadratic_upper (c := mass X) (g := fun t => -2*gap y (shift t x)) ?_ ?_ s
  · exact fun _ _ h => mul_le_mul_of_nonpos_left (gap_mono le_rfl (monotone_shift_left x h))
      (by norm_num)
  intro a b
  calc
    _ ≤ dist (shift b x) (shift a x ⊔ y)^2 := by
      gcongr; exact dist_sup_nearest _ le_sup_right
    _ = _ := by
      rw [show shift b x = shift (b-a) (shift a x) by simp, dist_sq_shift, gap,
        sup_comm y]
      ring

lemma deriv_dist_sq_inf (x y : X) (s : ℝ) :
    HasDerivAt (fun t => dist (shift t x) (shift t x ⊓ y)^2)
      (2*gap (shift s x) y) s := by
  simpa [Function.comp_def] using!
    (deriv_dist_sq_sup (toDual x) (toDual y) (-s)).comp s (hasDerivAt_id' s).neg

lemma deriv_dist_sq_shift (x y : X) (s : ℝ) :
    HasDerivAt (fun t => dist (shift t x) y ^ 2)
      (2*(vol (shift s x) - vol y)) s := by
  simp only [dist_sq_shift, vol_shift]
  have h := hasDerivAt_id' s
  convert! ((hasDerivAt_const _ (dist x y ^ 2)).add ((h.const_mul 2).mul_const (vol x - vol y))).add
    ((h.pow 2).mul_const (mass X)) using 1
  ring

lemma pyth_of_bound (h : Bound x y) :
    dist x (x ⊓ y)^2 + dist x (x ⊔ y)^2 = dist x y ^ 2 := by
  let f := fun t => dist (shift t x) (shift t x ⊓ y)^2 +
    dist (shift t x) (shift t x ⊔ y)^2 - dist (shift t x) y ^ 2
  have hd (s) : HasDerivAt f 0 s := by
    convert! ((deriv_dist_sq_inf x y s).add (deriv_dist_sq_sup x y s)).sub
      (deriv_dist_sq_shift x y s) using 1
    linarith only [gap_sub_gap (shift s x) y]
  obtain ⟨R,-,-,k⟩ := h
  simpa [f,k,sub_eq_zero] using
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 0 R

theorem Near.pyth (h : Near x y) :
    dist x (x ⊓ y)^2 + dist x (x ⊔ y)^2 = dist x y ^ 2 :=
  isClosed_eq (f := fun y => dist x (x ⊓ y)^2 + dist x (x ⊔ y)^2)
    (g := fun y => dist x y ^ 2) (by fun_prop) (by fun_prop)
  |>.closure_subset_iff.mpr (fun _ => pyth_of_bound) h

private lemma trap_aux (x y : X) :
    IntegrableOn (fun t => gap y (shift t x)) (Ioi 0) ∧
    Tendsto (fun t => dist (x ⊔ shift (-t) y) x ^ 2) atTop
      (𝓝 (dist x (x ⊔ y)^2 - area y x)) := by
  let f := fun t => - (dist (shift t x) (shift t x ⊔ y)^2) / 2
  have hd (s) : HasDerivAt f (gap y (shift s x)) s := by
    convert! (deriv_dist_sq_sup x y s).neg.div_const 2 using 1
    ring
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg hd fun s => gap_nonneg ..
  have hl := tendsto_atTop_ciSup hm ⟨0, by
    rintro _ ⟨t,rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)⟩
  have hi : IntegrableOn (fun t => gap y (shift t x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) (fun _ _ => gap_nonneg ..) hl
  rw [area, integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => hd s) hi hl]
  refine ⟨hi, ?_⟩
  rw [show f 0 = - (dist x (x ⊔ y)^2)/2 by simp [f]]
  convert hl.const_mul (-2) using 1
  · ext t
    rw [dist_comm, ← dist_shift_shift t]
    simp [f]; ring
  · congr 1
    ring

theorem integrableOn_gap (x y : X) :
    IntegrableOn (fun t => gap y (shift t x)) (Ioi 0) := (trap_aux x y).1

lemma tendsto_dist_sq_tail_sup (x y : X) :
    Tendsto (fun t => dist (x ⊔ shift (-t) y) x ^ 2) atTop
      (𝓝 (dist x (x ⊔ y)^2 - area y x)) := (trap_aux x y).2

lemma tendsto_dist_sq_tail_inf (x y : X) :
    Tendsto (fun t => dist (x ⊓ shift t y) x ^ 2) atTop
      (𝓝 (dist x (x ⊓ y)^2 - area x y)) := by
  simpa using! tendsto_dist_sq_tail_sup (toDual x) (toDual y)

lemma area_le_sup (x y : X) : area y x ≤ dist x (x ⊔ y)^2 :=
  sub_nonneg.mp (ge_of_tendsto' (tendsto_dist_sq_tail_sup x y) (fun _ => sq_nonneg _))

lemma area_le_inf (x y : X) : area x y ≤ dist x (x ⊓ y)^2 :=
  sub_nonneg.mp (ge_of_tendsto' (tendsto_dist_sq_tail_inf x y) (fun _ => sq_nonneg _))

theorem area_sum_le (x y : X) : area x y + area y x ≤ dist x y ^ 2 :=
  (add_le_add (area_le_inf ..) (area_le_sup ..)).trans (dist_sq_sort_self_le ..)

lemma Near.area_sup (h : Near x y) : area y x = dist x (x ⊔ y)^2 := by
  have l := (h.symm.tendsto_sup.dist (tendsto_const_nhds (x := x))).pow 2
  symm
  simpa [sub_eq_zero] using tendsto_nhds_unique (tendsto_dist_sq_tail_sup ..) l

lemma Near.area_inf (h : Near x y) : area x y = dist x (x ⊓ y)^2 := by
  simpa using! (near_toDual_iff.mpr h).area_sup

theorem Near.area_sum (h : Near x y) : area x y + area y x = dist x y ^ 2 := by
  rw [h.area_inf, h.area_sup, h.pyth]

lemma Near.dist_eq (h : Near x y) : dist x (x ⊔ y) = dist y (y ⊓ x) := by
  have e := h.area_sup.symm.trans h.symm.area_inf
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

theorem near_iff_area_sum : Near x y ↔ area x y + area y x = dist x y ^ 2 := by
  refine ⟨Near.area_sum, fun h => ?_⟩
  have e₁ : dist x (x ⊔ y)^2 - area y x = 0 := by
    linarith only [area_le_inf x y, area_le_sup x y, dist_sq_sort_self_le x y, h]
  have e₂ : dist x (x ⊓ y)^2 - area x y = 0 := by
    linarith only [area_le_inf x y, dist_sq_sort_self_le x y, h, e₁]
  apply Near.symm; apply near_of_edges
  · rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.sqrt_sq dist_nonneg,e₁] using (tendsto_dist_sq_tail_sup x y).sqrt
  · rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.sqrt_sq dist_nonneg,e₂] using (tendsto_dist_sq_tail_inf x y).sqrt

lemma area_corner (x y : X) : area (x ⊔ y) (x ⊓ y) = area x y + area y x := by
  unfold area
  rw [← mul_add, ← integral_add (integrableOn_gap ..) (integrableOn_gap ..)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [shift_inf]
  exact gap_sort_corner (le_shift_self (le_of_lt ht) _) (le_shift_self (le_of_lt ht) _)

theorem Near.dist_sup_inf (h : Near x y) : dist (x ⊔ y) (x ⊓ y) = dist x y := by
  have k := ((Near.refl x).sup h).symm.trans ((Near.refl x).inf h)
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← k.area_sum, area_corner,
    area_of_le (inf_le_left.trans le_sup_left), add_zero, h.area_sum]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
