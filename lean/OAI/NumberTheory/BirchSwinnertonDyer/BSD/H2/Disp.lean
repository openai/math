module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.CallLaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Layer.LayerTail

/-!
## Displacement moments and clips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory

variable {X : Type*} [Lattice X] [Shifted X]
variable {x y z w : X} {r s t : ℝ}


private lemma tri (x : ℝ) : (∫ s in Ioi (0:ℝ), (x-s)⁺) = x⁺ ^ 2 / 2 := by
  rw [← (P2.Layer.triangle_integral (posPart_nonneg x)).2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have : 0 < s := hs
  simp only [posPart_def]
  grind

private lemma sq_aux {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}
    (mf : Measurable f) (hi : Integrable f μ)
    (h : ∀ s, (∫ t, (f t-s)⁺ ∂μ) = g s)
    (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun t => (f t)⁺ ^ 2) μ ∧
    (∫ t, (f t)⁺ ^ 2 ∂μ) = 2 * ∫ s in Ioi (0:ℝ), g s := by
  have k : Integrable (Function.uncurry fun s t => (f t-s)⁺)
      ((volume.restrict (Ioi 0)).prod μ) := by
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun s => P2.integrable_call hi s, ?_⟩
      simp_rw [Function.uncurry,Real.norm_of_nonneg (posPart_nonneg _), h]
      exact hg
    · change AEStronglyMeasurable (fun p : ℝ × ℝ => (f p.2-p.1)⁺) _
      fun_prop
  constructor
  · simpa [Function.uncurry,tri] using k.integral_prod_right.mul_const 2
  · have e := integral_integral_swap k
    simp_rw [h,tri,integral_div] at e
    rw [e]; ring

section
variable [FiniteArea X]

lemma sq_pos_aux (x y : X) :
    Integrable (fun t => t⁺ ^ 2) (disp x y) ∧
    (∫ t, t⁺ ^ 2 ∂disp x y) = area y x :=
  sq_aux measurable_id' (disp_integrable ..) (disp_call x y) (integrable_gap ..)

lemma sq_neg_aux (x y : X) :
    Integrable (fun t => t⁻ ^ 2) (disp x y) ∧
    (∫ t, t⁻ ^ 2 ∂disp x y) = area x y :=
  sq_aux measurable_id'.neg (disp_integrable ..).neg (disp_neg_call x y) (integrable_gap ..)

lemma disp_sq_pos (x y : X) :
    (∫ t, t⁺ ^ 2 ∂disp x y) = area y x := (sq_pos_aux x y).2

lemma disp_sq_neg (x y : X) :
    (∫ t, t⁻ ^ 2 ∂disp x y) = area x y := (sq_neg_aux x y).2

lemma sq_split (t : ℝ) : t ^ 2 = t⁻ ^ 2 + t⁺ ^ 2 := by
  rcases le_total t 0 with h|h
  · simp [negPart_of_nonpos h, posPart_eq_zero.mpr h]
  · simp [h]

lemma disp_integrable_sq (x y : X) :
    Integrable (fun t => t ^ 2) (disp x y) :=
  ((sq_neg_aux x y).1.add (sq_pos_aux x y).1).congr
    (Eventually.of_forall fun t => (sq_split t).symm)

theorem disp_memLp (x y : X) : MemLp (fun t => t) 2 (disp x y) :=
  (memLp_two_iff_integrable_sq (by fun_prop)).mpr (disp_integrable_sq ..)

theorem disp_sq_area (x y : X) :
    (∫ t, t ^ 2 ∂disp x y) = area x y + area y x := by
  rw [← disp_sq_pos x y, ← disp_sq_neg, ← integral_add (sq_neg_aux ..).1 (sq_pos_aux ..).1]
  exact integral_congr_ae (Eventually.of_forall sq_split)

lemma disp_ae_upper_iff :
    (∀ᵐ t ∂disp x y, t ≤ s) ↔ gap y (shift s x) = 0 := by
  rw [← disp_call, integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => posPart_nonneg _) (P2.integrable_call (disp_integrable ..) s)]
  simp [EventuallyEq]

lemma disp_ae_lower_iff :
    (∀ᵐ t ∂disp x y, s ≤ t) ↔ gap (shift s x) y = 0 := by
  rw [← disp_put, integral_eq_zero_iff_of_nonneg_ae (f := fun t => (s-t)⁺)
    (Eventually.of_forall fun t => posPart_nonneg _)
    ((integrable_const s).sub (disp_integrable ..)).pos_part]
  simp [EventuallyEq]

lemma disp_ae_upper (h : y ≤ shift s x) : ∀ᵐ t ∂disp x y, t ≤ s :=
  disp_ae_upper_iff.mpr (gap_of_le h)

lemma disp_ae_lower (h : shift s x ≤ y) : ∀ᵐ t ∂disp x y, s ≤ t :=
  disp_ae_lower_iff.mpr (gap_of_le h)

lemma disp_ae_nonneg (h : x ≤ y) : ∀ᵐ t ∂disp x y, 0 ≤ t := disp_ae_lower (by simpa)

lemma disp_inf_shift (x y : X) (r : ℝ) :
    disp x (y ⊓ shift r x) = (disp x y).map (fun t => min t r) := by
  refine disp_eq_map ((disp_integrable ..).inf (integrable_const r)) (fun s => ?_)
  rcases le_total r s with h|h
  · rw [gap_of_le (inf_le_right.trans (monotone_shift_left x h))]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun _ =>
      posPart_eq_zero.mpr (sub_nonpos.mpr (min_le_right _ _ |>.trans h)))
  calc
    _ = gap y (shift s x) - gap y (shift r x) := by
      have hi (a : ℝ) : Integrable (fun t => (t-a)⁺) (disp x y) :=
        P2.integrable_call (disp_integrable ..) a
      rw [← disp_call, ← disp_call, ← integral_sub (hi _) (hi _)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [posPart_def]; grind
    _ = _ := by
      rw [gap_inf,gap_inf,gap_inf,inf_assoc,inf_eq_right.mpr (monotone_shift_left x h)]
      ring

lemma disp_sup_shift (x y : X) (r : ℝ) :
    disp x (y ⊔ shift r x) = (disp x y).map (fun t => max t r) := by
  refine disp_eq_map ((disp_integrable ..).sup (integrable_const r)) (fun s => ?_)
  rcases le_total r s with h|h
  · rw [gap,sup_assoc,sup_eq_right.mpr (monotone_shift_left x h), ← gap, ← disp_call]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [posPart_def]; grind
  calc
    _ = (∫ t, (t-r)⁺+(r-s) ∂disp x y) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [posPart_def]; grind
    _ = _ := by
      rw [integral_add (f := fun t => (t-r)⁺) (P2.integrable_call (disp_integrable ..) _)
        (integrable_const _), integral_const,disp_real_univ,smul_eq_mul,disp_call,
        gap,gap,sup_assoc,sup_eq_left.mpr (monotone_shift_left x h),vol_shift,vol_shift]
      ring

lemma disp_crop (x y : X) (r : ℝ) :
    disp x (crop x r y) = (disp x y).map (fun t => min (max t (-r)) r) := by
  rw [crop,disp_inf_shift,disp_sup_shift,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end

variable [MetricSpace X] [Loose X]

lemma disp_sq_le (x y : X) :
    (∫ t, t ^ 2 ∂disp x y) ≤ dist x y ^ 2 := by
  rw [disp_sq_area]; exact area_sum_le ..

theorem near_iff_disp_sq :
    Near x y ↔ (∫ t, t ^ 2 ∂disp x y) = dist x y ^ 2 := by
  rw [near_iff_area_sum,disp_sq_area]

theorem Near.disp_sq (h : Near x y) :
    (∫ t, t ^ 2 ∂disp x y) = dist x y ^ 2 := near_iff_disp_sq.mp h

lemma Near.disp_upper_iff (h : Near x y) :
    (∀ᵐ t ∂disp x y, t ≤ s) ↔ y ≤ shift s x := by
  rw [disp_ae_upper_iff,(h.symm.shift_right s).gap_eq_zero]

lemma Near.disp_lower_iff (h : Near x y) :
    (∀ᵐ t ∂disp x y, s ≤ t) ↔ shift s x ≤ y := by
  rw [disp_ae_lower_iff,(h.symm.shift_right s).symm.gap_eq_zero]

variable [Zero X] [Based X]

@[simp] lemma disp_zero_mean (x : X) : (∫ t, t ∂disp 0 x) = vol x := by rw [disp_mean]; simp

lemma IsInd.disp_ae (h : IsInd x) : ∀ᵐ t ∂disp 0 x, t = 0 ∨ t = 1 := by
  have e : ∫ t, t - t^2 ∂disp 0 x = 0 := by
    rw [integral_sub (disp_integrable ..) (disp_integrable_sq ..),disp_zero_mean,
      (bound_ind h).near.disp_sq, h.dist_sq, sub_self]
  rw [integral_eq_zero_iff_of_nonneg_ae (f := fun t => t - t^2) _
    ((disp_integrable ..).sub (disp_integrable_sq ..))] at e
  · filter_upwards [e] with t ht
    change t - t^2 = 0 at ht
    exact (mul_eq_zero.mp (show t*(t-1)=0 by linarith)).imp_right sub_eq_zero.mp
  · filter_upwards [disp_ae_nonneg h.nonneg,disp_ae_upper h.le] with t ht hu
    change 0 ≤ t - t^2; nlinarith

lemma isInd_of_disp (hn : Near 0 x) (h : ∀ᵐ t ∂disp 0 x, t = 0 ∨ t = 1) :
    IsInd x := by
  refine ⟨?_, hn.disp_upper_iff.mp ?_, ?_⟩
  · simpa using (hn.disp_lower_iff (s := 0)).mp
      (h.mono (by rintro _ (rfl|rfl) <;> norm_num))
  · exact h.mono (by rintro _ (rfl|rfl) <;> norm_num)
  · rw [← hn.disp_sq, ← disp_zero_mean]
    exact integral_congr_ae (h.mono (by rintro _ (rfl|rfl) <;> norm_num))

lemma IsInd.vol_eq_tail (h : IsInd x) (hs : 0 < s) (hs' : s ≤ 1) :
    vol x = (disp 0 x).real (Ici s) := by
  calc
    _ = ∫ t, (Ici s).indicator (fun _ => (1:ℝ)) t ∂disp 0 x := by
      rw [← disp_zero_mean]
      refine integral_congr_ae (h.disp_ae.mono ?_)
      rintro _ (rfl|rfl)
      · exact (indicator_of_notMem (show (0:ℝ) ∉ Ici s from hs.not_ge) _).symm
      · exact (indicator_of_mem (mem_Ici.mpr hs') (fun _ => (1:ℝ))).symm
    _ = _ := by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul,mul_one]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
