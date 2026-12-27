module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Plateau
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Window algebra

Operations in leaf units: scalar dilation, time shift, transpose, mass.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window

open MeasureTheory Filter
open scoped NNReal ContDiff

variable (w v : Window)

lemma coe_injective : Function.Injective toFun :=
  fun _ _ => Window.ext

instance : Add Window where
  add x y := {
    toFun := x.toFun + y.toFun
    nonneg' := fun _ => add_nonneg (x.nonneg _) (y.nonneg _)
    smooth' := x.smooth.add y.smooth
    compact' := x.compact.add y.compact
  }

instance : SMul ℝ≥0 Window where
  smul a x := {
    toFun := a • x.toFun
    nonneg' := fun _ => smul_nonneg a.coe_nonneg (x.nonneg _)
    smooth' := contDiff_const.mul x.smooth
    compact' := x.compact.smul_left (f := fun _ => a)
  }

instance : SMul ℕ Window where
  smul n x := {
    toFun := n • x.toFun
    nonneg' := fun _ => nsmul_nonneg (x.nonneg _) _
    smooth' := by
      simp only [nsmul_eq_mul]
      exact contDiff_const.mul x.smooth
    compact' := x.compact.smul_left (f := fun _ => n)
  }

instance : NonUnitalCommSemiring Window :=
  coe_injective.nonUnitalCommSemiring toFun rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ≥0 Window :=
  Function.Injective.module _ ⟨⟨toFun, rfl⟩, fun _ _ => rfl⟩ coe_injective fun _ _ => rfl

instance : IsOrderedCancelAddMonoid Window :=
  Function.Injective.isOrderedCancelAddMonoid toFun (fun _ _ => rfl) Iff.rfl

instance : IsOrderedModule ℝ≥0 Window where
  smul_le_smul_of_nonneg_left {a} _ _ _ h t :=
    mul_le_mul_of_nonneg_left (h t) a.coe_nonneg
  smul_le_smul_of_nonneg_right _ h _ _ p t :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr p) (h t)

/-- Evaluation in leaf units. -/
def eval (t : ℝ) : Window →ₗ[ℝ≥0] ℝ where
  toFun w := w t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (t : ℝ) : eval t w = w t := rfl

@[simp] lemma add_apply (t : ℝ) : (w + v) t = w t + v t := rfl
@[simp] lemma smul_apply (a : ℝ≥0) (t : ℝ) : (a • w) t = (a:ℝ) * w t := rfl
@[simp] lemma nsmul_apply (n : ℕ) (t : ℝ) : (n • w) t = n • w t := rfl
@[simp] lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Window) (t : ℝ) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := map_sum (eval t) f s

lemma continuous : Continuous w := w.smooth.continuous

lemma integrable : Integrable w := w.continuous.integrable_of_hasCompactSupport w.compact

/-- Translate the window in time (rightward for positive `x`). -/
def shift (x : ℝ) : Window where
  toFun t := w (t - x)
  nonneg' _ := w.nonneg _
  smooth' := w.smooth.comp (contDiff_id.sub contDiff_const)
  compact' := w.compact.comp_homeomorph (.subRight x)

/-- Reverse the edge. -/
def transpose : Window where
  toFun t := Real.exp (-t) * w (-t)
  nonneg' _ := mul_nonneg (Real.exp_pos _).le (w.nonneg _)
  smooth' := contDiff_id.neg.exp.mul (w.smooth.comp contDiff_id.neg)
  compact' := (w.compact.comp_homeomorph (.neg ℝ)).mul_left

@[simp] lemma shift_apply (x t : ℝ) : w.shift x t = w (t - x) := rfl

@[simp] lemma transpose_apply (t : ℝ) : w.transpose t = Real.exp (-t) * w (-t) := rfl

@[simp] lemma shift_zero : w.shift 0 = w := by ext; simp

@[simp] lemma zero_shift (x : ℝ) : shift 0 x = 0 := by ext; simp

@[simp] lemma shift_shift (x y : ℝ) : (w.shift x).shift y = w.shift (x + y) := by
  ext; simp [add_comm x y, sub_add_eq_sub_sub]

@[simp] lemma transpose_zero : transpose 0 = 0 := by ext; simp

@[simp] lemma transpose_transpose : w.transpose.transpose = w := by
  ext; simp only [transpose_apply, neg_neg, ← mul_assoc, ← Real.exp_add]
  simp

@[simp] lemma transpose_add : (w + v).transpose = w.transpose + v.transpose := by
  ext; simp [mul_add]

@[gcongr] lemma transpose_mono {w v : Window} (h : w ≤ v) : w.transpose ≤ v.transpose :=
  fun _ => mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le

@[simp] lemma transpose_le_transpose : w.transpose ≤ v.transpose ↔ w ≤ v :=
  ⟨fun h => by simpa using transpose_mono h, transpose_mono⟩

/-- Integral of the (monochrome) window in leaf units. -/
def mass : ℝ := ∫ t, w t

@[simp] lemma mass_zero : mass 0 = 0 := by simp [mass]

@[simp] lemma mass_add : (w + v).mass = w.mass + v.mass :=
  integral_add w.integrable v.integrable

@[simp] lemma mass_smul (a : ℝ≥0) : (a • w).mass = (a:ℝ) * w.mass :=
  integral_const_mul (a:ℝ) w

@[gcongr] lemma mass_mono {w v : Window} (h : w ≤ v) : w.mass ≤ v.mass :=
  integral_mono w.integrable v.integrable h

lemma mass_nonneg : 0 ≤ w.mass := integral_nonneg w.nonneg

lemma mass_pos {w : Window} (h : w ≠ 0) : 0 < w.mass := by
  obtain ⟨t,ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! hz
    exact h (by ext; apply hz)
  exact integral_pos_of_integrable_nonneg_nonzero w.continuous w.integrable w.nonneg ht

@[simp] lemma mass_shift (x : ℝ) : (w.shift x).mass = w.mass :=
  integral_sub_right_eq_self w x

lemma area_le_mass {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Ioo a b, c ≤ w t) :
    (b-a) * c ≤ w.mass := calc
  _ = ∫ _t in Set.Ioo a b, c := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul]
  _ ≤ ∫ t in Set.Ioo a b, w t :=
    setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      w.integrable.integrableOn measurableSet_Ioo h
  _ ≤ _ := setIntegral_le_integral w.integrable (Eventually.of_forall w.nonneg)

/-- Thick, supported in any interval of positive length. -/
theorem exists_mass_large {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ w : Window, M < w.mass ∧ ∀ t, 0 < w t → t ∈ Set.Ioo a b := by
  let c := (a+b)/2
  have hc : a < c := by unfold c; linarith
  let u := plateau c c (c - a)
  have hu : u c = 1 := plateau_one (by linarith) ⟨le_rfl, le_rfl⟩
  have hm : 0 < u.mass := mass_pos <| by intro hz; simp [hz] at hu
  let n : ℝ≥0 := ⟨(|M|+1)/u.mass, by positivity⟩
  refine ⟨n • u, ?_, ?_⟩
  · rw [mass_smul, show (n:ℝ) = _/u.mass from rfl, div_mul_cancel₀ _ hm.ne']
    linarith [le_abs_self M]
  intro t ht
  have hp : 0 < u t := pos_of_mul_pos_right (by simpa using ht) n.coe_nonneg
  obtain ⟨p,q⟩ := (plateau_pos (by linarith : 0 < c-a)).mp hp
  constructor <;> unfold c at * <;> linarith

/-- High enough on the entire interval. -/
theorem exists_dominant (a b : ℝ) {d : ℝ} (hd : 0 < d) (M : ℝ) :
    ∃ w : Window, (∀ t ∈ Set.Icc a b, M ≤ w t) ∧
      ∀ t, 0 < w t → t ∈ Set.Ioo (a-d) (b+d) := by
  refine ⟨M.toNNReal • plateau a b d, ?_, ?_⟩
  · intro t ht
    rw [smul_apply, plateau_one hd ht, mul_one]
    exact le_max_left _ _
  intro t ht
  rw [smul_apply] at ht
  exact (plateau_pos hd).mp (pos_of_mul_pos_right ht (NNReal.coe_nonneg _))

theorem upper_bound : ∃ M, ∀ t, w t ≤ M := by
  obtain ⟨M,h⟩ := w.compact.exists_bound_of_continuous w.continuous
  exact ⟨M, fun t => (le_abs_self _).trans (h t)⟩

theorem support_bound : ∃ R, ∀ t, 0 < w t → |t| ≤ R := by
  obtain ⟨R,h⟩ := (w.compact.image continuous_abs).bddAbove
  exact ⟨R, fun t ht => h (Set.mem_image_of_mem _ (subset_closure ht.ne'))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window
