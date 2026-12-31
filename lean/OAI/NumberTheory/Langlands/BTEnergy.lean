module

public import OAI.NumberTheory.Langlands.BTBasic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Directed energy and squared distance

The directed energy `sqGap` is twice the integral of positive-strike calls.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X}

/-- Squared positive part of displacement (from y to x), integrated. -/
def sqGap (x y : X) : ℝ := 2 * ∫ t in Ioi 0, gap x (shift y t)

theorem sqGap_nonneg (x y : X) : 0 ≤ sqGap x y :=
  mul_nonneg (by norm_num) (integral_nonneg (fun _ => gap_nonneg ..))

theorem d₂_nonneg (x y : X) : 0 ≤ d₂ x y := Real.sqrt_nonneg _

theorem d₂_sq (x y : X) : d₂ x y ^ 2 = sqGap x y + sqGap y x := by
  rw [d₂, integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, add_comm, mul_add]
  exact Real.sq_sqrt (add_nonneg (sqGap_nonneg ..) (sqGap_nonneg ..))

theorem d₂_comm (x y : X) : d₂ x y = d₂ y x := by rw [d₂, d₂, add_comm]

theorem integrableOn_gap_shift (x y : X) (s : ℝ) :
    IntegrableOn (fun t => gap x (shift y t)) (Ioi s) := by
  rw [← (measurePreserving_add_left volume s).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft s).measurableEmbedding]
  have e : (s + ·) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  simpa only [e, Function.comp_def, ← shift_shift] using
    (BT.integrable_gap (shift y s) x).mono_set Ioi_subset_Ici_self

theorem sqGap_shift_right (x y : X) (s : ℝ) :
    sqGap x (shift y s) = 2 * ∫ t in Ioi s, gap x (shift y t) := by
  rw [← (measurePreserving_add_left volume s).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft s).measurableEmbedding (fun t => gap x (shift y t))]
  have e : (s + ·) ⁻¹' Ioi s = Ioi 0 := by ext; simp
  simp only [e, ← shift_shift, sqGap]

theorem sqGap_sub_shift (x y : X) (s : ℝ) :
    sqGap x y - sqGap x (shift y s) = 2 * ∫ t in (0 : ℝ)..s, gap x (shift y t) := by
  rw [sqGap_shift_right, sqGap, ← mul_sub,
    intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_gap_shift x y _)
      (integrableOn_gap_shift ..)]

theorem sqGap_shift_left (x y : X) (s : ℝ) :
    sqGap (shift x s) y = sqGap x (shift y (-s)) := by
  simp only [sqGap, gap_shift_left, shift_shift, add_comm _ (-s)]

@[simp] theorem sqGap_shift_shift (x y : X) (s : ℝ) :
    sqGap (shift x s) (shift y s) = sqGap x y := by
  rw [sqGap_shift_left]
  simp

theorem d₂_shift_left_sq (x y : X) (s : ℝ) :
    d₂ (shift x s) y ^ 2 = d₂ x y ^ 2 + 2 * s * (rk x - rk y) + BT.mass X * s ^ 2 := by
  rw [d₂_sq, d₂_sq, sqGap_shift_left]
  have h₁ := sqGap_sub_shift y x s
  have h₂ := sqGap_sub_shift x y (-s)
  have e := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun t => gap x (shift y t))
  rw [neg_zero, intervalIntegral.integral_symm 0 (-s)] at e
  have h₃ : (∫ t in (0 : ℝ)..s, gap y (shift x t)) -
      (∫ t in (0 : ℝ)..s, gap x (shift y (-t))) =
      s * (rk y - rk x) - BT.mass X * (s ^ 2 / 2) := by
    rw [← intervalIntegral.integral_sub]
    · have hr (t : ℝ) : gap y (shift x t) - gap x (shift y (-t)) =
          (rk y - rk x) - BT.mass X * t := by
        rw [← gap_shift_left, gap_sub_gap_swap, rk_shift, sub_add_eq_sub_sub]
      simp_rw [hr]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
      · simp
      · exact continuous_const.intervalIntegrable ..
      · exact (continuous_const.mul continuous_id').intervalIntegrable ..
    · exact (continuous_gap_shift ..).intervalIntegrable ..
    · exact ((continuous_gap_shift ..).comp (continuous_id'.neg)).intervalIntegrable ..
  linarith

theorem d₂_shift_right_sq (x y : X) (s : ℝ) :
    d₂ x (shift y s) ^ 2 = d₂ x y ^ 2 + 2 * s * (rk y - rk x) + BT.mass X * s ^ 2 := by
  rw [d₂_comm, d₂_shift_left_sq, d₂_comm]

theorem abs_rk_sub_le_d₂ (x y : X) :
    |rk x - rk y| ≤ Real.sqrt (BT.mass X) * d₂ x y := by
  have h : discrim (BT.mass X) (2 * (rk x - rk y)) (d₂ x y ^ 2) ≤ 0 :=
    discrim_le_zero fun s => by
      have := sq_nonneg (d₂ (shift x s) y)
      rw [d₂_shift_left_sq] at this
      linarith
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (d₂_nonneg ..))
  rw [sq_abs, mul_pow, Real.sq_sqrt BT.mass_nonneg]
  unfold discrim at h
  linarith

theorem sqGap_of_le (h : x ≤ y) : sqGap x y = 0 := by
  have e : EqOn (fun t => gap x (shift y t)) (fun _ => 0) (Ioi 0) :=
    fun t ht => gap_eq_zero.mpr (h.trans (le_shift _ (le_of_lt ht)))
  rw [sqGap, setIntegral_congr_fun measurableSet_Ioi e, integral_zero, mul_zero]

@[simp] theorem sqGap_self (x : X) : sqGap x x = 0 := sqGap_of_le le_rfl

@[simp] theorem d₂_self (x : X) : d₂ x x = 0 := by
  simpa using d₂_sq x x

theorem d₂_shift_self (x : X) (s : ℝ) :
    d₂ (shift x s) x = Real.sqrt (BT.mass X) * |s| := by
  rw [← sq_eq_sq₀ (d₂_nonneg ..) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
    d₂_shift_left_sq, mul_pow, sq_abs, Real.sq_sqrt BT.mass_nonneg]
  simp

@[simp] theorem d₂_shift_shift (x y : X) (s : ℝ) : d₂ (shift x s) (shift y s) = d₂ x y := by
  rw [← sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..), d₂_sq, d₂_sq, sqGap_shift_shift,
    sqGap_shift_shift]

theorem d₂_shift_shift_self (x : X) (s t : ℝ) :
    d₂ (shift x s) (shift x t) = Real.sqrt (BT.mass X) * |s - t| := by
  rw [← d₂_shift_shift _ _ (-t)]
  simp [d₂_shift_self, sub_eq_add_neg]

theorem sqGap_le_d₂_sq (x y : X) : sqGap x y ≤ d₂ x y ^ 2 := by
  rw [d₂_sq]
  exact le_add_of_nonneg_right (sqGap_nonneg ..)

theorem sqGap_le_of_gap_le {u v : X}
    (h : ∀ t : ℝ, 0 ≤ t → gap x (shift y t) ≤ gap u (shift v t)) :
    sqGap x y ≤ sqGap u v :=
  mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (integrableOn_gap_shift ..) (integrableOn_gap_shift ..)
      measurableSet_Ioi (fun t ht => h t (le_of_lt ht)))
    (by norm_num)

theorem sqGap_eq_of_gap_eq {u v : X}
    (h : ∀ t : ℝ, 0 ≤ t → gap x (shift y t) = gap u (shift v t)) :
    sqGap x y = sqGap u v :=
  le_antisymm (sqGap_le_of_gap_le fun t ht => (h t ht).le)
    (sqGap_le_of_gap_le fun t ht => (h t ht).ge)

theorem sqGap_mono_left (h : x ≤ y) (z : X) : sqGap x z ≤ sqGap y z :=
  sqGap_le_of_gap_le fun _ _ => gap_mono_left h _

theorem sqGap_anti_right (h : x ≤ y) (z : X) : sqGap z y ≤ sqGap z x :=
  sqGap_le_of_gap_le fun _ _ => gap_anti_right (shift_mono_left _ h) _

private theorem plus (x y u v : X) :
    sqGap x y + sqGap u v =
      2 * ∫ t in Ioi 0, gap x (shift y t) + gap u (shift v t) := by
  rw [sqGap, sqGap, integral_add (integrableOn_gap_shift ..) (integrableOn_gap_shift ..), mul_add]

theorem sqGap_sup_add_sqGap_inf (x y u v : X) :
    sqGap (x ⊔ y) (u ⊔ v) + sqGap (x ⊓ y) (u ⊓ v) ≤ sqGap x u + sqGap y v := by
  rw [plus, plus]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply setIntegral_mono_on _ _ measurableSet_Ioi
  · intro t _
    rw [shift_sup, shift_inf]
    exact gap_sup_add_gap_inf ..
  · exact (integrableOn_gap_shift ..).add (integrableOn_gap_shift ..)
  · exact (integrableOn_gap_shift ..).add (integrableOn_gap_shift ..)

theorem d₂_sup_add_d₂_inf (x y u v : X) :
    d₂ (x ⊔ y) (u ⊔ v) ^ 2 + d₂ (x ⊓ y) (u ⊓ v) ^ 2 ≤ d₂ x u ^ 2 + d₂ y v ^ 2 := by
  simp only [d₂_sq]
  linarith [sqGap_sup_add_sqGap_inf x y u v, sqGap_sup_add_sqGap_inf u v x y]

theorem d₂_sup_right_le (x y z : X) : d₂ (x ⊔ z) (y ⊔ z) ≤ d₂ x y := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  have := d₂_sup_add_d₂_inf x z y z
  rw [d₂_self] at this
  linarith [sq_nonneg (d₂ (x ⊓ z) (y ⊓ z))]

theorem d₂_inf_right_le (x y z : X) : d₂ (x ⊓ z) (y ⊓ z) ≤ d₂ x y := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  have := d₂_sup_add_d₂_inf x z y z
  rw [d₂_self] at this
  linarith [sq_nonneg (d₂ (x ⊔ z) (y ⊔ z))]

theorem d₂_chop_le (o x y : X) (t : ℝ) : d₂ (chop o x t) (chop o y t) ≤ d₂ x y :=
  (d₂_sup_right_le ..).trans (d₂_inf_right_le ..)

omit [BT X] in
theorem BT.gap_sup_of_le (x : X) {y z : X} (h : y ≤ z) : gap (x ⊔ y) z = gap x z := by
  rw [gap_eq, gap_eq, sup_assoc, sup_eq_right.mpr h]

omit [BT X] in
theorem BT.gap_inf_of_le (x : X) {y z : X} (h : z ≤ y) : gap z (x ⊓ y) = gap z x := by
  rw [gap, gap, inf_left_comm, inf_eq_left.mpr h, inf_comm]

theorem sqGap_sup_of_le (x : X) {y z : X} (h : y ≤ z) :
    sqGap (x ⊔ y) z = sqGap x z :=
  sqGap_eq_of_gap_eq fun _ ht => BT.gap_sup_of_le _ (h.trans (le_shift _ ht))

theorem sqGap_inf_of_le (x : X) {y z : X} (h : z ≤ y) :
    sqGap z (x ⊓ y) = sqGap z x :=
  sqGap_eq_of_gap_eq fun _ ht => by
    rw [shift_inf, BT.gap_inf_of_le _ (h.trans (le_shift _ ht))]

omit [BT X] in
theorem BT.gap_sup_inf_of_le {u v : X} (hx : x ≤ u) (hy : y ≤ v) :
    gap (x ⊔ y) (u ⊓ v) = gap x v + gap y u := by
  rw [← BT.gap_sup_of_le x hy, ← BT.gap_sup_of_le y hx, sup_comm y x]
  simp only [gap]
  set z := x ⊔ y
  have h := rk_sup_add_rk_inf (z ⊓ u) (z ⊓ v)
  have e : (z ⊓ u) ⊔ (z ⊓ v) = z :=
    le_antisymm (sup_le inf_le_left inf_le_left)
      (sup_le_sup (le_inf le_sup_left hx) (le_inf le_sup_right hy))
  rw [e, inf_inf_inf_comm, inf_idem] at h
  linarith

theorem sqGap_sup_inf_of_le {u v : X} (hx : x ≤ u) (hy : y ≤ v) :
    sqGap (x ⊔ y) (u ⊓ v) = sqGap x v + sqGap y u := by
  rw [plus, sqGap]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  dsimp only
  rw [shift_inf]
  exact BT.gap_sup_inf_of_le (hx.trans (le_shift _ (le_of_lt ht)))
    (hy.trans (le_shift _ (le_of_lt ht)))

theorem d₂_sup_inf (x y : X) : d₂ (x ⊔ y) (x ⊓ y) = d₂ x y := by
  rw [← sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..), d₂_sq, d₂_sq,
    sqGap_sup_inf_of_le le_rfl le_rfl,
    sqGap_of_le (inf_le_left.trans le_sup_left), add_zero]

theorem rdist_le_d₂ (x y : X) : rdist x y ≤ Real.sqrt (BT.mass X) * d₂ x y := by
  rw [rdist_eq, ← d₂_sup_inf]
  exact (le_abs_self _).trans (abs_rk_sub_le_d₂ ..)

theorem gap_le_d₂ (x y : X) : gap x y ≤ Real.sqrt (BT.mass X) * d₂ x y :=
  (gap_le_rdist ..).trans (rdist_le_d₂ ..)

@[simp] theorem d₂_eq_zero : d₂ x y = 0 ↔ x = y := by
  refine ⟨fun h => rdist_eq_zero.mp (le_antisymm ?_ (rdist_nonneg ..)), ?_⟩
  · simpa [h] using rdist_le_d₂ x y
  · rintro rfl
    exact d₂_self _

theorem d₂_sup_sq (x y : X) : d₂ (x ⊔ y) y ^ 2 = sqGap x y := by
  rw [d₂_sq, sqGap_sup_of_le _ le_rfl, sqGap_of_le le_sup_right, add_zero]

theorem d₂_inf_sq (x y : X) : d₂ (x ⊓ y) y ^ 2 = sqGap y x := by
  rw [d₂_sq, sqGap_of_le inf_le_right, sqGap_inf_of_le _ le_rfl, zero_add]

@[simp] theorem sqGap_eq_zero : sqGap x y = 0 ↔ x ≤ y := by
  rw [← d₂_sup_sq]
  simp

variable (X) in
theorem BT.subsingleton_of_mass_eq_zero (h : BT.mass X = 0) : Subsingleton X :=
  ⟨fun x y => rdist_eq_zero.mp (le_antisymm
    (by simpa [h] using rdist_le_d₂ x y) (rdist_nonneg ..))⟩

theorem d₂_le_of_mem_Icc {a b : X} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    d₂ x y ≤ d₂ a b := by
  apply le_of_sq_le_sq _ (d₂_nonneg ..)
  rw [d₂_sq, ← sqGap_sup_inf_of_le le_rfl le_rfl, d₂_comm]
  exact (sqGap_mono_left (sup_le hx.2 hy.2) _).trans
    ((sqGap_anti_right (le_inf hx.1 hy.1) _).trans (sqGap_le_d₂_sq ..))

end OAI.NumberTheory.Langlands
