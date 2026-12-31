module

public import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

/-!
# Rodrigues, shortest rotations and Cayley coordinates

The action and elementary identities use spin algebra directly.
Classify rotations by moving a fixed pole to `north` and looking at the
first column. In particular `IsRot.exists_turn` supplies the missing
direction of the chart calculations: that the explicit parametrizations
reach every rotation in their stated domain.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

-- Fast linearity simplification for continuous linear maps.
open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add,
  map_neg → clm_neg, map_sub → clm_sub, map_smul → clm_smul
attribute [local simp high] clm_zero clm_add clm_neg clm_sub clm_smul

open scoped RealInnerProductSpace
open ContinuousLinearMap
local notation "End" d:arg => V d →L[ℝ] V d

variable {d : ℕ} {R S : End d} {x y : V d}

open Real
variable {a : Biv d}

lemma spin_sq_two (a : Biv 2) (x : V 2) :
    spin a (spin a x) = -(‖a‖ ^ 2) • x := by
  simp [spin_two, smul_smul, norm_biv_two, sq]

lemma spin_sq_three (a : Biv 3) (x : V 3) :
    spin a (spin a x) = ⟪a, x⟫ • a - (‖a‖ ^ 2) • x := by
  rw [spin_three, wedge_wedge', real_inner_self_eq_norm_sq]

lemma spin_cube (hd : d = 2 ∨ d = 3) (a : Biv d) (x : V d) :
    spin a (spin a (spin a x)) = -(‖a‖ ^ 2) • spin a x := by
  rcases hd with rfl | rfl
  · exact spin_sq_two ..
  · rw [spin_sq_three, spin_three, inner_wedge_left, zero_smul, zero_sub, neg_smul]

lemma spin_cube_unit (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (x : V d) :
    spin a (spin a (spin a x)) = -spin a x := by
  simp [spin_cube hd, ha]

lemma turn_apply (a : Biv d) (θ : ℝ) (x : V d) :
    turn a θ x = x + sin θ • spin a x + (1 - cos θ) • spin a (spin a x) := rfl

@[simp] lemma turn_zero (a : Biv d) : turn a 0 = 1 := by
  ext x : 1
  simp [turn_apply]

@[simp] lemma turn_pole_zero (θ : ℝ) : turn (0 : Biv d) θ = 1 := by
  ext x : 1
  simp [turn_apply]

lemma turn_pole_neg (a : Biv d) (θ : ℝ) : turn (-a) θ = turn a (-θ) := by
  ext x : 1
  simp [turn_apply]

lemma vadj_turn (a : Biv d) (θ : ℝ) : vadj (turn a θ) = turn a (-θ) := by
  rw [← turn_pole_neg]
  simp only [turn, clm_add, vadj_one, clm_smul, vadj_spin, vadj_mul_V, clm_neg]

lemma turn_spin (a : Biv d) (θ : ℝ) (x : V d) :
    turn a θ (spin a x) = spin a (turn a θ x) := by
  simp [turn_apply]

lemma spin_turn (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (θ : ℝ) (x : V d) :
    spin a (turn a θ x) = cos θ • spin a x + sin θ • spin a (spin a x) := by
  rw [← turn_spin, turn_apply, spin_cube_unit hd ha]
  vector

lemma turn_add (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (θ φ : ℝ) :
    turn a (θ + φ) = turn a θ * turn a φ := by
  ext x : 1
  rw [mul_apply_eq_comp, turn_apply, turn_apply, turn_apply]
  vector [sin_add θ φ, cos_add θ φ, spin_cube_unit hd ha x,
    spin_cube_unit hd ha (spin a x)]

lemma isOrth_turn (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (θ : ℝ) : IsOrth (turn a θ) := by
  apply isOrth_of_vadj_mul
  rw [vadj_turn, ← turn_add hd ha, neg_add_cancel, turn_zero]

lemma isRot_turn (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (θ : ℝ) : IsRot (turn a θ) := by
  refine ⟨isOrth_turn hd ha θ, ?_⟩
  rw [← add_halves θ, turn_add hd ha, det_mul_V, ← sq, ← sq_abs,
    (isOrth_turn hd ha _).abs_det, one_pow]

lemma IsOrth.turn_wedgeMap (hR : IsOrth R) (a : Biv d) (θ : ℝ) (x : V d) :
    turn (wedgeMap R a) θ (R x) = R (turn a θ x) := by
  simp [turn_apply, hR.spin_wedgeMap]

lemma IsOrth.turn_wedgeMap_mul (hR : IsOrth R) (a : Biv d) (θ : ℝ) :
    turn (wedgeMap R a) θ * R = R * turn a θ :=
  DFunLike.ext _ _ (hR.turn_wedgeMap a θ)

lemma turn_apply_of_spin_sq (h : spin a (spin a x) = -x) (θ : ℝ) :
    turn a θ x = cos θ • x + sin θ • spin a x := by
  rw [turn_apply, h]
  vector

lemma turn_apply_of_spin_eq_zero (h : spin a x = 0) (θ : ℝ) :
    turn a θ x = x := by
  simp [turn_apply, h]

lemma turn_three_self (a : Biv 3) (θ : ℝ) : turn a θ a = a :=
  turn_apply_of_spin_eq_zero (by rw [spin_three, wedge_self]) _

lemma wedgeMap_turn_self (hd : d = 2 ∨ d = 3) (ha : ‖a‖ = 1) (θ : ℝ) :
    wedgeMap (turn a θ) a = a := by
  have h := isRot_turn hd ha θ
  rcases hd with rfl | rfl
  · rw [h.wedgeMap_two, one_apply_eq_self]
  · rw [h.wedgeMap_three, turn_three_self]

lemma turn_three_apply {a : Biv 3} (ha : ‖a‖ = 1) (θ : ℝ) (x : V 3) :
    turn a θ x = cos θ • x + sin θ • wedge a x + ((1 - cos θ) * ⟪a, x⟫) • a := by
  rw [turn_apply, spin_sq_three, ha, spin_three]
  vector

lemma turn_periodic (a : Biv d) : Function.Periodic (turn a) (2 * π) := by
  intro θ; simp [turn]

@[simp] lemma turn_two_pi (a : Biv d) : turn a (2 * π) = 1 :=
  (turn_periodic a).eq.trans (turn_zero a)

/-! ### Azimuth -/

@[simp] lemma azimuth_zero (d : ℕ) : azimuth d 0 = 1 := turn_zero _

lemma isRot_azimuth (hd : d = 2 ∨ d = 3) (θ : ℝ) : IsRot (azimuth d θ) :=
  isRot_turn hd (norm_north hd) θ

lemma vadj_azimuth (d : ℕ) (θ : ℝ) : vadj (azimuth d θ) = azimuth d (-θ) :=
  vadj_turn _ _

lemma azimuth_add (hd : d = 2 ∨ d = 3) (θ φ : ℝ) :
    azimuth d (θ + φ) = azimuth d θ * azimuth d φ :=
  turn_add hd (norm_north hd) θ φ

lemma wedgeMap_azimuth_north (hd : d = 2 ∨ d = 3) (θ : ℝ) :
    wedgeMap (azimuth d θ) (north d) = north d :=
  wedgeMap_turn_self hd (norm_north hd) θ

lemma azimuth_axis_zero (hd : 2 ≤ d) (θ : ℝ) :
    azimuth d θ (axis d 0) = cos θ • axis d 0 + sin θ • axis d 1 := by
  rw [azimuth, turn_apply_of_spin_sq, spin_north_axis_zero]
  rw [spin_north_axis_zero, spin_north_axis_one hd]

lemma azimuth_axis_one (hd : 2 ≤ d) (θ : ℝ) :
    azimuth d θ (axis d 1) = -(sin θ) • axis d 0 + cos θ • axis d 1 := by
  rw [azimuth, turn_apply_of_spin_sq, spin_north_axis_one hd, smul_neg, neg_smul, add_comm]
  rw [spin_north_axis_one hd, clm_neg, spin_north_axis_zero]

lemma azimuth_axis_two (d) (θ : ℝ) : azimuth d θ (axis d 2) = axis d 2 :=
  turn_apply_of_spin_eq_zero (by simp [spin_north]) _

lemma azimuth_two_apply (θ : ℝ) (x : V 2) :
    azimuth 2 θ x = cos θ • x + sin θ • perp x := by
  rw [azimuth, turn_apply_of_spin_sq, spin_north_two]
  rw [spin_north_two, perp_perp]

lemma azimuth_planeIncl (θ : ℝ) (x : V 2) :
    azimuth 3 θ (planeIncl x) = planeIncl (azimuth 2 θ x) := by
  simp [azimuth, turn_apply, spin_planeIncl, spin_north_two]

lemma azimuth_periodic (d) : Function.Periodic (azimuth d) (2 * π) :=
  turn_periodic _

@[simp] lemma azimuth_two_pi (d) : azimuth d (2 * π) = 1 := turn_two_pi _

@[simp] lemma wedgeMap_flipAxis_one_north (d) :
    wedgeMap (flipAxis d 1) (north d) = -north d := by
  simp [north, wedgeMap_wedge]

@[simp] lemma wedgeMap_flipAxis_two_north (d) :
    wedgeMap (flipAxis d 2) (north d) = north d := by
  simp [north, wedgeMap_wedge]

lemma flipAxis_azimuth_one (θ : ℝ) (x : V d) :
    flipAxis d 1 (azimuth d θ x) = azimuth d (-θ) (flipAxis d 1 x) := by
  unfold azimuth
  rw [← (isOrth_flipAxis d _).turn_wedgeMap, wedgeMap_flipAxis_one_north, turn_pole_neg]

lemma flipAxis_azimuth_two (θ : ℝ) (x : V d) :
    flipAxis d 2 (azimuth d θ x) = azimuth d θ (flipAxis d 2 x) := by
  unfold azimuth
  rw [← (isOrth_flipAxis d _).turn_wedgeMap, wedgeMap_flipAxis_two_north]

/-! ### Angle at a pole -/

lemma exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, cos θ = a ∧ sin θ = b := by
  let z : ℂ := ⟨a, b⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, h, sqrt_one]
  refine ⟨z.arg, ?_⟩
  rw [Complex.cos_arg, Complex.sin_arg, hz, div_one, div_one]
  · exact ⟨rfl, rfl⟩
  · apply norm_ne_zero_iff.mp; rw [hz]; exact one_ne_zero

lemma sum_axis_of_equator (hd : d = 2 ∨ d = 3) (h : ⟪axis d 2, x⟫ = 0) :
    ⟪axis d 0, x⟫ • axis d 0 + ⟪axis d 1, x⟫ • axis d 1 = x := by
  rcases hd with rfl | rfl
  · simpa [Fin.sum_univ_two] using sum_axis_inner x
  · simpa [Fin.sum_univ_three, h] using sum_axis_inner x

lemma sq_add_sq_of_equator (hd : d = 2 ∨ d = 3) (h : ⟪axis d 2, x⟫ = 0) :
    ⟪axis d 0, x⟫ ^ 2 + ⟪axis d 1, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  rw [sq, sq, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left,
    sum_axis_of_equator hd h, real_inner_self_eq_norm_sq]

lemma exists_azimuth_axis (hd : d = 2 ∨ d = 3) (hx : ‖x‖ = 1)
    (h : ⟪axis d 2, x⟫ = 0) :
    ∃ θ, azimuth d θ (axis d 0) = x := by
  have e := sq_add_sq_of_equator hd h
  rw [hx, one_pow] at e
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin e
  exact ⟨θ, by rw [azimuth_axis_zero (by omega), hc, hs, sum_axis_of_equator hd h]⟩

lemma IsRot.exists_azimuth (hR : IsRot R) (hd : d = 2 ∨ d = 3)
    (h : wedgeMap R (north d) = north d) : ∃ θ, R = azimuth d θ := by
  have h₂ : R (axis d 2) = axis d 2 := by
    rcases hd with rfl | rfl
    · rw [axis_of_ge le_rfl, clm_zero]
    · rwa [hR.wedgeMap_three, north_three] at h
  obtain ⟨θ, e⟩ := exists_azimuth_axis hd (x := R (axis d 0))
    (by rw [hR.norm_map, norm_axis (by omega)])
    (by rw [← h₂, hR.isOrth.inner_map_map]; simp)
  exact ⟨θ, hR.ext_pole (isRot_azimuth hd θ) hd e.symm
    (h.trans (wedgeMap_azimuth_north hd θ).symm)⟩

/-! ### Trace and skew part -/

@[simp] lemma unspin_spin_sq (a : Biv d) : unspin (spin a * spin a) = 0 :=
  unspin_of_symm (by rw [vadj_mul_V, vadj_spin, neg_mul_neg (spin a) (spin a)])

lemma sum_inner_spin (a : Biv d) (A : End d) :
    ∑ i : Fin d, ⟪spin a (axis d i), A (axis d i)⟫ = 2 * ⟪a, unspin A⟫ := by
  rw [unspin_apply, real_inner_smul_right, inner_sum, mul_inv_cancel_left₀ (by norm_num)]
  simp only [inner_spin_left]

lemma sum_norm_spin_sq (a : Biv d) :
    ∑ i : Fin d, ‖spin a (axis d i)‖ ^ 2 = 2 * ‖a‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner_spin, unspin_spin]

lemma cayleyDen_inner (R : End d) :
    cayleyDen R = (4 - (d : ℝ) + ∑ i : Fin d, ⟪R (axis d i), axis d i⟫) / 2 := by
  simp only [cayleyDen, inner_axis_right_fin]

lemma cayleyDen_rodrigues (a : Biv d) (s t : ℝ) :
    cayleyDen (1 + s • spin a + t • (spin a * spin a)) = 2 - t * ‖a‖ ^ 2 := by
  rw [cayleyDen_inner]
  simp only [add_apply, one_apply_eq_self, smul_apply, mul_apply_eq_comp, inner_add_left,
    real_inner_smul_left, inner_spin_self, mul_zero, add_zero]
  have h (x : V d) : ⟪spin a (spin a x), x⟫ = -⟪spin a x, spin a x⟫ := spin_skew ..
  simp_rw [h, real_inner_self_eq_norm_sq]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_norm_spin_sq]
  ring

@[simp] lemma cayleyDen_one : cayleyDen (1 : End d) = 2 := by
  simp [cayleyDen]
  ring

lemma cayleyDen_turn (ha : ‖a‖ = 1) (θ : ℝ) : cayleyDen (turn a θ) = 1 + cos θ := by
  rw [turn, cayleyDen_rodrigues, ha]
  ring

lemma unspin_turn (a : Biv d) (θ : ℝ) : unspin (turn a θ) = sin θ • a := by simp [turn]

lemma turn_eq_turn_iff (ha : ‖a‖ = 1) (θ φ : ℝ) :
    turn a θ = turn a φ ↔ (θ : Angle) = (φ : Angle) := by
  constructor
  · intro h
    apply Angle.cos_sin_inj
    · simpa [cayleyDen_turn ha] using congrArg cayleyDen h
    · have e : sin θ • a = sin φ • a := by rw [← unspin_turn, ← unspin_turn, h]
      have hne : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
      exact smul_left_injective ℝ hne e
  · intro h
    have hs : sin θ = sin φ := congrArg Angle.sin h
    have hc : cos θ = cos φ := congrArg Angle.cos h
    rw [turn, turn, hs, hc]

lemma azimuth_eq_azimuth_iff (hd : 2 ≤ d) (θ φ : ℝ) :
    azimuth d θ = azimuth d φ ↔ (θ : Angle) = (φ : Angle) :=
  turn_eq_turn_iff (norm_north_of_le hd) _ _

/-! ### Cayley -/

lemma cayleyRot_apply (a : Biv d) (x : V d) :
    cayleyRot a x = x + (2 / (1 + ‖a‖ ^ 2)) • (spin a x + spin a (spin a x)) := rfl

@[simp] lemma cayleyRot_zero : cayleyRot (0 : Biv d) = 1 := by
  ext x : 1
  simp [cayleyRot_apply]

@[simp] lemma cayleyInv_one : cayleyInv (1 : End d) = 0 := by simp [cayleyInv]

lemma vadj_cayleyRot (a : Biv d) : vadj (cayleyRot a) = cayleyRot (-a) := by
  simp [cayleyRot, vadj_mul_V, vadj_spin]

lemma cayleyDen_cayleyRot (a : Biv d) :
    cayleyDen (cayleyRot a) = 2 / (1 + ‖a‖ ^ 2) := by
  rw [cayleyRot, smul_add, ← add_assoc, cayleyDen_rodrigues]
  vector [show 1 + ‖a‖ ^ 2 ≠ 0 by positivity]

lemma cayleyDen_cayleyRot_pos (a : Biv d) : 0 < cayleyDen (cayleyRot a) := by
  rw [cayleyDen_cayleyRot]; positivity

lemma unspin_cayleyRot (a : Biv d) :
    unspin (cayleyRot a) = cayleyDen (cayleyRot a) • a := by
  rw [cayleyDen_cayleyRot]; simp [cayleyRot]

@[simp] lemma cayleyInv_cayleyRot (a : Biv d) : cayleyInv (cayleyRot a) = a := by
  rw [cayleyInv, unspin_cayleyRot, inv_smul_smul₀ (cayleyDen_cayleyRot_pos a).ne']

lemma cayleyRot_injective : Function.Injective (@cayleyRot d) :=
  Function.LeftInverse.injective cayleyInv_cayleyRot

lemma cayleyRot_of_sq_add_sq {c : ℝ} (h : c ^ 2 + ‖a‖ ^ 2 = 1) (hc : 1 + c ≠ 0) :
    cayleyRot ((1 + c)⁻¹ • a) = 1 + spin a + (1 + c)⁻¹ • (spin a * spin a) := by
  ext x : 1
  simp only [cayleyRot_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp]
  vector [h, hc]

lemma cayleyRot_sin (ha : ‖a‖ = 1) {θ : ℝ} (hc : 1 + cos θ ≠ 0) :
    cayleyRot ((1 + cos θ)⁻¹ • (sin θ • a)) = turn a θ := by
  have h : cos θ ^ 2 + ‖sin θ • a‖ ^ 2 = 1 := by
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs, cos_sq_add_sin_sq]
  rw [cayleyRot_of_sq_add_sq h hc]
  ext x : 1
  simp only [turn_apply, add_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp]
  vector [hc, sin_sq_add_cos_sq θ]

lemma isRot_cayleyRot (hd : d = 2 ∨ d = 3) (a : Biv d) : IsRot (cayleyRot a) := by
  by_cases ha : a = 0
  · rw [ha, cayleyRot_zero]; exact IsRot.one
  have h : (2 / (1 + ‖a‖ ^ 2) - 1) ^ 2 + (2 / (1 + ‖a‖ ^ 2) * ‖a‖) ^ 2 = 1 := by
    vector [show 1 + ‖a‖ ^ 2 ≠ 0 by positivity]
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin h
  have hc' : 1 + cos θ = 2 / (1 + ‖a‖ ^ 2) := by rw [hc]; ring
  have hθ : 1 + cos θ ≠ 0 := by rw [hc']; positivity
  have e := cayleyRot_sin (norm_unitDir ha) hθ
  rw [hs, ← hc', mul_smul, inv_smul_smul₀ hθ, norm_smul_unitDir] at e
  rw [e]
  exact isRot_turn hd (norm_unitDir ha) _

lemma IsOrth.cayleyRot_wedgeMap (hR : IsOrth R) (a : Biv d) (x : V d) :
    cayleyRot (wedgeMap R a) (R x) = R (cayleyRot a x) := by
  simp [cayleyRot_apply, hR.norm_wedgeMap, hR.spin_wedgeMap]

/-! ### Short rotations -/

lemma shortestRot_apply (x y z : V d) :
    shortestRot x y z =
      z + spin (wedge x y) z + (1 + ⟪x, y⟫)⁻¹ • spin (wedge x y) (spin (wedge x y) z) := rfl

@[simp] lemma shortestRot_self (x : V d) : shortestRot x x = 1 := by
  ext z : 1
  simp [shortestRot_apply]

lemma vadj_shortestRot (x y : V d) : vadj (shortestRot x y) = shortestRot y x := by
  unfold shortestRot
  rw [wedge_swap y, real_inner_comm x y]
  simp [vadj_mul_V, vadj_spin]

lemma one_add_inner_pos_iff (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 < 1 + ⟪x, y⟫ ↔ y ≠ -x := by
  have e : 2 * (1 + ⟪x, y⟫) = ‖y + x‖ ^ 2 := by
    rw [norm_add_sq_real, hx, hy, real_inner_comm]; ring
  rw [← mul_pos_iff_of_pos_left (by norm_num : (0 : ℝ) < 2), e,
    sq_pos_iff, norm_ne_zero_iff, Ne, add_eq_zero_iff_eq_neg]

lemma shortestRot_eq_cayleyRot (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    shortestRot x y = cayleyRot ((1 + ⟪x, y⟫)⁻¹ • wedge x y) := by
  by_cases h : y = -x
  · ext z : 1
    simp [h, shortestRot_apply]
  symm
  exact cayleyRot_of_sq_add_sq (by rw [norm_wedge_sq, hx, hy]; ring)
    ((one_add_inner_pos_iff hx hy).mpr h).ne'

lemma isRot_shortestRot (hd : d = 2 ∨ d = 3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    IsRot (shortestRot x y) := by
  rw [shortestRot_eq_cayleyRot hx hy]
  exact isRot_cayleyRot hd _

lemma IsOrth.shortestRot_map (hR : IsOrth R) (x y z : V d) :
    shortestRot (R x) (R y) (R z) = R (shortestRot x y z) := by
  simp [shortestRot_apply, ← wedgeMap_wedge, hR.inner_map_map, hR.spin_wedgeMap]

lemma shortestRot_apply' (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 1 + ⟪x, y⟫ ≠ 0)
    (z : V d) :
    shortestRot x y z =
      z + (2 * ⟪x, z⟫) • y - ((⟪x, z⟫ + ⟪y, z⟫) / (1 + ⟪x, y⟫)) • (x + y) := by
  rw [shortestRot_apply, spin_wedge, spin_wedge]
  vector [h, hx, hy, real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y]

lemma shortestRot_apply_self (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 1 + ⟪x, y⟫ ≠ 0) :
    shortestRot x y x = y := by
  rw [shortestRot_apply' hx hy h]
  vector [h, hx, real_inner_self_eq_norm_sq x]

lemma shortestRot_tangent (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 1 + ⟪x, y⟫ ≠ 0)
    {z : V d} (hz : ⟪x, z⟫ = 0) :
    shortestRot x y z = z - (⟪y, z⟫ / (1 + ⟪x, y⟫)) • (x + y) := by
  simp [shortestRot_apply' hx hy h, hz]

/-! ### Classification -/

lemma exists_isRot_axis (hd : d = 2 ∨ d = 3) (hx : ‖x‖ = 1) :
    ∃ R : End d, IsRot R ∧ R (axis d 0) = x := by
  by_cases h : x = -axis d 0
  · refine ⟨_, isRot_azimuth hd π, ?_⟩
    rw [azimuth_axis_zero (by omega)]
    simp [h]
  have hn := norm_axis (show 0 < d by omega)
  exact ⟨_, isRot_shortestRot hd hn hx,
    shortestRot_apply_self hn hx (((one_add_inner_pos_iff hn hx).mpr h).ne')⟩

lemma exists_isRot_map (hd : d = 2 ∨ d = 3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ R : End d, IsRot R ∧ R x = y := by
  obtain ⟨R, hR, rfl⟩ := exists_isRot_axis hd hx
  obtain ⟨S, hS, rfl⟩ := exists_isRot_axis hd hy
  exact ⟨_, hS.mul hR.vadj, by rw [mul_apply_eq_comp, hR.isOrth.vadj_apply_map]⟩

lemma det_neg_three (A : End 3) : (-A).det = -A.det := by simp [det_three]

lemma IsRot.exists_fixed_three {R : End 3} (hR : IsRot R) :
    ∃ x, ‖x‖ = 1 ∧ R x = x := by
  have h : (R - 1).det = -(R - 1).det := by
    calc
      _ = R.det * (OAI.MathematicalPhysics.NewtonianGravity.vadj (R - 1)).det :=
        by rw [hR.det, one_mul, det_vadj_V]
      _ = _ := by
        rw [← det_mul_V, clm_sub, vadj_one, mul_sub, hR.isOrth.mul_vadj, mul_one,
          ← det_neg_three, neg_sub]
  have hz : LinearMap.det (R - 1).toLinearMap = 0 := eq_zero_of_neg_eq h.symm
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
  have e : R x = x := sub_eq_zero.mp hx
  exact ⟨unitDir x, norm_unitDir hne, by simp [unitDir, e]⟩

lemma IsRot.exists_turn_three {R : End 3} (hR : IsRot R)
    {a : Biv 3} (ha : ‖a‖ = 1) (h : R a = a) : ∃ θ, R = turn a θ := by
  have hd : 3 = (2 : ℕ) ∨ 3 = (3 : ℕ) := .inr rfl
  obtain ⟨S, hS, rfl⟩ := exists_isRot_map hd (norm_north (d := 3) hd) ha
  have hT := hS.vadj.mul (hR.mul hS)
  obtain ⟨θ, e⟩ := hT.exists_azimuth hd (by
    rw [hT.wedgeMap_three, mul_apply_eq_comp, mul_apply_eq_comp, h, hS.isOrth.vadj_apply_map])

  refine ⟨θ, ?_⟩
  ext x : 1
  obtain ⟨x, rfl⟩ := hS.isOrth.surjective x
  have e' : turn (S (north 3)) θ (S x) = S (azimuth 3 θ x) := by
    simpa only [hS.wedgeMap_three, azimuth] using hS.isOrth.turn_wedgeMap (north 3) θ x
  rw [e', ← e, mul_apply_eq_comp, hS.isOrth.map_vadj_apply, mul_apply_eq_comp]

lemma IsRot.exists_turn (hR : IsRot R) (hd : d = 2 ∨ d = 3) :
    ∃ a : Biv d, ‖a‖ = 1 ∧ ∃ θ, R = turn a θ := by
  rcases hd with rfl | rfl
  · exact ⟨_, norm_north (.inl rfl), hR.exists_azimuth (.inl rfl)
      (by rw [hR.wedgeMap_two, one_apply_eq_self])⟩
  · obtain ⟨a, ha, h⟩ := hR.exists_fixed_three
    exact ⟨a, ha, hR.exists_turn_three ha h⟩

lemma IsRot.cayleyRot_cayleyInv (hR : IsRot R) (hd : d = 2 ∨ d = 3)
    (h : cayleyDen R ≠ 0) : cayleyRot (cayleyInv R) = R := by
  obtain ⟨a, ha, θ, rfl⟩ := hR.exists_turn hd
  rw [cayleyDen_turn ha] at h
  rw [cayleyInv, cayleyDen_turn ha, unspin_turn, cayleyRot_sin ha h]

lemma IsRot.cayleyDen_bounds (hR : IsRot R) (hd : d = 2 ∨ d = 3) :
    cayleyDen R ∈ Set.Icc 0 2 := by
  obtain ⟨a, ha, θ, rfl⟩ := hR.exists_turn hd
  rw [cayleyDen_turn ha]
  constructor
  · linarith [neg_one_le_cos θ]
  · linarith [cos_le_one θ]

lemma range_cayleyRot (hd : d = 2 ∨ d = 3) :
    Set.range (@cayleyRot d) = {R | IsRot R ∧ cayleyDen R ≠ 0} := by
  ext R
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨isRot_cayleyRot hd a, (cayleyDen_cayleyRot_pos a).ne'⟩
  · rintro ⟨hR, h⟩
    exact ⟨_, hR.cayleyRot_cayleyInv hd h⟩

end OAI.MathematicalPhysics.NewtonianGravity
