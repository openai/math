module

public import OAI.MathematicalPhysics.NewtonianGravity.Geographic
public import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Geographic angular momentum and the attitude

Algebra for the geographic charts:

* Center operations (components, symmetries, area constraint variable).
* Attitude frame and total angular momentum (`attJ`):
  component formulas, reduction solving for latitude on a vertical level,
  symmetries.
-/

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed RealInnerProductSpace
variable {d : ℕ} (hd : d = 2 ∨ d = 3)

/-! ## Center operations -/

namespace Center

open Symp

lemma pair1_two (x : Center 2) : pair1 2 x = x := rfl
lemma pair1_three (x : Center 3) : pair1 3 x = x.1 := rfl
lemma pair2_two (x : Center 2) : pair2 2 x = 0 := rfl
lemma pair2_three (x : Center 3) : pair2 3 x = x.2 := rfl

lemma pack_two (x) : pack 2 x = x.1 := rfl
lemma pack_three (x) : pack 3 x = x := rfl

include hd in
lemma pair1_pack (x) : pair1 d (pack d x) = x.1 := by rcases hd with rfl | rfl <;> rfl

include hd in
lemma pack_pairs (x : Center d) : pack d (pair1 d x, pair2 d x) = x := by
  rcases hd with rfl | rfl <;> rfl

include hd in
lemma ext_pair {x y : Center d} (h1 : pair1 d x = pair1 d y)
    (h2 : pair2 d x = pair2 d y) : x = y := by
  conv_lhs => rw [← pack_pairs hd x, h1, h2, pack_pairs hd]

include hd in
lemma inner_qq_pp (x y : Center d) :
    ⟪qq d x, pp d y⟫ = (pair1 d x).1 * (pair1 d y).2 + (pair2 d x).1 * (pair2 d y).2 := by
  rw [real_inner_comm]
  rcases hd with rfl | rfl
  · simp [pair1_two, pair2_two, PiLp.inner_apply]
    rfl
  · simp [pair1_three, pair2_three, PiLp.inner_apply, Fin.sum_univ_two]
    rfl

lemma meridian_two (x : Center 2) : meridian 2 x = -x := rfl
lemma meridian_three (x : Center 3) : meridian 3 x = (-x.1, x.2) := rfl
lemma equator_two (x : Center 2) : equator 2 x = x := rfl
lemma equator_three (x : Center 3) : equator 3 x = (x.1, -x.2) := rfl
lemma incl_apply (x : Center 2) : incl x = (x, 0) := rfl
lemma rev_two (x : Center 2) : rev 2 x = (x.1, -x.2) := rfl
lemma rev_three (x : Center 3) :
    rev 3 x = ((x.1.1, -x.1.2), (x.2.1, -x.2.2)) := rfl

lemma pair1_incl (x : Center 2) : pair1 3 (incl x) = x := rfl
lemma pair2_incl (x : Center 2) : pair2 3 (incl x) = 0 := rfl

include hd in
lemma rev_eq : rev d = scaleP d (-1) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rcases hd with rfl | rfl
  · simp [rev_two, scaleP_two]
  · simp [rev_three, scaleP_three]

lemma pair1_meridian (x : Center d) :
    pair1 d (meridian d x) = -pair1 d x := by
  match d with
  | 2 | 3 => rfl
  | 0 | 1 | _ + 4 => exact (neg_zero (G := Pair)).symm

lemma pair1_equator (x : Center d) :
    pair1 d (equator d x) = pair1 d x := by
  match d with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

lemma pair1_scaleP (a : ℝ) (x : Center d) :
    pair1 d (scaleP d a x) = ((pair1 d x).1, a * (pair1 d x).2) := by
  match d with
  | 2 | 3 => rfl
  | 0 | 1 | _ + 4 => exact Prod.ext rfl (mul_zero a).symm

lemma pair1_rev (x : Center d) :
    pair1 d (rev d x) = ((pair1 d x).1, -(pair1 d x).2) := by
  match d with
  | 2 | 3 => rfl
  | 0 | 1 | _ + 4 => exact Prod.ext rfl (neg_zero).symm

lemma pair2_meridian (x : Center d) :
    pair2 d (meridian d x) = pair2 d x := by
  match d with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

lemma pair2_equator (x : Center d) :
    pair2 d (equator d x) = -pair2 d x := by
  match d with
  | 3 => rfl
  | 0 | 1 | 2 | _ + 4 => exact (neg_zero (G := Pair)).symm

lemma pair2_scaleP (a : ℝ) (x : Center d) :
    pair2 d (scaleP d a x) = ((pair2 d x).1, a * (pair2 d x).2) := by
  match d with
  | 3 => rfl
  | 0 | 1 | 2 | _ + 4 => exact Prod.ext rfl (mul_zero a).symm

lemma pair2_rev (x : Center d) :
    pair2 d (rev d x) = ((pair2 d x).1, -(pair2 d x).2) := by
  match d with
  | 3 => rfl
  | 0 | 1 | 2 | _ + 4 => exact Prod.ext rfl (neg_zero).symm

lemma area_two (x : Center 2) : area 2 x = 0 := by simp [area, pair2_two]

lemma area_three (x : Center 3) :
    area 3 x = x.1.1 * x.2.2 - x.2.1 * x.1.2 := rfl

lemma area_three_wedge (x : Center 3) :
    area 3 x = wedge (qq 3 x) (pp 3 x) 0 := by
  rw [area_three, wedge_two]
  rfl

lemma area_zero (d) : area d 0 = 0 := by simp [area]
lemma area_incl (x : Center 2) : area 3 (incl x) = 0 := by simp [area, pair2_incl]

lemma area_smul (a : ℝ) (x : Center d) : area d (a • x) = a ^ 2 * area d x := by
  simp [area]; ring

lemma area_scaleP (a : ℝ) (x : Center d) : area d (scaleP d a x) = a * area d x := by
  simp only [area, pair1_scaleP, pair2_scaleP]
  ring

lemma area_rev (x : Center d) : area d (rev d x) = -area d x := by
  simp [area, pair1_rev, pair2_rev]
  rw [add_comm, sub_eq_add_neg]

lemma area_meridian (x : Center d) : area d (meridian d x) = -area d x := by
  simp [area, pair1_meridian, pair2_meridian]
  rw [add_comm, sub_eq_add_neg]

lemma area_equator (x : Center d) : area d (equator d x) = -area d x := by
  simp [area, pair1_equator, pair2_equator]
  rw [add_comm, sub_eq_add_neg]

include hd in
lemma qq_meridian (x : Center d) :
    qq d (meridian d x) = flipAxis (d - 1) 0 (qq d x) := by
  ext j
  rw [flipAxis_apply_apply]
  rcases hd with rfl | rfl <;> fin_cases j <;> rfl

include hd in
lemma qq_equator (x : Center d) :
    qq d (equator d x) = flipAxis (d - 1) 1 (qq d x) := by
  ext j
  rw [flipAxis_apply_apply]
  rcases hd with rfl | rfl <;> fin_cases j <;> rfl

lemma tailIncl_qq_incl (x : Center 2) :
    tailIncl 3 (qq 3 (incl x)) = planeIncl (tailIncl 2 (qq 2 x)) := by
  rw [tailIncl_three, tailIncl_two, qq_3_1, map_smul, planeIncl_axis_one, incl_apply]
  rw [show (0 : Pair).1 = 0 from rfl, zero_smul, add_zero]
  rfl

include hd in
lemma pp_meridian (x : Center d) :
    pp d (meridian d x) = flipAxis (d - 1) 0 (pp d x) := by
  ext j
  rw [flipAxis_apply_apply]
  rcases hd with rfl | rfl <;> fin_cases j <;> rfl

include hd in
lemma pp_equator (x : Center d) :
    pp d (equator d x) = flipAxis (d - 1) 1 (pp d x) := by
  ext j
  rw [flipAxis_apply_apply]
  rcases hd with rfl | rfl <;> fin_cases j <;> rfl

lemma tailIncl_pp_incl (x : Center 2) :
    tailIncl 3 (pp 3 (incl x)) = planeIncl (tailIncl 2 (pp 2 x)) := by
  rw [tailIncl_three, tailIncl_two, pp_3_1, map_smul, planeIncl_axis_one, incl_apply]
  rw [show (0 : Pair).2 = 0 from rfl, zero_smul, add_zero]
  rfl

include hd in
lemma preserves_meridian : Preserves (centerForm d) (centerForm d) (meridian d) := by
  intro x y
  simp only [centerForm_apply, qq_meridian hd, pp_meridian hd,
    (isOrth_flipAxis _ _).inner_map_map]

include hd in
lemma preserves_equator : Preserves (centerForm d) (centerForm d) (equator d) := by
  intro x y
  simp only [centerForm_apply, qq_equator hd, pp_equator hd,
    (isOrth_flipAxis _ _).inner_map_map]

lemma preserves_incl : Preserves (centerForm 2) (centerForm 3) incl := by
  intro x y
  rw [centerForm_three, centerForm_two, prodForm_apply, incl_apply, incl_apply]
  simp

lemma preserves_scaleP (d : ℕ) (a : ℝ) :
    Preserves (a • centerForm d) (centerForm d) (scaleP d a) := by
  intro x y
  simp [centerForm_apply, inner_smul_right, mul_sub]

include hd in
lemma preserves_rev : Preserves (-(centerForm d)) (centerForm d) (rev d) := by
  rw [rev_eq hd]
  intro x y
  rw [preserves_scaleP d (-1) x y]
  exact neg_one_mul (centerForm d x y)

end Center

/-! ## Attitude -/

namespace Geographic

open Center

variable {s : Center d}

lemma front_two : front 2 = 0 := by simp [front, axis_of_ge (le_refl 2)]
lemma east_two : east 2 = 0 := by simp [east, axis_of_ge (le_refl 2)]
lemma front_three : front 3 = axis 3 0 := cross_axis_12
lemma east_three : east 3 = axis 3 1 := cross_axis_20

include hd in
lemma sum_poles (a : Biv d) :
    ⟪a, front d⟫ • front d + ⟪a, east d⟫ • east d + ⟪a, north d⟫ • north d = a := by
  rcases hd with rfl | rfl
  · rw [front_two, east_two, smul_zero, zero_add, zero_add, inner_biv_two,
      north_two_apply, mul_one]
    exact (biv_two_eq a).symm
  · rw [front_three, east_three, north_three, inner_axis_right (by decide : 0 < 3),
      inner_axis_right (by decide : 1 < 3), inner_axis_right (by decide : 2 < 3)]
    exact sum_axis_three a

lemma frame_two (θ lat : ℝ) : frame 2 θ lat = azimuth 2 θ := by
  rw [frame, east_two, turn_pole_zero, mul_one]

lemma frame_lat_zero (d) (θ) : frame d θ 0 = azimuth d θ := by
  rw [frame, neg_zero, turn_zero, mul_one]

lemma attFrame_zero (d) : attFrame (0 : Center d) = 1 := by
  simp [attFrame, frame_lat_zero, azimuth_zero]

lemma turn_east_axis_zero (lat) :
    turn (east 3) lat (axis 3 0) =
      Real.cos lat • axis 3 0 - Real.sin lat • axis 3 2 := by
  rw [east_three, turn_three_apply (norm_axis (by decide)), wedge_swap, cross_axis_01,
    inner_axis_axis]
  simp [sub_eq_add_neg]

lemma turn_east_axis_two (lat) :
    turn (east 3) lat (axis 3 2) =
      Real.cos lat • axis 3 2 + Real.sin lat • axis 3 0 := by
  rw [east_three, turn_three_apply (norm_axis (by decide)), cross_axis_12, inner_axis_axis]
  simp

include hd

lemma isRot_frame (θ lat : ℝ) : IsRot (frame d θ lat) := by
  refine (isRot_azimuth hd _).mul ?_
  rcases hd with rfl | rfl
  · rw [east_two, turn_pole_zero]
    exact IsRot.one
  · rw [east_three]
    exact isRot_turn (Or.inr rfl) (norm_axis (by decide)) _

lemma isRot_attFrame (s : Center d) : IsRot (attFrame s) := isRot_frame hd ..

lemma frame_axis_one (θ lat) :
    frame d θ lat (axis d 1) = azimuth d θ (axis d 1) := by
  rcases hd with rfl | rfl
  · rw [frame_two]
  · rw [frame, mul_apply_eq_comp, east_three, turn_three_self]

lemma attFrame_axis_zero (s : Center d) :
    attFrame s (axis d 0) =
      Real.cos (pair2 d s).1 • azimuth d (pair1 d s).1 (axis d 0) +
      Real.sin (pair2 d s).1 • axis d 2 := by
  rcases hd with rfl | rfl
  · simp [attFrame, frame_two, pair2_two]
  · rw [attFrame, frame, mul_apply_eq_comp, turn_east_axis_zero, Real.cos_neg, Real.sin_neg,
      neg_smul, sub_neg_eq_add, map_add, map_smul, map_smul, azimuth_axis_two]

lemma wedgeMap_frame_east (θ lat) :
    wedgeMap (frame d θ lat) (east d) = wedgeMap (azimuth d θ) (east d) := by
  rcases hd with rfl | rfl
  · rw [frame_two]
  · rw [(isRot_frame (Or.inr rfl) θ lat).wedgeMap_three,
      (isRot_azimuth (Or.inr rfl) θ).wedgeMap_three, east_three, frame_axis_one (Or.inr rfl)]

lemma attFrame_vertical (s : Center d) :
    wedgeMap (vadj (attFrame s)) (north d) =
      Real.cos (pair2 d s).1 • north d + Real.sin (pair2 d s).1 • front d := by
  rw [attFrame, frame, vadj_mul_V, vadj_turn, neg_neg, vadj_azimuth, wedgeMap_mul,
      mul_apply_eq_comp, wedgeMap_azimuth_north hd]
  rcases hd with rfl | rfl
  · simp [east_two, pair2_two, turn_zero, wedgeMap_one]
  · have hn : ‖east 3‖ = 1 := by rw [east_three]; exact norm_axis (by decide)
    rw [(isRot_turn (Or.inr rfl) hn _).wedgeMap_three, north_three, front_three,
      turn_east_axis_two]

omit hd

lemma FullOK.cos_pos (hs : FullOK s) : 0 < Real.cos (pair2 d s).1 :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hs)

lemma fullOK_two (s : Center 2) : FullOK s := by
  simpa [FullOK, pair2_two] using Real.pi_div_two_pos

lemma fullOK_zero (d) : FullOK (0 : Center d) := by
  simpa [FullOK] using Real.pi_div_two_pos

lemma attBodyJ_two (s : Center 2) (u) : attBodyJ s u = s.2 • north 2 := by
  simp [attBodyJ, front_two, pair1_two, pair2_two]

lemma attJ_two (s : Center 2) (u) : attJ s u = s.2 • north 2 := by
  rw [attJ, (isRot_attFrame (Or.inl rfl) s).wedgeMap_two, attBodyJ_two, one_apply_eq_self]

lemma inner_attBodyJ_front (s : Center 3) (u) :
    ⟪attBodyJ s u, front 3⟫ = u := by
  unfold attBodyJ
  rw [front_three, east_three, north_three, inner_add_left, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, inner_axis_axis, inner_axis_axis, inner_axis_axis]
  simp

include hd

lemma inner_attBodyJ_east (s : Center d) (u) :
    ⟪attBodyJ s u, east d⟫ = -(pair2 d s).2 := by
  rcases hd with rfl | rfl
  · simp [east_two, pair2_two]
  · unfold attBodyJ
    rw [front_three, east_three, north_three, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_axis_axis,
      inner_axis_axis, inner_axis_axis]
    simp

lemma inner_attBodyJ_north (s : Center d) (u) :
    ⟪attBodyJ s u, north d⟫ =
      ((pair1 d s).2 - Real.sin (pair2 d s).1 * u) / Real.cos (pair2 d s).1 := by
  unfold attBodyJ
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_north hd]
  rcases hd with rfl | rfl
  · simp [front_two, east_two]
  · rw [front_three, east_three, north_three, inner_axis_axis, inner_axis_axis]
    simp

lemma inner_attJ_north (hs : FullOK s) (u) :
    ⟪attJ s u, north d⟫ = (pair1 d s).2 := by
  rw [attJ, inner_wedgeMap_left, attFrame_vertical hd, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_attBodyJ_north hd,
    mul_div_cancel₀ _ hs.cos_pos.ne']
  rcases hd with rfl | rfl
  · simp [pair2_two]
  · rw [inner_attBodyJ_front, sub_add_cancel]

lemma inner_attJ_wedgeMap_attFrame (s : Center d) (u) (a : Biv d) :
    ⟪attJ s u, wedgeMap (attFrame s) a⟫ = ⟪attBodyJ s u, a⟫ :=
  (isRot_attFrame hd s).isOrth.isOrth_wedgeMap.inner_map_map _ _

lemma inner_attJ_east (s : Center d) (u) :
    ⟪attJ s u, wedgeMap (attFrame s) (east d)⟫ = -(pair2 d s).2 := by
  rw [inner_attJ_wedgeMap_attFrame hd, inner_attBodyJ_east hd]

omit hd in
lemma inner_attJ_front (s : Center 3) (u) :
    ⟪attJ s u, attFrame s (axis 3 0)⟫ = u := by
  rw [← front_three, ← (isRot_attFrame (Or.inr rfl) s).wedgeMap_three,
    inner_attJ_wedgeMap_attFrame (Or.inr rfl), inner_attBodyJ_front]

lemma attBodyJ_eq (hs : FullOK s) {u : ℝ} {b : Biv d}
    (hax : d = 3 → ⟪b, front d⟫ = u)
    (he : ⟪b, east d⟫ = -(pair2 d s).2)
    (hz : ⟪wedgeMap (attFrame s) b, north d⟫ = (pair1 d s).2) :
    attBodyJ s u = b := by
  rw [inner_wedgeMap_left, attFrame_vertical hd, inner_add_right, real_inner_smul_right,
    real_inner_smul_right] at hz
  have hz' : Real.sin (pair2 d s).1 * ⟪b, front d⟫ = Real.sin (pair2 d s).1 * u := by
    rcases hd with rfl | rfl
    · simp [pair2_two]
    · rw [hax rfl]
  rw [hz'] at hz
  have ha : ⟪b, front d⟫ • front d = u • front d := by
    rcases hd with rfl | rfl
    · simp [front_two]
    · rw [hax rfl]
  unfold attBodyJ
  dsimp only
  rw [← hz, add_sub_cancel_right, mul_div_cancel_left₀ _ hs.cos_pos.ne',
    ← ha, sub_eq_add_neg, ← neg_smul, ← he, sum_poles hd]

lemma attJ_eq_iff (hs : FullOK s) (u) (J : Biv d) :
    attJ s u = J ↔
    (d = 3 → ⟪J, wedgeMap (attFrame s) (front d)⟫ = u) ∧
      ⟪J, wedgeMap (attFrame s) (east d)⟫ = -(pair2 d s).2 ∧
      ⟪J, north d⟫ = (pair1 d s).2 := by
  constructor
  · rintro rfl
    refine ⟨?_, inner_attJ_east hd _ _, inner_attJ_north hd hs u⟩
    intro h
    subst d
    rw [inner_attJ_wedgeMap_attFrame hd, inner_attBodyJ_front]
  · rintro ⟨ha, he, hz⟩
    have hi := (isRot_attFrame hd s).isOrth.isOrth_wedgeMap.map_vadj_apply J
    apply Eq.trans _ hi
    refine congrArg _ (attBodyJ_eq hd hs ?_ ?_ ?_)
    · intro h
      rw [vadj_inner_left, ha h]
    · rw [vadj_inner_left, he]
    · rw [hi, hz]

lemma inner_north_attFrame_east (s : Center d) :
    ⟪north d, wedgeMap (attFrame s) (east d)⟫ = 0 := by
  rw [real_inner_comm, inner_wedgeMap_left, attFrame_vertical hd, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  rcases hd with rfl | rfl
  · simp [east_two]
  · rw [front_three, east_three, north_three, inner_axis_axis, inner_axis_axis]
    simp

omit hd in
lemma inner_north_attFrame_front (s : Center 3) :
    ⟪north 3, wedgeMap (attFrame s) (front 3)⟫ = Real.sin (pair2 3 s).1 := by
  rw [real_inner_comm, inner_wedgeMap_left, attFrame_vertical (Or.inr rfl), inner_add_right,
    real_inner_smul_right, real_inner_smul_right, front_three, north_three, inner_axis_axis,
    inner_axis_axis]
  simp

lemma attJ_eq_north_iff (hs : FullOK s) (j u : ℝ) :
    attJ s u = j • north d ↔
      (d = 3 → j * Real.sin (pair2 d s).1 = u) ∧ (pair2 d s).2 = 0 ∧ j = (pair1 d s).2 := by
  rw [attJ_eq_iff hd hs, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_north_attFrame_east hd, mul_zero, eq_comm (a := 0), neg_eq_zero,
    real_inner_self_eq_norm_sq, norm_north hd, one_pow, mul_one]
  exact and_congr_left fun _ => forall_congr' fun h => by subst d; rw [inner_north_attFrame_front]

/-! ### Reduction -/

omit hd

lemma reducedAtt_two (θ j u) : reducedAtt 2 θ j u = (θ, j) := rfl

lemma reducedAtt_three (θ j u) :
    reducedAtt 3 θ j u = ((θ, j), (Real.arcsin (u / j), 0)) := rfl

lemma abs_arcsin_lt {x} : |Real.arcsin x| < Real.pi / 2 ↔ |x| < 1 := by
  rw [abs_lt, abs_lt, Real.arcsin_lt_pi_div_two, Real.neg_pi_div_two_lt_arcsin]

lemma div_small {j u : ℝ} (h : |u| < |j|) : |u / j| < 1 := by
  rw [abs_div, div_lt_one ((abs_nonneg _).trans_lt h)]
  exact h

include hd
variable {j u : ℝ}

lemma pair1_reducedAtt (θ j u) : pair1 d (reducedAtt d θ j u) = (θ, j) :=
  pair1_pack hd _

lemma pair2_snd_reducedAtt (θ j u) : (pair2 d (reducedAtt d θ j u)).2 = 0 := by
  rcases hd with rfl | rfl <;> rfl

lemma fullOK_reducedAtt (hu : d = 3 → |u| < |j|) (θ) : FullOK (reducedAtt d θ j u) := by
  rcases hd with rfl | rfl
  · exact fullOK_two _
  · exact abs_arcsin_lt.mpr (div_small (hu rfl))

lemma fullOK_reducedAtt_zero (θ j) : FullOK (reducedAtt d θ j 0) := by
  rcases hd with rfl | rfl
  · exact fullOK_two _
  · apply (abs_arcsin_lt (x := 0 / j)).mpr
    simp

lemma attJ_reducedAtt (hu : d = 3 → |u| < |j|) (θ) :
    attJ (reducedAtt d θ j u) u = j • north d := by
  rw [attJ_eq_north_iff hd (fullOK_reducedAtt hd hu θ), pair1_reducedAtt hd]
  refine ⟨?_, pair2_snd_reducedAtt hd .., rfl⟩
  intro h
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (div_small (hu h))
  have hj : j ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt (hu h))
  subst d
  change j * Real.sin (Real.arcsin (u / j)) = u
  rw [Real.sin_arcsin h₁.le h₂.le, mul_div_cancel₀ _ hj]

lemma attJ_reducedAtt_zero (θ j) :
    attJ (reducedAtt d θ j 0) 0 = j • north d := by
  rw [attJ_eq_north_iff hd (fullOK_reducedAtt_zero hd ..), pair1_reducedAtt hd]
  refine ⟨?_, pair2_snd_reducedAtt hd .., rfl⟩
  intro h
  subst d
  simp [reducedAtt_three, pair2_three]

lemma vertical_iff (hs : FullOK s) (hj : d = 3 → j ≠ 0) (u) :
    attJ s u = j • north d ↔
    (d = 3 → |u| < |j|) ∧ s = reducedAtt d (pair1 d s).1 j u := by
  constructor
  · rw [attJ_eq_north_iff hd hs]
    rintro ⟨hu, he, hj'⟩
    have harc (h : d = 3) : Real.arcsin (u / j) = (pair2 d s).1 := by
      obtain ⟨h₁, h₂⟩ := abs_lt.mp hs
      rw [← hu h, mul_div_cancel_left₀ _ (hj h), Real.arcsin_sin h₁.le h₂.le]
    refine ⟨fun h => ?_, ext_pair hd ?_ ?_⟩
    · rw [← div_lt_one (abs_pos.mpr (hj h)), ← abs_div, ← abs_arcsin_lt, harc h]
      exact hs
    · rw [pair1_reducedAtt hd, hj']
    · rcases hd with rfl | rfl
      · rfl
      · exact Prod.ext (harc rfl).symm he
  · rintro ⟨hu, he⟩
    rw [he, attJ_reducedAtt hd hu]

/-! ### Symmetries -/

omit hd

lemma wedgeMap_flipAxis_one_east (d) :
    wedgeMap (flipAxis d 1) (east d) = east d := by
  simp [east, wedgeMap_wedge, flipAxis_axis]

lemma wedgeMap_flipAxis_two_east (d) :
    wedgeMap (flipAxis d 2) (east d) = -east d := by
  simp [east, wedgeMap_wedge, flipAxis_axis]

lemma wedgeMap_flipAxis_one_front (d) :
    wedgeMap (flipAxis d 1) (front d) = -front d := by
  simp [front, wedgeMap_wedge, flipAxis_axis]

lemma wedgeMap_flipAxis_two_front (d) :
    wedgeMap (flipAxis d 2) (front d) = -front d := by
  simp [front, wedgeMap_wedge, flipAxis_axis]

lemma attFrame_meridian (s : Center d) :
    attFrame (meridian d s) * flipAxis d 1 = flipAxis d 1 * attFrame s := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [attFrame, frame, pair1_meridian, pair2_meridian, Prod.fst_neg,
    mul_apply_eq_comp]
  rw [flipAxis_azimuth_one, ← (isOrth_flipAxis d _).turn_wedgeMap,
    wedgeMap_flipAxis_one_east]

lemma attBodyJ_meridian (s : Center d) (u) :
    attBodyJ (meridian d s) (-u) = wedgeMap (flipAxis d 1) (attBodyJ s u) := by
  simp [attBodyJ, pair1_meridian, pair2_meridian, wedgeMap_flipAxis_one_front,
    wedgeMap_flipAxis_one_east]
  rw [← neg_smul, ← neg_div, sub_eq_add_neg, neg_add, neg_neg]

lemma attJ_meridian (s : Center d) (u) :
    attJ (meridian d s) (-u) = wedgeMap (flipAxis d 1) (attJ s u) := by
  rw [attJ, attJ, attBodyJ_meridian, ← mul_apply_eq_comp, ← wedgeMap_mul,
    attFrame_meridian, wedgeMap_mul, mul_apply_eq_comp]

include hd in
lemma meridian_reducedAtt (θ j u) :
    meridian d (reducedAtt d θ j u) = reducedAtt d (-θ) (-j) (-u) := by
  rcases hd with rfl | rfl
  · rfl
  · simp [meridian_three, reducedAtt_three]

lemma attFrame_equator (s : Center d) :
    attFrame (equator d s) * flipAxis d 2 = flipAxis d 2 * attFrame s := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [attFrame, frame, pair1_equator, pair2_equator, Prod.fst_neg,
    mul_apply_eq_comp]
  rw [flipAxis_azimuth_two, ← (isOrth_flipAxis d _).turn_wedgeMap,
    wedgeMap_flipAxis_two_east, turn_pole_neg]

lemma attBodyJ_equator (s : Center d) (u) :
    attBodyJ (equator d s) (-u) = wedgeMap (flipAxis d 2) (attBodyJ s u) := by
  simp [attBodyJ, pair1_equator, pair2_equator, wedgeMap_flipAxis_two_front,
    wedgeMap_flipAxis_two_east]

lemma attJ_equator (s : Center d) (u) :
    attJ (equator d s) (-u) = wedgeMap (flipAxis d 2) (attJ s u) := by
  rw [attJ, attJ, attBodyJ_equator, ← mul_apply_eq_comp, ← wedgeMap_mul,
    attFrame_equator, wedgeMap_mul, mul_apply_eq_comp]

include hd in
lemma equator_reducedAtt (θ j u) :
    equator d (reducedAtt d θ j u) = reducedAtt d θ j (-u) := by
  rcases hd with rfl | rfl
  · rfl
  · simp [equator_three, reducedAtt_three, neg_div]

lemma attFrame_scaleP (a : ℝ) (s : Center d) :
    attFrame (scaleP d a s) = attFrame s := by simp [attFrame, pair1_scaleP, pair2_scaleP]

lemma attFrame_rev (s : Center d) : attFrame (rev d s) = attFrame s := by
  simp [attFrame, pair1_rev, pair2_rev]

lemma attBodyJ_scaleP (a : ℝ) (s : Center d) (u) :
    attBodyJ (scaleP d a s) (a * u) = a • attBodyJ s u := by
  simp only [attBodyJ, pair1_scaleP, pair2_scaleP, smul_add, smul_sub, smul_smul]
  rw [mul_left_comm _ a u, ← mul_sub, mul_div_assoc]

lemma attJ_scaleP (a : ℝ) (s : Center d) (u) :
    attJ (scaleP d a s) (a * u) = a • attJ s u := by
  rw [attJ, attBodyJ_scaleP, attFrame_scaleP, map_smul, attJ]

lemma attBodyJ_rev (s : Center d) (u) :
    attBodyJ (rev d s) (-u) = -attBodyJ s u := by
  simp only [attBodyJ, pair1_rev, pair2_rev, mul_neg]
  rw [← neg_sub', neg_div]
  rw [neg_smul, neg_smul, neg_smul, neg_add, neg_sub']

lemma attJ_rev (s : Center d) (u) : attJ (rev d s) (-u) = -attJ s u := by
  rw [attJ, attBodyJ_rev, attFrame_rev, map_neg, attJ]

include hd in
lemma scaleP_reducedAtt {a : ℝ} (ha : a ≠ 0) (θ j u) :
    scaleP d a (reducedAtt d θ j u) = reducedAtt d θ (a * j) (a * u) := by
  rcases hd with rfl | rfl
  · rfl
  · simp [reducedAtt_three, scaleP_three, mul_div_mul_left _ _ ha]

include hd in
lemma rev_reducedAtt (θ j u) :
    rev d (reducedAtt d θ j u) = reducedAtt d θ (-j) (-u) := by
  simp [rev_eq hd, scaleP_reducedAtt hd (neg_ne_zero.mpr one_ne_zero)]

lemma attFrame_incl (s : Center 2) : attFrame (incl s) = azimuth 3 s.1 := by
  simp [attFrame, pair1_incl, pair2_incl, frame_lat_zero]

lemma attFrame_incl_apply (s : Center 2) (x : V 2) :
    attFrame (incl s) (planeIncl x) = planeIncl (attFrame s x) := by
  rw [attFrame_incl, azimuth_planeIncl, attFrame, frame_two, pair1_two]

lemma attBodyJ_incl (s : Center 2) :
    attBodyJ (incl s) 0 = s.2 • north 3 := by
  simp [attBodyJ, pair1_incl, pair2_incl]

lemma attJ_incl (s : Center 2) : attJ (incl s) 0 = s.2 • north 3 := by
  rw [attJ, attBodyJ_incl, attFrame_incl, map_smul, wedgeMap_azimuth_north (Or.inr rfl)]

lemma incl_reducedAtt (θ j u) :
    incl (reducedAtt 2 θ j u) = reducedAtt 3 θ j 0 := by
  simp [incl_apply, reducedAtt_two, reducedAtt_three]
  rfl

include hd in
lemma attFrame_shift (θ) (s : Center d) :
    attFrame (pack d ((θ, 0), 0) + s) = azimuth d θ * attFrame s := by
  have h : pair2 d (pack d ((θ, 0), 0)) = 0 := by rcases hd with rfl | rfl <;> rfl
  simp [attFrame, frame, pair1_pack hd, h, azimuth_add hd, mul_assoc]

include hd in
lemma attBodyJ_shift (θ) (s : Center d) (u) :
    attBodyJ (pack d ((θ, 0), 0) + s) u = attBodyJ s u := by
  have h : pair2 d (pack d ((θ, 0), 0)) = 0 := by rcases hd with rfl | rfl <;> rfl
  simp [attBodyJ, pair1_pack hd, h]

include hd in
lemma attJ_shift (θ) (s : Center d) (u) :
    attJ (pack d ((θ, 0), 0) + s) u = wedgeMap (azimuth d θ) (attJ s u) := by
  rw [attJ, attBodyJ_shift hd, attFrame_shift hd, wedgeMap_mul, mul_apply_eq_comp, attJ]

lemma reducedAtt_shift (d) (φ θ j u) :
    reducedAtt d (φ + θ) j u = pack d ((φ, 0), 0) + reducedAtt d θ j u := by
  simp [reducedAtt, ← map_add, Prod.mk_add_mk]

end Geographic
end OAI.MathematicalPhysics.NewtonianGravity
