module

public import OAI.MathematicalPhysics.NewtonianGravity.Attitude
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Geographic

open Center
open scoped FastNormed RealInnerProductSpace

variable {d : ℕ} (hd : d = 2 ∨ d = 3)

open ContinuousLinearMap renaming map_zero → clm_zero, map_add → clm_add, map_smul → clm_smul

local notation "X" => axis d 0

/-! ## Latitude, longitude and the geographic frame -/

section

local notation "Y" => axis d 1
local notation "Z" => axis d 2

variable {s : Center d} {n : V d} {θ₀ : ℝ}

lemma inner_axis_two_azimuth (θ) (n : V d) :
    ⟪axis d 2, azimuth d θ n⟫ = ⟪Z, n⟫ := by
  rw [← vadj_inner_left, vadj_azimuth, azimuth_axis_two]

lemma latitude_two (n : V 2) : latitude n = 0 := by
  simp [latitude, axis_of_ge (le_refl 2)]

lemma latitude_azimuth (θ) (n : V d) : latitude (azimuth d θ n) = latitude n := by
  rw [latitude, inner_axis_two_azimuth, latitude]

include hd

/-! ### Reading back -/

lemma spin_north_azimuth (θ) (n : V d) :
    spin (north d) (azimuth d θ n) = azimuth d θ (spin (north d) n) := by
  rw [← (isRot_azimuth hd _).isOrth.spin_wedgeMap, wedgeMap_azimuth_north hd]

lemma spin_north_attFrame (s : Center d) :
    spin (north d) (attFrame s X) = Real.cos (pair2 d s).1 • attFrame s Y := by
  have hz : spin (north d) Z = 0 := by simp [spin_north, inner_axis_axis]
  rw [attFrame_axis_zero hd, clm_add, clm_smul, clm_smul, hz, smul_zero, add_zero,
    spin_north_azimuth hd, spin_north_axis_zero, attFrame, frame_axis_one hd]

lemma norm_attFrame_axis_zero (s : Center d) : ‖attFrame s X‖ = 1 := by
  rw [(isRot_attFrame hd _).isOrth.norm_map]
  exact norm_axis (by omega)

lemma norm_attFrame_axis_one (s : Center d) : ‖attFrame s Y‖ = 1 := by
  rw [(isRot_attFrame hd _).isOrth.norm_map]
  exact norm_axis (by omega)

lemma spin_north_attFrame_ne (hs : FullOK s) :
    spin (north d) (attFrame s X) ≠ 0 := by
  rw [spin_north_attFrame hd]
  exact smul_ne_zero hs.cos_pos.ne' (norm_ne_zero_iff.mp (by rw [norm_attFrame_axis_one hd]; simp))

lemma geoFrame_attFrame (hs : FullOK s) :
    geoFrame (attFrame s X) = attFrame s := by
  rw [geoFrame, spin_north_attFrame hd, unitDir_smul hs.cos_pos,
    unitDir_eq_self (norm_attFrame_axis_one hd _), (isRot_attFrame hd _).mkFrame_axes hd]

lemma inner_axis_two_attFrame (s : Center d) :
    ⟪Z, attFrame s X⟫ = Real.sin (pair2 d s).1 := by
  rw [attFrame_axis_zero hd, inner_add_right, real_inner_smul_right, inner_axis_two_azimuth,
    real_inner_smul_right, inner_axis_axis, inner_axis_axis]
  rcases hd with rfl | rfl
  · simp [pair2_two]
  · simp

lemma latitude_attFrame (hs : FullOK s) :
    latitude (attFrame s X) = (pair2 d s).1 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hs
  rw [latitude, inner_axis_two_attFrame hd, Real.arcsin_sin h₁.le h₂.le]

lemma attFrame_cos_sin (s : Center d) (θ₀ : ℝ) :
    ⟪X, azimuth d (-θ₀) (attFrame s X)⟫ =
      Real.cos (pair2 d s).1 * Real.cos ((pair1 d s).1 - θ₀) ∧
    ⟪Y, azimuth d (-θ₀) (attFrame s X)⟫ =
      Real.cos (pair2 d s).1 * Real.sin ((pair1 d s).1 - θ₀) := by
  rw [attFrame_axis_zero hd, clm_add, clm_smul, clm_smul, azimuth_axis_two, ← mul_apply_eq_comp,
    ← azimuth_add hd, add_comm (-θ₀), ← sub_eq_add_neg, azimuth_axis_zero (by omega)]
  simp [inner_add_right, real_inner_smul_right, inner_axis_axis,
    show 0 < d by omega, show 1 < d by omega]

lemma longitudeOK_attFrame (hs : FullOK s) (h : |(pair1 d s).1 - θ₀| < Real.pi / 2) :
    LongitudeOK θ₀ (attFrame s X) := by
  rw [LongitudeOK, (attFrame_cos_sin hd s θ₀).1]
  exact mul_pos hs.cos_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))

lemma longitude_attFrame (hs : FullOK s) (h : |(pair1 d s).1 - θ₀| < Real.pi / 2) :
    longitude θ₀ (attFrame s X) = (pair1 d s).1 := by
  obtain ⟨hc, hsn⟩ := attFrame_cos_sin hd s θ₀
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  simp only [longitude, hc, hsn, mul_div_mul_left _ _ hs.cos_pos.ne']
  rw [← Real.tan_eq_sin_div_cos, Real.arctan_tan h₁ h₂, add_sub_cancel]

lemma readAtt_attFrame (hs : FullOK s) (h : |(pair1 d s).1 - θ₀| < Real.pi / 2) (u : ℝ) :
    readAtt θ₀ (attFrame s X) (attJ s u) = s := by
  simp only [readAtt, longitude_attFrame hd hs h, latitude_attFrame hd hs,
    inner_attJ_north hd hs]
  rw [← attFrame, inner_attJ_east hd, neg_neg]
  exact pack_pairs hd s

/-! ### Coverage -/

lemma longitudeOK_iff (θ₀ : ℝ) (n : V d) :
    LongitudeOK θ₀ n ↔ 0 < Real.cos θ₀ * ⟪X, n⟫ + Real.sin θ₀ * ⟪Y, n⟫ := by
  rw [LongitudeOK, ← vadj_inner_left, vadj_azimuth, neg_neg, azimuth_axis_zero (by omega),
    inner_add_left, real_inner_smul_left, real_inner_smul_left]

lemma exists_longitudeOK (hn : spin (north d) n ≠ 0) : ∃ θ₀, LongitudeOK θ₀ n := by
  rcases lt_trichotomy 0 ⟪X, n⟫ with ha | ha | ha
  · exact ⟨0, by simpa [longitudeOK_iff hd]⟩
  · rcases lt_trichotomy 0 ⟪Y, n⟫ with hb | hb | hb
    · exact ⟨Real.pi / 2, by simpa [longitudeOK_iff hd]⟩
    · exact (hn (by simp [spin_north, ha.symm, hb.symm])).elim
    · exact ⟨-(Real.pi / 2), by simpa [longitudeOK_iff hd]⟩
  · exact ⟨Real.pi, by simpa [longitudeOK_iff hd]⟩

lemma sum_xyz (x : V d) :
    ⟪X, x⟫ • X + ⟪Y, x⟫ • Y + ⟪Z, x⟫ • Z = x := by
  rcases hd with rfl | rfl
  · rw [axis_of_ge (le_refl 2), smul_zero, add_zero,
      inner_axis_left (by decide : 0 < 2), inner_axis_left (by decide : 1 < 2)]
    exact sum_axis_two x
  · rw [inner_axis_left (by decide : 0 < 3), inner_axis_left (by decide : 1 < 3),
      inner_axis_left (by decide : 2 < 3)]
    exact sum_axis_three x

lemma sq_xyz (x : V d) :
    ⟪X, x⟫ ^ 2 + ⟪Y, x⟫ ^ 2 + ⟪Z, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  conv_rhs =>
    rw [← real_inner_self_eq_norm_sq]
    lhs
    rw [← sum_xyz hd x]
  simp only [inner_add_left, real_inner_smul_left, sq]

omit hd in
private lemma recover {a b c : ℝ} (ha : 0 < a) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    |c| < 1 ∧
    Real.cos (Real.arcsin c) * Real.cos (Real.arctan (b / a)) = a ∧
    Real.cos (Real.arcsin c) * Real.sin (Real.arctan (b / a)) = b := by
  have hc2 : c ^ 2 < (1 : ℝ) ^ 2 := by
    linarith [sq_pos_of_pos ha, sq_nonneg b]
  refine ⟨abs_lt.mpr (abs_lt_of_sq_lt_sq' hc2 zero_le_one), ?_⟩
  have he : 1 - c ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) := by
    rw [mul_add, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ ha.ne')]
    linarith
  have hs : Real.sqrt (1 + (b / a) ^ 2) ≠ 0 := by positivity
  rw [Real.cos_arcsin, he, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le,
    Real.cos_arctan, Real.sin_arctan]
  constructor
  · rw [mul_assoc, mul_div_cancel₀ _ hs, mul_one]
  · rw [mul_assoc, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ ha.ne']

lemma longitude_components (hn : ‖n‖ = 1) (h : LongitudeOK θ₀ n) :
    |⟪Z, n⟫| < 1 ∧
    Real.cos (latitude n) * Real.cos (longitude θ₀ n - θ₀) = ⟪X, azimuth d (-θ₀) n⟫ ∧
    Real.cos (latitude n) * Real.sin (longitude θ₀ n - θ₀) = ⟪Y, azimuth d (-θ₀) n⟫ := by
  simp only [longitude, latitude, add_sub_cancel_left]
  refine recover h ?_
  rw [← inner_axis_two_azimuth (-θ₀) n, sq_xyz hd,
    (isRot_azimuth hd _).isOrth.norm_map, hn, one_pow]

lemma pair1_readAtt (θ₀) (n : V d) (J) :
    pair1 d (readAtt θ₀ n J) = (longitude θ₀ n, ⟪J, north d⟫) :=
  pair1_pack hd _

lemma pair2_readAtt (θ₀) (n : V d) (J) :
    pair2 d (readAtt θ₀ n J) =
      (latitude n, -⟪J, wedgeMap (frame d (longitude θ₀ n) (latitude n)) (east d)⟫) := by
  rcases hd with rfl | rfl
  · simp [pair2_two, latitude_two, east_two]; rfl
  · rfl

lemma fullOK_readAtt (hn : ‖n‖ = 1) (h : LongitudeOK θ₀ n) (J) :
    FullOK (readAtt θ₀ n J) := by
  rw [FullOK, pair2_readAtt hd]
  exact abs_arcsin_lt.mpr (longitude_components hd hn h).1

lemma attFrame_readAtt_axis (hn : ‖n‖ = 1) (h : LongitudeOK θ₀ n) (J) :
    attFrame (readAtt θ₀ n J) X = n := by
  obtain ⟨hz, hc, hs⟩ := longitude_components hd hn h
  have hc' := (attFrame_cos_sin hd (readAtt θ₀ n J) θ₀).1
  have hs' := (attFrame_cos_sin hd (readAtt θ₀ n J) θ₀).2
  apply (isRot_azimuth hd (-θ₀)).isOrth.injective
  conv_lhs =>
    rw [← sum_xyz hd (azimuth _ _ _), hc', hs', inner_axis_two_azimuth,
      inner_axis_two_attFrame hd, pair1_readAtt hd, pair2_readAtt hd]
    dsimp only
    rw [hc, hs, latitude, Real.sin_arcsin (abs_lt.mp hz).1.le (abs_lt.mp hz).2.le,
      ← inner_axis_two_azimuth (-θ₀) n, sum_xyz hd]

lemma attFrame_readAtt (hn : ‖n‖ = 1) (h : LongitudeOK θ₀ n) (J) :
    attFrame (readAtt θ₀ n J) = geoFrame n := by
  conv_rhs =>
    rw [← attFrame_readAtt_axis hd hn h J, geoFrame_attFrame hd (fullOK_readAtt hd hn h _)]

omit hd in
lemma longitude_sub_lt (θ₀ : ℝ) (n : V d) :
    |longitude θ₀ n - θ₀| < Real.pi / 2 := by
  simp only [longitude, add_sub_cancel_left, abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

lemma spin_ne_of_longitudeOK (hn : ‖n‖ = 1) (h : LongitudeOK θ₀ n) :
    spin (north d) n ≠ 0 := by
  rw [← attFrame_readAtt_axis hd hn h 0]
  exact spin_north_attFrame_ne hd (fullOK_readAtt hd hn h _)

lemma abs_inner_axis_two_lt_one (hn : ‖n‖ = 1) (hne : spin (north d) n ≠ 0) :
    |⟪Z, n⟫| < 1 := by
  obtain ⟨_, h⟩ := exists_longitudeOK hd hne
  exact (longitude_components hd hn h).1

lemma geoFrame_axis (hn : ‖n‖ = 1) (hne : spin (north d) n ≠ 0) :
    geoFrame n X = n := by
  obtain ⟨_, h⟩ := exists_longitudeOK hd hne
  rw [← attFrame_readAtt hd hn h 0, attFrame_readAtt_axis hd hn h]

lemma isRot_geoFrame (hn : ‖n‖ = 1) (hne : spin (north d) n ≠ 0) :
    IsRot (geoFrame n) := by
  obtain ⟨_, h⟩ := exists_longitudeOK hd hne
  rw [← attFrame_readAtt hd hn h 0]
  exact isRot_attFrame hd _

lemma angle_eq_of_attFrame_axis {t : Center d} (hs : FullOK s) (ht : FullOK t)
    (h : attFrame s X = attFrame t X) :
    ((pair1 d s).1 : Real.Angle) = (pair1 d t).1 := by
  have hl : (pair2 d s).1 = (pair2 d t).1 := by
    rw [← latitude_attFrame hd hs, h, latitude_attFrame hd ht]
  have hf : attFrame s = attFrame t := by
    rw [← geoFrame_attFrame hd hs, h, geoFrame_attFrame hd ht]
  rw [attFrame, attFrame, hl, frame, frame] at hf
  have hr := isRot_frame hd 0 (pair2 d t).1
  rw [frame, azimuth_zero, one_mul] at hr
  apply (azimuth_eq_azimuth_iff (by omega : 2 ≤ d) _ _).mp
  have he := congrArg (· * vadj (turn (east d) (-(pair2 d t).1))) hf
  simpa only [mul_assoc, hr.isOrth.mul_vadj, mul_one] using he

lemma inner_readAtt_east (θ₀) (n : V d) (J) :
    ⟪J, wedgeMap (attFrame (readAtt θ₀ n J)) (east d)⟫ =
      -(pair2 d (readAtt θ₀ n J)).2 := by
  rw [attFrame, pair1_readAtt hd, pair2_readAtt hd]
  exact (neg_neg _).symm

end

/-! ## Centered stereographic rays -/

section

lemma stereoDen_pos (q : V d) : 0 < stereoDen q := by unfold stereoDen; positivity
lemma stereoDen_ne (q : V d) : stereoDen q ≠ 0 := (stereoDen_pos q).ne'

local notation "T" => tailIncl d

lemma stereoQ_eq (x : V d) :
    stereoQ x = (2 / (1 + ⟪X, x⟫)) • vadj T x := rfl

lemma stereoDir_add (d : ℕ) (q) :
    stereoDir d q + axis d 0 =
      (stereoDen q)⁻¹ • ((2 : ℝ) • axis d 0 + tailIncl d q) :=
  sub_add_cancel ..

lemma vadj_tail_stereoDir (d : ℕ) (q) :
    vadj (tailIncl d) (stereoDir d q) = (stereoDen q)⁻¹ • q := by
  rw [stereoDir]
  vector [vadj_tailIncl_axis_zero d, vadj_tailIncl_tailIncl q]

lemma inner_stereoDir_tail (d) (q p) :
    ⟪stereoDir d q, tailIncl d p⟫ = (stereoDen q)⁻¹ * ⟪q, p⟫ := by
  rw [← vadj_inner_left, vadj_tail_stereoDir, real_inner_smul_left]

section
variable (hd0 : 0 < d)
include hd0

lemma one_add_inner_stereoDir (q) :
    1 + ⟪X, stereoDir d q⟫ = 2 / stereoDen q := by
  have hXX : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_axis hd0, one_pow]
  rw [stereoDir]
  vector [hXX, inner_axis_zero_tailIncl q]

lemma stereoDir_ne (q) : 1 + ⟪X, stereoDir d q⟫ ≠ 0 := by
  rw [one_add_inner_stereoDir hd0]
  exact div_ne_zero two_ne_zero (stereoDen_ne _)

lemma norm_stereoDir (q) : ‖stereoDir d q‖ = 1 := by
  suffices ⟪stereoDir d q, stereoDir d q⟫ = 1 by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rwa [← real_inner_self_eq_norm_sq, one_pow]
  rw [stereoDir]
  have h : stereoDen q = 1 + ⟪q, q⟫ / 4 := by rw [real_inner_self_eq_norm_sq, stereoDen]
  have hXX : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_axis hd0, one_pow]
  vector [hXX, h, stereoDen_ne q, inner_axis_zero_tailIncl q, inner_tailIncl_tailIncl q q]

lemma stereoQ_stereoDir (q) : stereoQ (stereoDir d q) = q := by
  rw [stereoQ_eq, one_add_inner_stereoDir hd0, vadj_tail_stereoDir, div_div_cancel₀ two_ne_zero,
    smul_inv_smul₀ (stereoDen_ne _)]

end

lemma stereoDen_stereoQ {x : V d} (hx : ‖x‖ = 1) (hne : 1 + ⟪X, x⟫ ≠ 0) :
    stereoDen (stereoQ x) = 2 / (1 + ⟪X, x⟫) := by
  rw [stereoDen, stereoQ_eq, ← real_inner_self_eq_norm_sq]
  vector [hx, real_inner_self_eq_norm_sq x, inner_tail_split x x, hne]

lemma stereoDir_stereoQ {x : V d} (hx : ‖x‖ = 1) (hne : 1 + ⟪X, x⟫ ≠ 0) :
    stereoDir d (stereoQ x) = x := by
  rw [stereoDir, stereoDen_stereoQ hx hne, stereoQ_eq]
  vector [tailIncl_vadj x, hne]

lemma shortest_stereoDir_tail (hd0 : 0 < d) (q p) :
    shortestRot X (stereoDir d q) (T p) =
      T p - (⟪q, p⟫ / 2) • (stereoDir d q + X) := by
  rw [shortestRot_tangent (norm_axis hd0) (norm_stereoDir hd0 _) (stereoDir_ne hd0 _)
      (inner_axis_zero_tailIncl ..),
    inner_stereoDir_tail, one_add_inner_stereoDir hd0]
  vector [stereoDen_ne q]

lemma stereo_fst (c : Center d) : (stereo c).1 = stereoDir d (qq d c) := rfl

lemma stereo_snd (c : Center d) :
    (stereo c).2 = stereoDen (qq d c) •
      (T (pp d c) - (⟪qq d c, pp d c⟫ / 2) • ((stereo c).1 + X)) := rfl

lemma stereo_snd_eq (hd0 : 0 < d) (c : Center d) :
    (stereo c).2 =
      stereoDen (qq d c) • shortestRot X ((stereo c).1) (T (pp d c)) := by
  rw [stereo_snd, stereo_fst, shortest_stereoDir_tail hd0]

lemma qq_stereoInv (y : Ray d) : qq d (stereoInv y) = stereoQ y.1 := qq_symm ..

lemma pp_stereoInv (y : Ray d) :
    pp d (stereoInv y) = (stereoDen (stereoQ y.1))⁻¹ •
      (vadj T y.2 - (⟪y.2, X⟫ / 2) • stereoQ y.1) := pp_symm ..

lemma pp_stereoInv_eq (hd0 : 0 < d) {y : Ray d} (hy : IsRay y) (hne : 1 + ⟪X, y.1⟫ ≠ 0) :
    pp d (stereoInv y) =
      (stereoDen (stereoQ y.1))⁻¹ • vadj T (vadj (shortestRot X y.1) y.2) := by
  rw [real_inner_comm] at hne
  rw [pp_stereoInv, vadj_shortestRot, shortestRot_tangent hy.1 (norm_axis hd0) hne hy.2,
    stereoQ_eq]
  vector [vadj_tailIncl_axis_zero d]

include hd

lemma stereo_ne (c : Center d) : 1 + ⟪X, (stereo c).1⟫ ≠ 0 :=
  stereoDir_ne (by omega) _

lemma norm_stereo_fst (c : Center d) : ‖(stereo c).1‖ = 1 :=
  norm_stereoDir (by omega) _

lemma isRot_shortest_stereo (c : Center d) :
    IsRot (shortestRot X (stereo c).1) :=
  isRot_shortestRot hd (norm_axis (by omega)) (norm_stereo_fst hd _)

lemma norm_stereo_snd (c : Center d) :
    ‖(stereo c).2‖ = stereoDen (qq d c) * ‖pp d c‖ := by
  rw [stereo_snd_eq (by omega), norm_smul, Real.norm_of_nonneg (stereoDen_pos _).le,
    (isRot_shortest_stereo hd _).isOrth.norm_map, norm_tailIncl]

lemma stereo_snd_eq_zero_iff (c : Center d) :
    (stereo c).2 = 0 ↔ pp d c = 0 := by
  rw [← norm_eq_zero, norm_stereo_snd hd, mul_eq_zero, or_iff_right (stereoDen_ne _), norm_eq_zero]

lemma isRay_stereo (c : Center d) : IsRay (stereo c) := by
  refine ⟨norm_stereo_fst hd _, ?_⟩
  have hi := (isRot_shortest_stereo hd c).isOrth.inner_map_map X (T (pp d c))
  rw [shortestRot_apply_self (norm_axis (by omega)) (norm_stereo_fst hd _) (stereo_ne hd c),
    inner_axis_zero_tailIncl] at hi
  rw [stereo_snd_eq (by omega), real_inner_smul_right, hi, mul_zero]

lemma stereoInv_stereo (c : Center d) : stereoInv (stereo c) = c := by
  have hd0 : 0 < d := by omega
  have hq : stereoQ (stereo c).1 = qq d c := stereoQ_stereoDir hd0 _
  apply Center.ext
  · rw [qq_stereoInv, hq]
  · rw [pp_stereoInv_eq hd0 (isRay_stereo hd _) (stereo_ne hd _), stereo_snd_eq hd0, hq,
      clm_smul, (isRot_shortest_stereo hd _).isOrth.vadj_apply_map, clm_smul,
      vadj_tailIncl_tailIncl, inv_smul_smul₀ (stereoDen_ne _)]

lemma stereo_stereoInv {y : Ray d} (hy : IsRay y) (hne : 1 + ⟪X, y.1⟫ ≠ 0) :
    stereo (stereoInv y) = y := by
  have hd0 : 0 < d := by omega
  have hf : (stereo (stereoInv y)).1 = y.1 := by
    rw [stereo_fst, qq_stereoInv, stereoDir_stereoQ hy.1 hne]
  refine Prod.ext hf ?_
  have h := tailIncl_vadj (vadj (shortestRot X y.1) y.2)
  rw [vadj_inner_right, shortestRot_apply_self (norm_axis hd0) hy.1 hne, hy.2, zero_smul,
    zero_add] at h
  rw [stereo_snd_eq hd0, pp_stereoInv_eq hd0 hy hne, hf, qq_stereoInv, clm_smul, h, clm_smul,
    (isRot_shortestRot hd (norm_axis hd0) hy.1).isOrth.map_vadj_apply,
    smul_inv_smul₀ (stereoDen_ne _)]

/-! ### Axial momentum -/

omit hd

lemma spin_front_axis_zero (d) : spin (front d) (axis d 0) = 0 := by
  simp [front, spin_wedge, inner_axis_axis]

lemma inner_wedge_front (x : V d) : ⟪wedge X x, front d⟫ = 0 := by
  rw [real_inner_comm, ← inner_spin_left, spin_front_axis_zero, inner_zero_left]

include hd in
lemma axial_stereo (c : Center d) :
    ⟪wedge (stereo c).1 (stereo c).2, front d⟫ = area d c := by
  rw [stereo_snd, stereo_fst, stereoDir]
  have h : ⟪front d, wedge (T (qq d c)) (T (pp d c))⟫ = area d c := by
    rcases hd with rfl | rfl
    · rw [front_two, inner_zero_left, area_two]
    · rw [front_three, wedge_tailIncl_three, area_three_wedge, real_inner_smul_right,
        inner_axis_axis, ite_eq_left (by decide), mul_one]
  vector [h, @wedge_swap d, inner_wedge_front (T (qq d c)),
    inner_wedge_front (T (pp d c)), stereoDen_ne (qq d c)]

/-! ### Symmetries -/

lemma stereo_map {e : ℕ} {R : V d →L[ℝ] V e} {c : Center d} {c' : Center e}
    (hR : ∀ x y, ⟪R x, R y⟫ = ⟪x, y⟫) (hX : R X = axis e 0)
    (hq : tailIncl e (qq e c') = R (T (qq d c)))
    (hp : tailIncl e (pp e c') = R (T (pp d c))) :
    stereo c' = mapRay R (stereo c) := by
  have hi : ⟪qq e c', pp e c'⟫ = ⟪qq d c, pp d c⟫ := by
    rw [← inner_tailIncl_tailIncl, hq, hp, hR, inner_tailIncl_tailIncl]
  have hn : stereoDen (qq e c') = stereoDen (qq d c) := by
    unfold stereoDen
    rw [← real_inner_self_eq_norm_sq, ← inner_tailIncl_tailIncl, hq, hR,
      inner_tailIncl_tailIncl, real_inner_self_eq_norm_sq]
  simp only [mapRay_apply, stereo, stereoDir, hn, hq, hp, hi, ← hX]
  vector

lemma stereo_scaleP (a : ℝ) (c : Center d) :
    stereo (scaleP d a c) = scaleRay d a (stereo c) := by
  simp only [scaleRay_apply, stereo, qq_scaleP, pp_scaleP]
  vector

lemma stereo_incl (c : Center 2) :
    stereo (incl c) = mapRay planeIncl (stereo c) :=
  stereo_map inner_planeIncl_planeIncl planeIncl_axis_zero (tailIncl_qq_incl _) (tailIncl_pp_incl _)

lemma stereo_zero (d) : stereo (0 : Center d) = (axis d 0, 0) := by
  simp [stereo, stereoDir, stereoDen, two_smul ℝ]

include hd

lemma stereo_meridian (c : Center d) :
    stereo (meridian d c) = mapRay (flipAxis d 1) (stereo c) := by
  refine stereo_map (isOrth_flipAxis d _).inner_map_map (by simp) ?_ ?_
  · rw [qq_meridian hd, ← flipAxis_tailIncl]
  · rw [pp_meridian hd, ← flipAxis_tailIncl]

lemma stereo_equator (c : Center d) :
    stereo (equator d c) = mapRay (flipAxis d 2) (stereo c) := by
  refine stereo_map (isOrth_flipAxis d _).inner_map_map (by simp) ?_ ?_
  · rw [qq_equator hd, ← flipAxis_tailIncl]
  · rw [pp_equator hd, ← flipAxis_tailIncl]

lemma stereo_rev (c : Center d) : stereo (rev d c) = revRay d (stereo c) := by
  simp [rev_eq hd, stereo_scaleP, scaleRay_apply, revRay_apply]

end

/-! ## Chart properties -/

variable {R : V d →L[ℝ] V d} {x : Rays d}

/-! ### Rays -/

lemma IsRay.map {y : Ray d} (h : IsRay y) (hR : IsOrth R) : IsRay (mapRay R y) :=
  ⟨(hR.norm_map _).trans h.1, (hR.inner_map_map ..).trans h.2⟩

lemma IsRays.rotate (h : IsRays x) (hR : IsOrth R) : IsRays (rotate R x) :=
  ⟨h.1.map hR, h.2.map hR⟩

lemma IsRay.scale {y : Ray d} (h : IsRay y) (a) : IsRay (scaleRay d a y) := by
  rw [IsRay, scaleRay_apply]
  refine ⟨h.1, ?_⟩
  exact (real_inner_smul_right ..).trans (by rw [h.2, mul_zero])

lemma IsRays.scale (h : IsRays x) (a) : IsRays (scaleRays d a x) :=
  ⟨h.1.scale _, h.2.scale _⟩

lemma IsRay.plane {y : Ray 2} (h : IsRay y) : IsRay (mapRay planeIncl y) :=
  ⟨(norm_planeIncl _).trans h.1, (inner_planeIncl_planeIncl ..).trans h.2⟩

lemma IsRays.plane {x : Rays 2} (h : IsRays x) : IsRays (mapRays planeIncl x) :=
  ⟨h.1.plane, h.2.plane⟩

lemma mapRay_mul (R S : V d →L[ℝ] V d) (y : Ray d) :
    mapRay (R * S) y = mapRay R (mapRay S y) := rfl

lemma rotate_mul (R S : V d →L[ℝ] V d) (x : Rays d) :
    rotate (R * S) x = rotate R (rotate S x) := rfl

lemma mapRay_one (y : Ray d) : mapRay 1 y = y := rfl

lemma rotate_one (x : Rays d) : rotate 1 x = x := rfl

lemma totalJ_rotate (R : V d →L[ℝ] V d) (x : Rays d) :
    totalJ (rotate R x) = wedgeMap R (totalJ x) := by
  rw [totalJ, totalJ, clm_add, wedgeMap_wedge, wedgeMap_wedge]
  rfl

lemma totalJ_scale (a : ℝ) (x : Rays d) :
    totalJ (scaleRays d a x) = a • totalJ x := by
  simp only [scaleRays_apply, scaleRay_apply, totalJ, clm_smul, smul_add]

lemma totalJ_plane (x : Rays 2) :
    totalJ (mapRays planeIncl x) = totalJ x 0 • north 3 := by
  simp only [mapRays_apply, mapRay_apply, totalJ, wedge_planeIncl, ← add_smul]
  rfl

lemma IsRay.spin_wedge {y : Ray d} (h : IsRay y) :
    spin (wedge y.1 y.2) y.1 = y.2 := by
  rw [OAI.MathematicalPhysics.NewtonianGravity.spin_wedge, real_inner_self_eq_norm_sq, h.1, one_pow,
    one_smul,
    real_inner_comm, h.2, zero_smul, sub_zero]

lemma IsRays.spin_fst (h : IsRays x) :
    spin (totalJ x - wedge x.2.1 x.2.2) x.1.1 = x.1.2 := by
  rw [totalJ, add_sub_cancel_right, h.1.spin_wedge]

lemma IsRays.ext {y : Rays d} (hx : IsRays x) (hy : IsRays y)
    (hf : x.1.1 = y.1.1) (hs : x.2 = y.2) (hJ : totalJ x = totalJ y) : x = y :=
  Prod.ext (Prod.ext hf (by rw [← hx.spin_fst, hf, hs, hJ, hy.spin_fst])) hs

/-! ### Full chart -/

include hd in
lemma wedge_axis_spin {a : Biv d} (ha : d = 3 → ⟪a, front d⟫ = 0) :
    wedge X (spin a X) = a := by
  rcases hd with rfl | rfl
  · rw [biv_two_eq a, clm_smul, smul_apply, clm_smul, spin_north_axis_zero]
    rfl
  · rw [front_three] at ha
    rw [spin_three, wedge_wedge', inner_axis_axis, real_inner_comm, ha rfl]
    simp

@[expose] def body (s c : Center d) : Rays d :=
  let y := stereo c
  ((X, spin (attBodyJ s (area d c) - wedge y.1 y.2) X), y)

lemma full_def (s c : Center d) : full s c = rotate (attFrame s) (body s c) := rfl

lemma full_fst (s c : Center d) : (full s c).1.1 = attFrame s X := rfl
lemma full_snd (s c : Center d) : (full s c).2 = mapRay (attFrame s) (stereo c) := rfl

include hd

lemma isRays_body (s c : Center d) : IsRays (body s c) :=
  ⟨⟨norm_axis (by omega), inner_self_spin ..⟩, isRay_stereo hd _⟩

lemma totalJ_body (s c : Center d) : totalJ (body s c) = attBodyJ s (area d c) := by
  simp only [body, totalJ]
  rw [wedge_axis_spin hd, sub_add_cancel]
  intro h
  subst d
  rw [inner_sub_left, inner_attBodyJ_front, axial_stereo hd, sub_self]

lemma isRays_full (s c : Center d) : IsRays (full s c) :=
  (isRays_body hd ..).rotate (isRot_attFrame hd s).isOrth

lemma totalJ_full (s c : Center d) : totalJ (full s c) = attJ s (area d c) := by
  rw [full_def, totalJ_rotate, totalJ_body hd, attJ]

lemma norm_full_snd_snd (s c : Center d) :
    ‖(full s c).2.2‖ = stereoDen (qq d c) * ‖pp d c‖ :=
  ((isRot_attFrame hd s).isOrth.norm_map _).trans (norm_stereo_snd hd c)

variable {s c : Center d} {θ₀ : ℝ}

lemma full_ne (s c : Center d) : 1 + ⟪(full s c).1.1, (full s c).2.1⟫ ≠ 0 := by
  rw [full_fst, full_snd, mapRay_apply]
  simpa only [(isRot_attFrame hd s).isOrth.inner_map_map] using (stereo_ne hd c)

lemma geoOK_full (hs : FullOK s) (c) : GeoOK (full s c) :=
  ⟨isRays_full hd .., by rw [full_fst]; exact spin_north_attFrame_ne hd hs, full_ne hd _ _⟩

lemma longitudeOK_full (hs : FullOK s) (c) :
    LongitudeOK (pair1 d s).1 (full s c).1.1 := by
  rw [full_fst]
  exact longitudeOK_attFrame hd hs (by rw [sub_self, abs_zero]; exact Real.pi_div_two_pos)

lemma full_eq (hx : IsRays x) (hf : attFrame s X = x.1.1)
    (hs : mapRay (attFrame s) (stereo c) = x.2)
    (hJ : attJ s (area d c) = totalJ x) :
    full s c = x :=
  (isRays_full hd ..).ext hx hf hs ((totalJ_full hd ..).trans hJ)

omit hd in
lemma readZ_def (n : V d) (y) :
    readZ n y = stereoInv (mapRay (vadj (geoFrame n)) y) := rfl

lemma readZ_full (hs : FullOK s) (c) :
    readZ (full s c).1.1 (full s c).2 = c := by
  rw [readZ_def, full_fst, full_snd, geoFrame_attFrame hd hs, ← mapRay_mul,
    (isRot_attFrame hd s).isOrth.vadj_mul, mapRay_one, stereoInv_stereo hd]

omit hd in
lemma fullInv_fst (θ₀) (x : Rays d) :
    (fullInv θ₀ x).1 = readAtt θ₀ x.1.1 (totalJ x) := rfl

omit hd in
lemma fullInv_snd_def (θ₀) (x : Rays d) :
    (fullInv θ₀ x).2 = stereoInv (mapRay (vadj (attFrame (fullInv θ₀ x).1)) x.2) := rfl

lemma fullInv_snd (hx : GeoOK x) (h : LongitudeOK θ₀ x.1.1) :
    (fullInv θ₀ x).2 = readZ x.1.1 x.2 := by
  rw [fullInv_snd_def, fullInv_fst, attFrame_readAtt hd hx.1.1.1 h, readZ_def]

lemma fullInv_full (hs : FullOK s) (h : |(pair1 d s).1 - θ₀| < Real.pi / 2) (c) :
    fullInv θ₀ (full s c) = (s, c) := by
  apply Prod.ext
  · rw [fullInv_fst, totalJ_full hd, full_fst, readAtt_attFrame hd hs h]
  · have he : LongitudeOK θ₀ (full s c).1.1 := by
      rw [full_fst]
      exact longitudeOK_attFrame hd hs h
    rw [fullInv_snd hd (geoOK_full hd hs _) he, readZ_full hd hs]

lemma fullOK_fullInv (hx : GeoOK x) (h : LongitudeOK θ₀ x.1.1) :
    FullOK (fullInv θ₀ x).1 :=
  fullOK_readAtt hd hx.1.1.1 h _

lemma stereo_readZ {n : V d} {y : Ray d} (hn : ‖n‖ = 1) (hne : spin (north d) n ≠ 0)
    (hy : IsRay y) (h : 1 + ⟪n, y.1⟫ ≠ 0) :
    mapRay (geoFrame n) (stereo (readZ n y)) = y := by
  have hr := (isRot_geoFrame hd hn hne).isOrth
  rw [readZ_def, stereo_stereoInv hd (hy.map hr.vadj), ← mapRay_mul,
    hr.mul_vadj, mapRay_one]
  show 1 + ⟪X, vadj (geoFrame n) y.1⟫ ≠ 0
  rw [vadj_inner_right, geoFrame_axis hd hn hne]
  exact h

lemma axial_of_map (hf : R X = x.1.1)
    (hs : mapRay R (stereo c) = x.2) (hr : IsOrth R) :
    ⟪totalJ x, wedgeMap R (front d)⟫ = area d c := by
  have hz : ⟪wedge (R X) x.1.2, wedgeMap R (front d)⟫ = 0 := by
    rw [real_inner_comm, ← inner_spin_left, hr.spin_wedgeMap, spin_front_axis_zero,
      clm_zero, inner_zero_left]
  rw [totalJ, ← hf, ← hs, inner_add_left, hz, zero_add]
  simp only [mapRay_apply]
  rw [← wedgeMap_wedge, hr.isOrth_wedgeMap.inner_map_map, axial_stereo hd]

lemma full_fullInv (hx : GeoOK x) (h : LongitudeOK θ₀ x.1.1) :
    full (fullInv θ₀ x).1 (fullInv θ₀ x).2 = x := by
  have hf : attFrame (fullInv θ₀ x).1 X = x.1.1 := by
    rw [fullInv_fst, attFrame_readAtt_axis hd hx.1.1.1 h]
  have hs : mapRay (attFrame (fullInv θ₀ x).1) (stereo (fullInv θ₀ x).2) = x.2 := by
    rw [fullInv_fst, attFrame_readAtt hd hx.1.1.1 h, fullInv_snd hd hx h]
    exact stereo_readZ hd hx.1.1.1 hx.2.1 hx.1.2 hx.2.2
  refine full_eq hd hx.1 hf hs ?_
  rw [attJ_eq_iff hd (fullOK_fullInv hd hx h)]
  refine ⟨fun _ => axial_of_map hd hf hs (isRot_attFrame hd _).isOrth, ?_, ?_⟩
  · rw [fullInv_fst, inner_readAtt_east hd]
  · rw [fullInv_fst, pair1_readAtt hd]

lemma full_scaleP (a : ℝ) (s c : Center d) :
    full (scaleP d a s) (scaleP d a c) = scaleRays d a (full s c) := by
  refine full_eq hd ((isRays_full hd ..).scale _) ?_ ?_ ?_
  · simp only [attFrame_scaleP, scaleRays_apply, scaleRay_apply, full_fst]
  · simp only [attFrame_scaleP, stereo_scaleP, scaleRays_apply, full_snd, scaleRay_apply,
      mapRay_apply, clm_smul]
  · rw [area_scaleP, attJ_scaleP, totalJ_scale, totalJ_full hd]

omit hd in
lemma scaleRays_neg_one (d) : scaleRays d (-1) = revRays d := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp [scaleRays_apply, scaleRay_apply, revRays_apply, revRay_apply]

lemma full_rev (s c : Center d) :
    full (rev d s) (rev d c) = revRays d (full s c) := by
  rw [rev_eq hd, full_scaleP hd, scaleRays_neg_one]

omit hd in
lemma full_incl (s c : Center 2) :
    full (incl s) (incl c) = mapRays planeIncl (full s c) := by
  have h₂ : 2 = 2 ∨ 2 = 3 := Or.inl rfl
  refine full_eq (Or.inr rfl) (isRays_full h₂ ..).plane ?_ ?_ ?_
  · simp only [mapRays_apply, mapRay_apply, full_fst]
    rw [← attFrame_incl_apply, planeIncl_axis_zero]
  · simp only [stereo_incl, mapRays_apply, mapRay_apply, full_snd, attFrame_incl_apply]
  · rw [totalJ_plane, area_incl, totalJ_full h₂, attJ_incl, attJ_two]
    simp

lemma full_meridian (s c : Center d) :
    full (meridian d s) (meridian d c) = rotate (flipAxis d 1) (full s c) := by
  refine full_eq hd ((isRays_full hd ..).rotate (isOrth_flipAxis d _)) ?_ ?_ ?_
  · simp only [rotate_apply, mapRay_apply, full_fst]
    rw [← mul_apply_eq_comp, ← attFrame_meridian, mul_apply_eq_comp]
    simp
  · rw [stereo_meridian hd, ← mapRay_mul, attFrame_meridian, mapRay_mul]
    rfl
  · rw [totalJ_rotate, totalJ_full hd, area_meridian, attJ_meridian]

lemma full_equator (s c : Center d) :
    full (equator d s) (equator d c) = rotate (flipAxis d 2) (full s c) := by
  refine full_eq hd ((isRays_full hd ..).rotate (isOrth_flipAxis d _)) ?_ ?_ ?_
  · simp only [rotate_apply, mapRay_apply, full_fst]
    rw [← mul_apply_eq_comp, ← attFrame_equator, mul_apply_eq_comp]
    simp
  · rw [stereo_equator hd, ← mapRay_mul, attFrame_equator, mapRay_mul]
    rfl
  · rw [totalJ_rotate, totalJ_full hd, area_equator, attJ_equator]

lemma full_shift (φ) (s c : Center d) :
    full (pack d ((φ, 0), 0) + s) c = rotate (azimuth d φ) (full s c) := by
  refine full_eq hd ((isRays_full hd ..).rotate (isRot_azimuth hd _).isOrth) ?_ ?_ ?_
  · rw [attFrame_shift hd]
    rfl
  · rw [attFrame_shift hd]
    rfl
  · rw [attJ_shift hd, totalJ_rotate, totalJ_full hd]

lemma full_congr {t : Center d}
    (hθ : ((pair1 d s).1 : Real.Angle) = (pair1 d t).1)
    (hj : (pair1 d s).2 = (pair1 d t).2) (hl : pair2 d s = pair2 d t) (c) :
    full s c = full t c := by
  have hr : attFrame s = attFrame t := by
    rw [attFrame, attFrame, frame, frame, hl,
      (azimuth_eq_azimuth_iff (by omega : 2 ≤ d) _ _).mpr hθ]
  refine full_eq hd (isRays_full hd ..) ?_ ?_ ?_
  · rw [full_fst, hr]
  · rw [full_snd, hr]
  · rw [totalJ_full hd, attJ, attJ, hr, attBodyJ, attBodyJ, hl, hj]

lemma full_eq_full_iff {t c' : Center d} (hs : FullOK s) (ht : FullOK t) :
    full s c = full t c' ↔
      ((pair1 d s).1 : Real.Angle) = (pair1 d t).1 ∧
      (pair1 d s).2 = (pair1 d t).2 ∧ pair2 d s = pair2 d t ∧ c = c' := by
  constructor
  · intro h
    have hf : attFrame s X = attFrame t X := by
      rw [← full_fst s c, h, full_fst]
    have hr : attFrame s = attFrame t := by
      rw [← geoFrame_attFrame hd hs, hf, geoFrame_attFrame hd ht]
    have hJ : attJ s (area d c) = attJ t (area d c') := by
      rw [← totalJ_full hd, h, totalJ_full hd]
    refine ⟨angle_eq_of_attFrame_axis hd hs ht hf, ?_, Prod.ext ?_ ?_, ?_⟩
    · rw [← inner_attJ_north hd hs (area d c), hJ, inner_attJ_north hd ht]
    · rw [← latitude_attFrame hd hs, hf, latitude_attFrame hd ht]
    · rw [← neg_inj, ← inner_attJ_east hd s (area d c), hr, hJ, inner_attJ_east hd]
    · rw [← readZ_full hd hs c, h, readZ_full hd ht]
  · rintro ⟨hθ, hj, hl, rfl⟩
    exact full_congr hd hθ hj hl _

/-! ### Reduced chart -/

variable {j : ℝ}

omit hd in
lemma reducedOK_two (j) (c : Center 2) : ReducedOK j c :=
  fun h => by cases h

lemma isRays_reduced (θ j) (c : Center d) : IsRays (reduced θ j c) :=
  isRays_full hd ..

lemma norm_reduced_snd_snd (θ j) (c : Center d) :
    ‖(reduced θ j c).2.2‖ = stereoDen (qq d c) * ‖pp d c‖ :=
  norm_full_snd_snd hd ..

lemma totalJ_reduced (hc : ReducedOK j c) (θ) :
    totalJ (reduced θ j c) = j • north d := by
  rw [reduced, totalJ_full hd, attJ_reducedAtt hd hc]

lemma geoOK_reduced (hc : ReducedOK j c) (θ) :
    GeoOK (reduced θ j c) :=
  geoOK_full hd (fullOK_reducedAtt hd hc θ) _

lemma readZ_reduced (hc : ReducedOK j c) (θ) :
    readZ (reduced θ j c).1.1 (reduced θ j c).2 = c :=
  readZ_full hd (fullOK_reducedAtt hd hc θ) _

lemma longitudeOK_reduced (hc : ReducedOK j c) (θ) :
    LongitudeOK θ (reduced θ j c).1.1 := by
  have h := longitudeOK_full hd (fullOK_reducedAtt hd hc θ) c
  rw [pair1_reducedAtt hd] at h
  exact h

lemma longitude_reduced (hc : ReducedOK j c) {θ} (h : |θ - θ₀| < Real.pi / 2) :
    longitude θ₀ (reduced θ j c).1.1 = θ := by
  rw [reduced, full_fst, longitude_attFrame hd (fullOK_reducedAtt hd hc θ),
    pair1_reducedAtt hd]
  rwa [pair1_reducedAtt hd]

lemma reduced_readZ (hx : GeoOK x) (hJ : totalJ x = j • north d) (hj : d = 3 → j ≠ 0)
    (h : LongitudeOK θ₀ x.1.1) :
    ReducedOK j (readZ x.1.1 x.2) ∧
    reduced (longitude θ₀ x.1.1) j (readZ x.1.1 x.2) = x := by
  have he := full_fullInv hd hx h
  have hv := congrArg totalJ he
  rw [totalJ_full hd, hJ, vertical_iff hd (fullOK_fullInv hd hx h) hj] at hv
  rw [← fullInv_snd hd hx h]
  refine ⟨hv.1, ?_⟩
  rw [hv.2, fullInv_fst, pair1_readAtt hd] at he
  exact he

lemma reduced_scaleP {a : ℝ} (ha : a ≠ 0) (θ j) (c : Center d) :
    reduced θ (a * j) (scaleP d a c) = scaleRays d a (reduced θ j c) := by
  rw [reduced, reduced, area_scaleP, ← scaleP_reducedAtt hd ha, full_scaleP hd]

lemma reduced_rev (θ j) (c : Center d) :
    reduced θ (-j) (rev d c) = revRays d (reduced θ j c) := by
  rw [reduced, reduced, area_rev, ← rev_reducedAtt hd, full_rev hd]

lemma reduced_meridian (θ j) (c : Center d) :
    reduced (-θ) (-j) (meridian d c) = rotate (flipAxis d 1) (reduced θ j c) := by
  rw [reduced, reduced, area_meridian, ← meridian_reducedAtt hd, full_meridian hd]

lemma reduced_equator (θ j) (c : Center d) :
    reduced θ j (equator d c) = rotate (flipAxis d 2) (reduced θ j c) := by
  rw [reduced, reduced, area_equator, ← equator_reducedAtt hd, full_equator hd]

omit hd in
lemma reduced_incl (θ j) (c : Center 2) :
    reduced θ j (incl c) = mapRays planeIncl (reduced θ j c) := by
  rw [reduced, reduced, ← full_incl, incl_reducedAtt, area_incl]

lemma reduced_shift (φ θ j) (c : Center d) :
    reduced (φ + θ) j c = rotate (azimuth d φ) (reduced θ j c) := by
  rw [reduced, reduced, reducedAtt_shift, full_shift hd]

lemma reduced_azimuth (θ j) (c : Center d) :
    reduced θ j c = rotate (azimuth d θ) (reduced 0 j c) := by
  rw [← reduced_shift hd, add_zero]

lemma reduced_congr {θ φ : ℝ} (h : (θ : Real.Angle) = φ) (j) (c : Center d) :
    reduced θ j c = reduced φ j c := by
  rw [reduced_azimuth hd θ, reduced_azimuth hd φ,
    (azimuth_eq_azimuth_iff (by omega : 2 ≤ d) _ _).mpr h]

lemma reduced_eq_reduced_iff {k} {c' : Center d} (hc : ReducedOK j c) (hc' : ReducedOK k c')
    (θ φ : ℝ) :
    reduced θ j c = reduced φ k c' ↔ (θ : Real.Angle) = φ ∧ j = k ∧ c = c' := by
  constructor
  · rw [reduced, reduced, full_eq_full_iff hd (fullOK_reducedAtt hd hc θ)
      (fullOK_reducedAtt hd hc' φ), pair1_reducedAtt hd, pair1_reducedAtt hd]
    exact fun h => ⟨h.1, h.2.1, h.2.2.2⟩
  · rintro ⟨h, rfl, rfl⟩
    exact reduced_congr hd h _ _

end OAI.MathematicalPhysics.NewtonianGravity.Geographic
