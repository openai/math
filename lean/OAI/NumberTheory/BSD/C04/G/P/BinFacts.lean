module
public import OAI.NumberTheory.BSD.C04.G.I.RoundFacts
public import OAI.NumberTheory.BSD.C04.G.P.Bin
public import OAI.NumberTheory.BSD.C04.G.P.Gaussian

@[expose] public noncomputable section

open MeasureTheory Real OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss

namespace OAI.NumberTheory.BSD.C04.G.Round

variable {b : GRW} (r : Round b)

/-! ## Single threshold Mills estimates -/

lemma thresh_zero : r.thresh 0 = r.T := by simp [thresh]

lemma mills_factor (z : ℝ) :
    exp (-(r.thresh z)^2 / 2) =
    r.q * r.T * exp (-z) * exp (-(z / r.T)^2 / 2) := by
  have : (r.T:ℝ) ≠ 0 := by money
  rw [q, div_mul_cancel₀ _ this, ← exp_add, ← exp_add]
  congr 1
  unfold thresh
  field_simp
  ring

private lemma mills_dens_aux {z} (hz : exp |z| ≤ r.k) :
    |dens (r.thresh z) - dens r.T * exp (-z)| ≤
      (dens r.T * exp (-z)) / (10 * r.T) := by
  rw [dens_eq, dens_eq, r.mills_factor, q, div_mul_cancel₀ _ (by money),
    ← mul_assoc, ← mul_assoc, ← mul_sub_one]
  money [abs_exp_sub_one_le (x := -(z/r.T)^2 / 2) (by money)]

lemma mills_dens {z} (hz : exp |z| ≤ r.k) :
    |dens (r.thresh z) - dens r.T * exp (-z)| ≤
      (r.T:ℝ)⁻¹ * (dens r.T * exp (-z)) := by
  money [r.mills_dens_aux hz]

private lemma mills_ratio_aux {z} (hz : exp |z| ≤ r.k) :
    |dens (r.thresh z) - r.T * tail (r.thresh z)| ≤ tail (r.thresh z) / 10 := by
  have id : dens (r.thresh z) - r.T * tail (r.thresh z) =
      excess (r.thresh z) 1 + z/r.T * tail (r.thresh z) := by
    rw [← excess_rec0]
    unfold thresh
    ring
  rw [id]
  have h1 : 100 ≤ r.thresh z := by money
  have h2 : |z/r.T| ≤ 1/100 := by money
  money only [h1, h2, excess_rec1 (r.thresh z),
    excess_nonneg (r.thresh z) 1, excess_nonneg (r.thresh z) 2]

lemma mills_ratio {z} (hz : exp |z| ≤ r.k) :
    dens (r.thresh z) / r.T ≤ (1 + (r.T:ℝ)⁻¹) * tail (r.thresh z) := by
  money [r.mills_ratio_aux hz]

lemma mills_tail {z} (hz : exp |z| ≤ r.k) :
    |tail (r.thresh z) - dens r.T * exp (-z) / r.T| ≤
      (r.T:ℝ)⁻¹ * (dens r.T * exp (-z) / r.T) := by
  have step (d p x T : ℝ) (hT : 100 ≤ T)
      (h : |d - T*p| ≤ p/10) (h' : |d - x| ≤ x / (10*T)) :
      |p - x/T| ≤ T⁻¹ * (x/T) := by
    have hne : T ≠ 0 := by money only [hT]
    rw [show p - x/T = (T*p - x)/T by field_simp]
    have : |T*p - x| ≤ x / (10*T) + p/10 := by money only [h,h']
    money only [hT,h,h',this]
  exact step _ _ _ _ (by money) (r.mills_ratio_aux hz) (r.mills_dens_aux hz)

lemma mills_bounds {z} (hz : exp |z| ≤ r.k) :
    r.q * exp (-z) / 10 ≤ tail (r.thresh z) ∧ tail (r.thresh z) ≤ r.q * exp (-z) := by
  have := r.mills_tail hz
  rw [dens_eq] at this
  unfold q
  money

lemma mills_bounds_zero :
    r.q / 10 ≤ tail r.T ∧ tail r.T ≤ r.q := by
  simpa [r.thresh_zero] using r.mills_bounds (z := 0) (by money)

/-! ## One bin -/

lemma binCov_eq (bin i j) : r.binCov i j = 1 - |r.offset bin i - r.offset bin j| := by
  rw [offset_sub, binCov, Matrix.of_apply]
  congr 2
  ring

lemma binCov_psd : r.binCov.PosSemidef := by
  let s i := Set.Icc (r.offset 0 i) (r.offset 0 i + 1)
  have : r.binCov = Matrix.of (fun i j ↦ volume.real (s i ∩ s j)) := by
    ext i j
    rw [r.binCov_eq 0, Matrix.of_apply]
    unfold s
    rw [Set.Icc_inter_Icc, volume_real_Icc]
    money [r.abs_offset_sub_le 0 i j]
  rw [this]
  exact posSemidef_matrix_measure_inter (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ isCompact_Icc.measure_lt_top.ne)

private def binModel : Model r.Grid := gaussianModel r.binCov

private lemma binModel_cov (bin i j) :
    r.binModel.c (coord i) (coord j) = 1 - |r.offset bin i - r.offset bin j| :=
  (gaussianModel_cov r.binCov_psd i j).trans (r.binCov_eq bin i j)

private lemma binModel_diag (i) : r.binModel.c (coord i) (coord i) = 1 := by
  rw [r.binModel_cov 0, sub_self, abs_zero, sub_zero]

private lemma pz_model (z) :
    r.pz z = r.binModel.P.real (scan coord (r.thresh z)) :=
  (gaussianModel_scan r.binCov _).symm

lemma pz_eq (bin : Fin r.n) {ι : Type*} (S : Model ι) (X : r.Grid → RV ι)
    (cov : ∀ i j, S.c (X i) (X j) = 1 - |r.offset bin i - r.offset bin j|)
    (z : ℝ) :
    r.pz z = S.P.real (scan X (r.thresh z)) := by
  rw [r.pz_model z]
  exact Model.scan_agree (fun i j ↦ (r.binModel_cov bin i j).trans (cov i j).symm) _

lemma pz_nonneg (z) : 0 ≤ r.pz z := measureReal_nonneg

lemma tail_le_pz (z) : tail (r.thresh z) ≤ r.pz z := by
  rw [pz_model, ← Model.spike_eq (r.binModel_diag 0)]
  exact measureReal_mono (spike_scan coord 0 _)

lemma pz_le (z) : r.pz z ≤ r.gridN * tail (r.thresh z) := by
  rw [pz_model]
  exact (Model.scan_tail r.binModel_diag).trans_eq (by rw [Fintype.card_fin])

lemma pstar_upper : r.pstar ≤ r.q * (r.T:ℝ)^2 * (r.n:ℝ)^8 := by
  have h := r.pz_le 0
  rw [thresh_zero] at h
  unfold pstar
  money [r.mills_bounds_zero]

lemma pstar_lower : r.q * (r.T:ℝ)^2 / (r.n:ℝ)^8 ≤ r.pstar := by
  -- Subsample a coarse grid, with spacing ≥ n^3/T^2.
  let m : ℕ := r.gridN / r.n^10
  let g (i : Fin m) : r.Grid := ⟨i.val * r.n^10, by money [i.isLt]⟩
  let d := (r.n:ℝ)^3 / (r.T:ℝ)^2
  have sep (i j) (h : i ≠ j) :
      r.binModel.c (coord (g i)) (coord (g j)) ≤ 1 - d := by
    rw [r.binModel_cov 0, offset_sub]
    simp only [g, Nat.cast_mul, ← sub_mul]
    money [show i.val ≠ j.val from mt Fin.ext h]
  have hp := Model.pack (show 0 ≤ (r.T:ℝ) by money)
    (fun i ↦ r.binModel_diag (g i)) sep
  have hscan : r.binModel.P.real (scan (coord ∘ g) r.T) ≤ r.pz 0 := by
    rw [pz_model, thresh_zero]
    exact measureReal_mono (Set.iUnion_subset fun i ↦ spike_scan coord (g i) _)
  have h := hp.trans hscan
  rw [Fintype.card_fin] at h
  have err : m * exp (-(r.T:ℝ)^2 / 2 - d * (r.T:ℝ)^2 / 4) ≤ r.q / 20 := by
    rw [exp_sub]
    unfold q
    money [r.U_pow_le_exp]
  unfold pstar
  money only [r.mills_bounds_zero, h, err]

lemma pstar_def : r.pstar = r.n * r.pz 0 := rfl

attribute [scoped money_add pstar] pstar_lower pstar_upper pstar_def
attribute [scoped money_add pz] pz_nonneg

lemma pstar_pos : 0 < r.pstar := by money

/-! ## Shift comparison -/

private lemma binModel_signal :
    ∃ (Z : RV r.Grid) (v : ℝ), 1/2 ≤ v ∧ v ≤ 1 ∧ r.binModel.c Z Z = v ∧
      ∀ i, r.binModel.c Z (coord i) = v := by
  obtain ⟨l,-,hl⟩ := Finset.exists_min_image _ (r.offset 0) Finset.univ_nonempty
  obtain ⟨u,-,hu⟩ := Finset.exists_max_image _ (r.offset 0) Finset.univ_nonempty
  let v := 1 - (r.offset 0 u - r.offset 0 l)/2
  let Z := (1/2:ℝ) • (coord l + coord u)
  have cov i : r.binModel.c Z (coord i) = v := by
    unfold Z v
    rw [Model.c_smul_left, Model.c_add_left, r.binModel_cov 0, r.binModel_cov 0,
      abs_of_nonpos (sub_nonpos.mpr (hl i (Finset.mem_univ i))),
      abs_of_nonneg (sub_nonneg.mpr (hu i (Finset.mem_univ i)))]
    ring
  refine ⟨Z, v, by money, by money [hl u (Finset.mem_univ u)], ?_, cov⟩
  change r.binModel.c Z ((1/2:ℝ) • _) = v
  rw [Model.c_smul_right, Model.c_add_right, cov, cov]
  ring

private lemma pz_compare {z z'} (hz : exp |z| ≤ r.k) (hz' : exp |z'| ≤ r.k) :
    r.pz z * exp z ≤ r.pz z' * exp z' + r.pz 0 / (r.N:ℝ)^2 := by
  obtain ⟨Z,v,vl,vu,hZ,cov⟩ := r.binModel_signal
  let t := (z' - z)/r.T
  let a : ℝ := r.N
  have h := scan_compare r.binModel coord (fun i ↦ (r.binModel_diag i).le)
    Z (hZ.le.trans vu) (by money : 0 < v) cov
    (by money : 0 ≤ a) (by money : 0 ≤ r.thresh z) t
  let δ := z/r.T * t + ((t/v)^2 / 2 + |t/v| * a)
  have shift : r.thresh z * t + ((t/v)^2 / 2 + |t/v| * a) = z' - z + δ := by
    unfold thresh δ
    rw [add_mul, add_assoc]
    congr 1
    exact mul_div_cancel₀ _ (by money)
  rw [show r.thresh z + t = r.thresh z' by unfold thresh t; ring,
    ← pz_model, ← pz_model, shift, Fintype.card_fin] at h
  let e := r.gridN * exp (-(r.thresh z)^2 / 2) * (2 * exp (-a^2 / 2))
  have small : exp δ - 1 ≤ ((r.N:ℝ)^5)⁻¹ := by
    have ht : |t| ≤ ((r.N:ℝ)^10)⁻¹ := by money only [hz,hz']
    have : |δ| ≤ ((r.N:ℝ)^6)⁻¹ := by
      unfold δ a
      money -zeta only [hz,ht,vl]
    money -zeta only [this, abs_exp_sub_one_le (x := δ) (by money -zeta only [this])]
  have e_small : e * exp z ≤ r.pz 0 / (r.N:ℝ)^3 := by
    unfold e
    rw [mills_factor]
    money only [hz, r.U_pow_le_exp, r.pstar_lower]
  have crude : r.pz z' * exp z' ≤ r.pz 0 * r.N := by
    money only [hz', r.mills_bounds hz', r.pz_le z', r.pstar_lower]
  calc
    _ ≤ (exp (z' - z + δ) * r.pz z' + e) * exp z :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = r.pz z' * exp z' + (r.pz z' * exp z' * (exp δ - 1) + e * exp z) := by
      rw [add_mul, mul_comm (exp (z'-z+δ)), mul_assoc, ← exp_add,
        show z'-z+δ+z = z'+δ by ring, exp_add]
      ring
    _ ≤ _ := by money -zeta only [small, e_small, crude]

lemma pz_error {z} (hz : exp |z| ≤ r.k) :
    |r.pz z - exp (-z) * r.pz 0| ≤ (r.N:ℝ)⁻¹ * r.pz 0 := by
  have hz0 : exp |(0:ℝ)| ≤ r.k := by money
  rw [show r.pz z - exp (-z) * r.pz 0 =
      (r.pz z * exp z - r.pz 0) * exp (-z) by
    rw [sub_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero]
    ring]
  have u := r.pz_compare hz hz0
  have l := r.pz_compare hz0 hz
  rw [exp_zero, mul_one] at u l
  have : |r.pz z * exp z - r.pz 0| ≤ r.pz 0 / (r.N:ℝ)^2 := by money only [u,l]
  money only [hz,this]

lemma pstar_error {z} (hz : exp |z| ≤ r.k) :
    |r.n * r.pz z - exp (-z) * r.pstar| ≤ (r.N:ℝ)⁻¹ * r.pstar := by
  rw [pstar, mul_left_comm (exp _), ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    mul_left_comm ((r.N:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (r.pz_error hz) (Nat.cast_nonneg _)

/-! ## Price factors -/

attribute [scoped money_unfold] a

lemma a_pos (j i) : 0 < r.a j i := by money

lemma a_step (j) (i : Fin b.D) : r.a j i = r.K j i * r.a j (i.val+1) := by
  rw [a, mult_step, mul_left_comm, a]

lemma a_last (j) : r.a j b.D = r.pstar := by rw [a, mult_last, mul_one]

end OAI.NumberTheory.BSD.C04.G.Round
