module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Drop.Rift

/-!
# Euler derivation on the punctured disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge BSD.Modular.Geo Filter Topology
open scoped LaurentSeries PowerSeries

namespace BSD.P6.Spray.Drop

variable {p : Nat.Primes}

namespace Rift

local notation "ι" => algebraMap (Disk p) (Rift p)

private lemma euExists (x : Rift p) : ∃ y : Rift p, ∀ i : ℤ, coeff i y = i * coeff i x := by
  refine exists_coeff _ (x.relTB.addClosure.subset ?_) ?_
  · rintro _ ⟨i, rfl⟩
    dsimp only; rw [← zsmul_eq_mul]
    change _ ∈ AddSubgroup.closure _
    apply zsmul_mem; exact AddSubgroup.subset_closure ⟨i, rfl⟩
  · filter_upwards [x.negative_tail] with i h using by rw [h, mul_zero]

private def eu (x : Rift p) : Rift p := (euExists x).choose

private lemma coeff_eu (x : Rift p) (i : ℤ) : coeff i (eu x) = i * coeff i x :=
  (euExists x).choose_spec i

private lemma eu_supp (x : Rift p) : (laur (eu x)).support ⊆ (laur x).support := by
  intro i
  simp only [HahnSeries.mem_support, coeff_laur, coeff_eu, ne_eq]
  exact mt fun h => by rw [h, mul_zero]

private lemma eu_mul (x y : Rift p) : eu (x*y) = x * eu y + eu x * y := by
  ext i
  rw [coeff_eu, map_add]
  simp only [← coeff_laur, map_mul]
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul_right' (HahnSeries.isPWO_support _) (eu_supp y),
    HahnSeries.coeff_mul_left' (HahnSeries.isPWO_support _) (eu_supp x), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij h
  rw [← (Finset.mem_antidiagonal.mp h).2.2, Int.cast_add]
  simp only [coeff_laur, coeff_eu]
  ring

/-- Euler derivation, multiplying Laurent coefficients by their index. -/
@[no_expose] def theta : Derivation (Cp p) (Rift p) (Rift p) where
  toFun := eu
  map_add' x y := ext fun _ => by simp [coeff_eu, mul_add]
  map_smul' c x := ext fun _ => by simp [coeff_eu, mul_left_comm]
  map_one_eq_zero' := by
    simpa using eu_mul (1 : Rift p) 1
  leibniz' x y := by
    change eu _ = x * eu y + y * eu x
    rw [eu_mul, mul_comm y]

lemma coeff_theta (x : Rift p) (i : ℤ) : coeff i (theta x) = i * coeff i x :=
  coeff_eu x i

lemma norm_theta_le (x : Rift p) : ‖theta x‖ ≤ ‖x‖ := by
  rw [norm_le]; intro i
  rw [coeff_theta, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (x.norm_coeff_le i)

lemma theta_smul (g : Gp p) (x : Rift p) : theta (g • x) = g • theta x :=
  ext fun i => by
    have h : g • (i : Cp p) = i := map_intCast (MulSemiringAction.toRingHom (Gp p) (Cp p) g) i
    rw [coeff_theta, coeff_smul, coeff_smul, coeff_theta, smul_mul', h]

lemma theta_X_pow (n : ℕ) : theta ((X : Rift p)^n) = (n : Rift p) * (X : Rift p)^n := by
  rw [← nsmul_eq_mul]
  ext i
  rw [coeff_theta, map_nsmul, ← coeff_laur, laur_X_pow, HahnSeries.coeff_single]
  split
  · subst i; simp
  · simp

@[simp] lemma theta_X : theta (X : Rift p) = X := by simpa using theta_X_pow (p := p) 1

lemma theta_mul (x y : Rift p) : theta (x*y) = x * theta y + theta x * y := eu_mul x y

lemma disk_of_no_pole (x : Rift p) (h : ∀ i < 0, coeff i x = 0) :
    ∃ a, ι a = x := by
  refine ⟨Disk.mk (fun i => coeff i x) (x.relTB.subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)), ?_⟩
  ext i
  rw [coeff_disk, Disk.coeff_mk]
  split
  · exact (h i ‹_›).symm
  · rw [show (i.natAbs : ℤ) = i by omega]

private lemma dlog_exists (x : (Rift p)ˣ) :
    ∃ a, theta (x : Rift p) = ι a * x := by
  obtain ⟨n, i, c, h⟩ := split_unit x
  obtain ⟨b, hb⟩ := disk_of_no_pole (theta (ι c)) (by
    intro j hj; rw [coeff_theta, coeff_disk, _root_.ite_eq_left hj, mul_zero])
  have h' := congrArg theta h
  rw [theta_mul, theta_mul, theta_X_pow, theta_X_pow, ← hb] at h'
  refine ⟨(i:Disk p) - n + b * ↑(c⁻¹), ?_⟩
  rw [map_add, map_sub, map_natCast, map_natCast, map_mul]
  apply mul_right_cancel₀ (isUnit_X.pow n).ne_zero
  rw [mul_assoc _ (x : Rift p), h]
  have ec : ι ↑(c⁻¹) * ι c = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  linear_combination h' - n * h - X ^ i * ι b * ec

/-- Logarithmic derivative of an invertible function, again on the whole disk. -/
@[no_expose]
def dlog (x : (Rift p)ˣ) : Disk p := (dlog_exists x).choose

lemma theta_unit (x : (Rift p)ˣ) : theta (x : Rift p) = ι (dlog x) * x :=
  (dlog_exists x).choose_spec

lemma dlog_mul (x y : (Rift p)ˣ) : dlog (x*y) = dlog x + dlog y := by
  apply injective_disk
  apply mul_right_cancel₀ (x*y).ne_zero
  rw [← theta_unit, Units.val_mul, theta_mul, theta_unit, theta_unit, map_add]
  ring

lemma dlog_pow (x : (Rift p)ˣ) (n : ℕ) : dlog (x^n) = n * dlog x := by
  induction n with
  | zero =>
    have h : dlog (1 : (Rift p)ˣ) = 0 := by simpa using dlog_mul (1 : (Rift p)ˣ) x
    simp [h]
  | succ n ih => rw [pow_succ, dlog_mul, ih, Nat.cast_succ, add_mul, one_mul]

lemma norm_dlog_le (x : (Rift p)ˣ) : ‖dlog x‖ ≤ 1 := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr x.ne_zero)
  rw [one_mul, ← norm_disk, ← norm_mul, ← theta_unit]
  exact norm_theta_le _

lemma dlog_smul (g : Gp p) (x y : (Rift p)ˣ) (h : g • (x : Rift p) = y) :
    g • dlog x = dlog y := by
  apply injective_disk
  apply mul_right_cancel₀ y.ne_zero
  rw [← theta_unit, ← smul_disk, ← h, theta_smul, theta_unit, smul_mul']

/-! ### Comparing at points via local reparametrization -/

section
variable (t : Cp p) (ht : ‖t‖ < 1) (h0 : t ≠ 0)

local notation "C" => algebraMap (Cp p) (Rift p)
local notation "D" => algebraMap (Cp p) (Disk p)

lemma dvd_of_eval_zero {x : Rift p} (h : eval t ht h0 x = 0) : X - C t ∣ x := by
  obtain ⟨n, a, ha⟩ := x.surj
  obtain ⟨b, hb⟩ := (Disk.linear_dvd t ht a).mpr (by
    rw [← eval_disk t ht h0, ← ha, map_mul, h, zero_mul])
  have : X - C t ∣ x * X ^ n := by
    rw [ha, hb, map_mul, Disk.linear, map_sub, disk_X]
    rw [← IsScalarTower.algebraMap_apply]
    exact dvd_mul_right ..
  exact (isUnit_X.pow n).dvd_mul_right.mp this

lemma local_eq (x : Rift p) :
    ∃ y, x = C (eval t ht h0 x) + (X - C t) * y := by
  obtain ⟨y, h⟩ := dvd_of_eval_zero t ht h0
    (x := x - C (eval t ht h0 x)) (by simp)
  exact ⟨y, by rw [← h]; ring⟩

include ht h0 in
private lemma recenter_exists :
    ∃ f : Rift p →ₐ[Cp p] Disk p, f X = D t * (Disk.X + 1) := by
  have hunit : IsUnit (D t * (Disk.X + 1)) :=
    (h0.isUnit.map _).mul (by
      simpa [Disk.linear] using (Disk.linear_unit (-1 : Cp p)).mpr (by simp))
  have hx : ‖D t * (Disk.X + 1)‖ < 1 := by
    rw [norm_mul, norm_algebraMap']
    exact (mul_le_of_le_one_right (norm_nonneg _) (NA.add (by simp) (by simp))).trans_lt ht
  obtain ⟨a, ha⟩ := DiskPos.range.mpr hx.le
  have ha0 : a ∈ IsLocalRing.maximalIdeal _ := by
    rintro ⟨u, rfl⟩
    rw [← ha] at hx
    have : ‖algebraMap _ (Disk p) ((u : DiskPos p) * ↑(u⁻¹))‖ < 1 := by
      rw [map_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (DiskPos.norm_le_one _)).trans_lt hx
    simp at this
  have h := (Disk.subst_X ⟨a, ha0⟩).trans ha
  refine ⟨extend _ (h.symm ▸ hunit), ?_⟩
  exact (extend_disk ..).trans h

/-- Substitute X ↦ t(X+1). -/
@[no_expose] def recenter : Rift p →ₐ[Cp p] Disk p := (recenter_exists t ht h0).choose

lemma recenter_X : recenter t ht h0 X = D t * (Disk.X + 1) :=
  (recenter_exists t ht h0).choose_spec

private lemma recenter_aux (y : Rift p) :
    recenter t ht h0 ((X - C t) * y) = t • (Disk.X * recenter t ht h0 y) := by
  rw [map_mul, map_sub, recenter_X, AlgHom.commutes, Algebra.smul_def]
  ring

lemma coeff_zero_recenter (x : Rift p) :
    Disk.coeff 0 (recenter t ht h0 x) = eval t ht h0 x := by
  obtain ⟨y, hy⟩ := local_eq t ht h0 x
  conv_lhs =>
    rw [hy, map_add, recenter_aux, map_add, map_smul, AlgHom.commutes, Disk.coeff_algebraMap]
  rw [← Disk.coeff_series  (Disk.X * _), map_mul, Disk.series_X]
  simp

lemma coeff_one_recenter (x : Rift p) :
    Disk.coeff 1 (recenter t ht h0 x) = eval t ht h0 (theta x) := by
  obtain ⟨y, hy⟩ := local_eq t ht h0 x
  rw [hy, map_add, recenter_aux, map_add, map_smul, AlgHom.commutes, Disk.coeff_algebraMap]
  rw [← Disk.coeff_series (Disk.X * _), map_mul, Disk.series_X, PowerSeries.coeff_succ_X_mul,
    Disk.coeff_series, coeff_zero_recenter]
  rw [map_add, theta_mul, map_sub, theta_X, Derivation.map_algebraMap, Derivation.map_algebraMap]
  simp

lemma eval_smul (g : Gp p) (hg : g • t = t) (x : Rift p) :
    eval t ht h0 (g • x) = g • eval t ht h0 x := by
  obtain ⟨y, hy⟩ := local_eq t ht h0 x
  conv_lhs => rw [hy]
  simp [smul_mul', smul_sub, smul_algebraMap, hg]

end

end Rift
end BSD.P6.Spray.Drop

end OAI.NumberTheory.BirchSwinnertonDyer
