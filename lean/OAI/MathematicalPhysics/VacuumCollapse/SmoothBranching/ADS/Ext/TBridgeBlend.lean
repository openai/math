module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenHealthy
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module

/-!
# Wholesomeness for radial metrics

Model bound with room for blending to ambient Minkowski outside
the computational belt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

noncomputable section

open ZoomCalc AxK Matrix

variable [Zoom] [AxK.Theory]

section Stretch

omit [AxK.Theory]

private def stretch (v : KV 4) (a : K) : KMat 4 4 :=
  1 + (a - 1) • vecMulVec v v

variable {v w : KV 4}

private lemma stretch_det (hv : v ⬝ᵥ v = 1) (a : K) : (stretch v a).det = a := by
  rw [stretch, ← smul_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hv, smul_eq_mul]
  ring

private lemma stretch_inv (hv : v ⬝ᵥ v = 1) {a : K} (ha : a ≠ 0) :
    stretch v a * stretch v a⁻¹ = 1 := by
  rw [stretch, stretch, add_mul, one_mul, mul_add, mul_one,
    smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, hv, one_smul]
  rw [← smul_assoc, smul_eq_mul, ← add_smul, add_assoc, ← add_smul]
  have : (a⁻¹ - 1) + ((a - 1) + (a - 1) * (a⁻¹ - 1)) = 0 := by
    linear_combination mul_inv_cancel₀ ha
  rw [this, zero_smul, add_zero]

private lemma stretch_pair (h : v ⬝ᵥ w = 0) (a b : K) :
    stretch v a * stretch w b =
      1 + (a - 1) • vecMulVec v v + (b - 1) • vecMulVec w w := by
  rw [stretch, stretch, mul_add, mul_one, add_mul, one_mul,
    smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec, h]
  simp

private lemma against_unit (hv : v ⬝ᵥ v = 1) (u : KV 4) :
    (v ⬝ᵥ u)^2 ≤ u ⬝ᵥ u := by
  rw [← one_mul (u ⬝ᵥ u), ← hv]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u

private lemma entry_le (hv : v ⬝ᵥ v = 1) (i : Fin 4) : |v i| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
  simpa using against_unit hv (Pi.single i 1)

private lemma entry_two (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    {a b : K} (ha : |a| ≤ 20) (hb : |b| ≤ 20) (i j : Fin 4) :
    |(1 + a • vecMulVec v v + b • vecMulVec w w) i j| ≤ 0.01⁻¹ := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  have h1 : |(1 : KMat 4 4) i j| ≤ 1 := by rw [one_apply]; split <;> simp
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  simp only [abs_mul]
  refine le_trans (b := 1 + 20*(1*1) + 20*(1*1)) ?_ (by norm_num)
  gcongr
  · exact entry_le hv _
  · exact entry_le hv _
  · exact entry_le hw _
  · exact entry_le hw _

end Stretch

private def beltMetric (a b : K) (n : KV 4) : KMat 4 4 :=
  1 + (-a - 1) • vecMulVec dt dt + (b - 1) • vecMulVec n n

variable {a b : K} {n : KV 4}

private lemma entry (hn : n ⬝ᵥ n = 1)
    (ha : a ∈ Set.Icc 0 10) (hb : b ∈ Set.Icc 0 10) (i j : Fin 4) :
    |beltMetric a b n i j| ≤ 0.01⁻¹ :=
  entry_two (by rw [dt_dotProduct, dt_zero]) hn
    (abs_le.mpr (by constructor <;> linarith only [ha.1, ha.2]))
    (abs_le.mpr (by constructor <;> linarith only [hb.1, hb.2])) i j

private lemma belt_spatial (hn : n ⬝ᵥ n = 1) (hb : 0.1 ≤ b) (p : KV 3) :
    let v : KV 4 := Fin.cons 0 p
    0.01 * (p ⬝ᵥ p) ≤ v ⬝ᵥ beltMetric a b n *ᵥ v := by
  intro v
  have h : v ⬝ᵥ v = p ⬝ᵥ p := by
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp [v]
  have hv : v ⬝ᵥ dt = 0 := by rw [dotProduct_comm, dt_dotProduct]; rfl
  rw [beltMetric, dotProduct_mulVec]
  simp only [vecMul_add, vecMul_one, vecMul_smul, vecMul_vecMulVec, hv, zero_smul, smul_zero,
    add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm v n]
  linear_combination -0.01*h + 0.99*(against_unit hn v) +
    (n ⬝ᵥ v)^2 * hb + 0.09*(sq_nonneg (n ⬝ᵥ v))

private lemma wholesome_belt (hn : n ⬝ᵥ n = 1) (h0 : n 0 = 0)
    (ha : 0.1 ≤ a) (ha1 : a ≤ 1) (hb : 1 ≤ b) (hb1 : b ≤ 10) :
    Wholesome 0.01 (beltMetric a b n) := by
  have A : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have B := zero_lt_one.trans_le hb
  have ht : dt ⬝ᵥ dt = 1 := by rw [dt_dotProduct, dt_zero]
  have hp : dt ⬝ᵥ n = 0 := by rw [dt_dotProduct, h0]
  have inv : (beltMetric a b n)⁻¹ = beltMetric a⁻¹ b⁻¹ n := by
    apply Matrix.inv_eq_right_inv
    have hp' := (dotProduct_comm n dt).trans hp
    rw [beltMetric, beltMetric, ← stretch_pair hp, add_right_comm,
      ← stretch_pair hp', mul_assoc, ← mul_assoc (stretch n b), stretch_inv hn B.ne',
      one_mul, ← inv_neg, stretch_inv ht (neg_ne_zero.mpr A.ne')]
  have ia := (one_le_inv₀ A).mpr ha1
  have ia' : a⁻¹ ≤ 10 := inv_le_of_inv_le₀ (by norm_num) (by linarith only [ha])
  have ib : 0.1 ≤ b⁻¹ := by rw [le_inv_comm₀ (by norm_num) B]; linarith only [hb1]
  have ib' : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  constructor
  · simp only [Matrix.IsSymm, beltMetric, transpose_add, transpose_one, transpose_smul,
      transpose_vecMulVec]
  · exact entry hn ⟨A.le, ha1.trans (by norm_num)⟩ ⟨B.le, hb1⟩
  · rw [inv]
    exact entry hn ⟨inv_nonneg.mpr A.le, ia'⟩ ⟨inv_nonneg.mpr B.le, ib'.trans (by norm_num)⟩
  · rw [beltMetric, ← stretch_pair hp, det_mul, stretch_det ht, stretch_det hn]
    linarith only [mul_le_mul ha hb zero_le_one A.le]
  · rw [inv]
    simp [beltMetric, vecMulVec_apply, h0, dt_zero]
    linarith only [ia]
  · intro p
    rw [quadForm, inv]
    exact belt_spatial hn ib p

private lemma eta_decomp :
    keta 4 = 1 + (-2 : K) • KerrK.square dt := by
  ext i j
  simp only [keta, diagonal_apply, Matrix.add_apply, one_apply, Matrix.smul_apply, KerrK.square,
    vecMulVec_apply, smul_eq_mul, dt_eq, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    by_cases hi : i = 0
    · norm_num [hi]
    · simp [hi]
  simp only [ite_eq_right hij]
  by_cases hi : i = 0
  · subst i
    simp [Ne.symm hij]
  simp [hi]

variable {x : KV 4}

public lemma wholesome_blend (hx : 2.25 ≤ srad x) {t : K} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Wholesome 0.01 (keta 4 + t • (Screen.schwarz 1 x - keta 4)) := by
  have h : 0 < srad x := lt_of_lt_of_le (by norm_num) hx
  rw [Screen.schwarz, Screen.schwarzFar, eta_decomp, mul_one]
  let y := 2 * (srad x)⁻¹
  let z := y / (1 - y)
  have p : 0 ≤ y := mul_nonneg (by norm_num) (inv_nonneg.mpr h.le)
  have q : y ≤ 0.9 := by
    rw [show y = 2 / srad x from (div_eq_mul_inv ..).symm, div_le_iff₀ h]
    linarith only [hx]
  have pos : 0 < 1-y := by linarith only [q]
  have pos' : 0 ≤ z := div_nonneg p pos.le
  have small : z ≤ 9 := (div_le_iff₀ pos).mpr (by linarith only [q])
  convert wholesome_belt (dr_dot_self h) rfl
    (a := 1 - t*y) (b := 1 + t*z) ?_ ?_ ?_ ?_ using 1
  · change _ + t • (_ + y • _ + z • KerrK.square (dr x) - _) = _
    unfold beltMetric KerrK.square
    module
  · linarith only [mul_le_mul ht' q p zero_le_one]
  · exact sub_le_self _ (mul_nonneg ht p)
  · exact le_add_of_nonneg_right (mul_nonneg ht pos')
  · linarith only [mul_le_mul ht' small pos' zero_le_one]

public lemma wholesome_schwarz (hx : 2.25 ≤ srad x) :
    Wholesome 0.01 (Screen.schwarz 1 x) := by
  simpa using wholesome_blend hx zero_le_one le_rfl

public lemma wholesome_keta :
    Wholesome 0.01 (keta 4) := by
  convert wholesome_belt (a := 1) (b := 1) (n := Pi.single 1 1)
    (by simp) (by simp) (by norm_num) le_rfl le_rfl (by norm_num) using 1
  rw [beltMetric, eta_decomp]
  norm_num [KerrK.square]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
