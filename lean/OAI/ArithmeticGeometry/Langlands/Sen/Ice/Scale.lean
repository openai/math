module

public import OAI.ArithmeticGeometry.Langlands.Depth
public import OAI.NumberTheory.Langlands.UnitFiltration
public import OAI.NumberTheory.Langlands.AbsoluteIndices
import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial
import OAI.NumberTheory.Langlands.TeichmullerRepresentatives

/-! # Measuring depth with absolute index -/

public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Sen.Ice

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

lemma depth_ord {x : K} (hx : x ≠ 0) :
    Depth p x (ordInt x / absRamIndex K) := by
  obtain ⟨d,h⟩ := exists_depth p (uniformizer K).ne_zero
  have hd (y : K) (hy : y ≠ 0) : Depth p y (ordInt y * d) :=
    (h.zpow _).of_norm_eq (by rw [norm_zpow]; exact (isUnif_uniformizer K).norm_eq_zpow hy)
  have hp : Depth p (p : K) 1 := by
    rw [Depth, ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
    rw [pRad, Real.rpow_neg (by positivity), Real.rpow_one]
  have eq := hp.unique (hd _ hp.ne_zero)
  have o : ordInt (p : K) = absRamIndex K := by
    rw [← WithTop.coe_eq_coe, coe_ordInt hp.ne_zero, ord_p, absRamIndex_eq K p]; simp
  rw [o, Int.cast_natCast] at eq
  have he : 0 < (absRamIndex K : ℝ) := by exact_mod_cast absRamIndex_pos K
  apply (hd x hx).depth_iff.mpr
  rw [eq_div_iff he.ne', mul_assoc, mul_comm d, ← eq, mul_one]

lemma mem_filt {x : Kˣ} {a : ℝ} (ha : 0 < a) :
    x ∈ unitFiltration K ⌈absRamIndex K * a⌉₊ ↔ Deep p ((x:K)-1) a := by
  have he : 0 < (absRamIndex K : ℝ) := by exact_mod_cast absRamIndex_pos K
  rw [mem_unitFiltration_of_pos (by positivity)]
  by_cases hz : (x : K) - 1 = 0
  · simp [hz]
  rw [(depth_ord p hz).deep_iff, le_div_iff₀' he, ← coe_ordInt hz,
    ← Int.ceil_le, ← Int.natCast_ceil_eq_ceil (by positivity)]
  norm_cast

lemma pow_shift {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : a ≤ b)
    (x : Kˣ) (hx : x ∈ unitFiltration K ⌈absRamIndex K * b⌉₊) :
    x ^ p ∈ unitFiltration K ⌈absRamIndex K * (b + a)⌉₊ := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast Nat.Prime.two_le (Fact.out (p:=p.Prime))
  have hb0 := ha.trans_le hb
  rw [mem_filt p hb0] at hx
  rw [mem_filt p (by positivity), Units.val_pow_eq_pow_val]
  have le : pRad p b ≤ 1 := by simpa using (pRad_strictAnti p hb0).le
  have h := PadicAlg.norm_pow_sub_le_max p (pRad_nonneg p b) le
    (norm_one (α := K)).le (by rw [mul_one]; exact hx)
  rw [one_pow, one_pow, mul_one] at h
  refine h.trans (max_le ?_ ?_)
  · unfold pRad
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    nlinarith
  · have e : (p : ℝ)⁻¹ = pRad p 1 := by rw [pRad, Real.rpow_neg (by positivity), Real.rpow_one]
    rw [e, ← pRad_add]
    exact (pRad_strictAnti p).antitone (by linarith)

variable (K)

open IsLocalRing

lemma pow_start :
    ∃ m, p.Coprime m ∧ ∀ x ∈ unitFiltration K 0, x ^ m ∈ unitFiltration K 1 := by
  have hq := (one_lt_resCard K).le
  refine ⟨resCard K - 1,?_,fun x hx => ?_⟩
  · have d : p ∣ resCard K := by
      rw [resCard_eq_resChar_pow, resChar_val_eq K p]
      exact dvd_pow_self _ (absResDegree_pos K).ne'
    apply Nat.Coprime.of_dvd_left d
    conv_lhs => rw [← Nat.sub_add_cancel hq]
    simp
  let y : integers K := ⟨x,hx.1.le⟩
  have hr : residue _ y ≠ 0 :=
    (IsUnit.map (residue _) (integers.isUnit_iff.mpr hx.1)).ne_zero
  have hy : residue _ (y ^ (resCard K - 1)) = residue _ 1 := by
    rw [map_pow, map_one]
    apply mul_right_cancel₀ hr
    rw [← pow_succ, Nat.sub_add_cancel hq, pow_resCard, one_mul]
  rw [integers.residue_eq, dist_eq_norm] at hy
  rw [mem_unitFiltration_of_pos (by decide), Nat.cast_one]
  have one {z : WithTop ℤ} (hz : 0 < z) : 1 ≤ z := by
    induction z with
    | top => exact le_top
    | coe z =>
        have : 0 < z := WithTop.coe_lt_coe.mp hz
        exact WithTop.coe_le_coe.mpr (show (1:ℤ) ≤ z by omega)
  exact one (ord_pos.mpr hy)

end OAI.ArithmeticGeometry.Langlands.Sen.Ice
