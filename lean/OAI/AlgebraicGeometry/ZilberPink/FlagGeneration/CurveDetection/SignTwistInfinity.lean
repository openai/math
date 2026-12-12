module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange

/-!
# Behavior of the correction at infinity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

variable {K : SplitBundle B.A (BedIx ι) n}

lemma mod_adapted {j} (h : K.Adapted j) :
    (m.modulate K).Adapted (fun i => j i - 1) := by
  intro R _ p z
  let c := (z ^ (-3 : ℤ)).val
  have e : (gradeUnit (m.modulate K).δ z).val = c • (gradeUnit K.δ z).val := by
    rw [gradeUnit_val,gradeUnit_val]
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul]
    by_cases h : i = j
    · subst j
      rw [diagonal_apply_eq,diagonal_apply_eq,m.mod_δ,sub_eq_add_neg,add_comm,_root_.zpow_add]
      rfl
    · simp [h]
  have t : ((m.modulate K).transition p z).val = c • (K.transition p z).val := by
    simp only [SplitBundle.transition,m.mod_S,m.mod_T,Units.val_mul,e]
    rw [mul_smul_comm,smul_mul_assoc]
  rw [t]
  intro r s k
  dsimp only at k
  exact (h p z).smul c (show j r - j s < 0 by omega)

lemma mod_pair (h : K.QDeg m.F.natDegree) : (m.modulate K).QDeg (m.d+2) where
  deg i j := by
    rw [m.mod_Q,m.mod_δ,m.mod_δ,d]; exact (h.deg i j).mono (by omega)
  inv i j := by
    rw [m.mod_Q,m.mod_δ,m.mod_δ,d]; exact (h.inv i j).mono (by omega)

lemma F0_deg : m.F0.natDegree = m.F.natDegree + 1 := by
  rw [m.F0_eq, monic_X.natDegree_mul m.F_mon, natDegree_X, add_comm]

lemma roll_deg (j) : Deg (m.roll (some j)) (m.d + 1) := by
  have h : Deg (B.lineD (some j) m.A) m.A.natDegree := by
    intro l hl
    rw [Plain.lineD_some,coeff_polyD, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  apply ((Deg.natural.mul h).mul (Deg.C _)).mono
  rw [m.A_deg,d]; omega

private lemma cancel_deg :
    Deg (X * derivative m.A - m.A * C 5) 4 := by
  rintro (_|l) hl
  · omega
  rw [coeff_sub,coeff_X_mul,coeff_derivative,coeff_mul_C]
  by_cases h : l = 4
  · subst l
    norm_num
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [m.A_deg]; omega),zero_mul,zero_mul,sub_self]

lemma crest_deg :
    Deg (m.F * (X * derivative m.A - m.A * C 5) * C (algebraMap ℚ _ 2⁻¹)) m.d := by
  apply ((Deg.natural.mul m.cancel_deg).mul (Deg.C _)).mono
  rw [d]; omega

omit [FiniteDimensional ℚ E] [Fintype ι] in
lemma half_double : 2 * C (algebraMap ℚ B.A 2⁻¹) = 1 := by
  rw [show (2 : B.A[X]) = C (algebraMap ℚ B.A 2) by rw [map_ofNat,map_ofNat],
    ← map_mul, ← map_mul,mul_inv_cancel₀ (by norm_num),map_one,map_one]

lemma crest (i j) :
    (m.modulate K).topNum m.g (algebraMap ℚ _ 2⁻¹) i j =
      m.N * K.topNum m.F0 0 i j +
        if i = j then
          m.F * (X * derivative m.A - m.A * C 5) * C (algebraMap ℚ _ 2⁻¹)
        else 0 := by
  simp only [SplitBundle.topNum,m.mod_num,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · rename_i h
    subst j
    rw [one_apply_eq,diagonal_apply_eq,diagonal_apply_eq,m.mod_δ,add_zero,
      Int.cast_sub,Int.cast_ofNat,map_add,map_sub,map_ofNat,map_ofNat,
      roll,Plain.lineD_none,g,m.F0_eq,A]
    linear_combination 3 * m.F * (X*m.N) * (half_double (B := B))
  · rename_i h
    rw [one_apply_ne h,diagonal_apply_ne _ h,diagonal_apply_ne _ h]
    ring

lemma mod_deg (h : K.NumDeg m.F0 m.F0.natDegree 0) :
    (m.modulate K).NumDeg m.g (m.d + 1) (algebraMap ℚ _ 2⁻¹) where
  top i j := by
    rw [m.crest,m.mod_δ,m.mod_δ]
    apply Deg.add
    · apply (Deg.natural.mul (h.top i j)).mono
      rw [m.F0_deg,m.N_deg,d]; omega
    · split
      · rename_i hij
        subst j
        exact m.crest_deg.mono (by omega)
      · exact Deg.zero
  base a i j := by
    simp only [m.mod_num,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,m.mod_δ]
    apply Deg.add
    · apply (Deg.natural.mul (h.base a i j)).mono
      rw [m.F0_deg,m.N_deg,d]; omega
    · by_cases e : i = j
      · subst j
        rw [one_apply_eq,mul_one]
        exact (m.roll_deg a).mono (by omega)
      · rw [one_apply_ne e,mul_zero]
        exact Deg.zero
