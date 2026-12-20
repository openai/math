module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Compass
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Radial

/-!

# Random column compression

Change of variables, sign evaluations, radial moments.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast Matrix Matrix.Norms.Frobenius Gauss.SignMetric MatMeasure

variable {κ : Bool → ℝ} {A : Arena κ} {r m : ℕ}

def plug (w : Col r m) (z : Param m) := eval w ((Real.sqrt m)⁻¹ • z)

@[fun_prop] theorem ple_plug :
    Pleasant (fun z : Col r m × Param m => plug z.1 z.2) := by
  unfold plug
  fun_prop

/-- Negate second half. -/
def columnFlip (w : Col r m) : Col r m := (w.1, -w.2)

@[fun_prop] theorem ple_columnFlip : Pleasant (columnFlip (r := r) (m := m)) := by
  unfold columnFlip
  fun_prop

theorem plug_columnFlip (w : Col r m) (x y : Half m) :
    plug (columnFlip w) (x,y) = plug w (x,-y) := by
  simp [plug, columnFlip, eval]

def xplug (w : Col r m) : Half m →ₗ[ℝ] Half r :=
  (LinearMap.fst ..).comp <| (evalLin w).comp <|
    (Real.sqrt m)⁻¹ • (LinearMap.inl ..)

def yplug (w : Col r m) : Half m →ₗ[ℝ] Half r :=
  (LinearMap.snd ..).comp <| (evalLin w).comp <|
    (Real.sqrt m)⁻¹ • (LinearMap.inr ..)

theorem plug_pair (w : Col r m) (z : Param m) :
    (xplug w z.1, yplug w z.2) = plug w z := rfl

/-- Radial moment correction for bi-homogeneous averages. -/
def correction (m k : ℕ) :=
  (avg (gauss (Half m)) (fun x => radial x ^ k))^2

theorem correction_sq (hm : 0 < m) : correction m 2 = 1 := by
  unfold correction
  rw [avg_radial_sq hm, one_pow]

theorem tendsto_correction (k : ℕ) : Tendsto (fun m => correction m k) atTop (𝓝 1) := by
  simpa using! (tendsto_avg_radial k).pow 2

theorem radial_eq (x : Half m) :
    Real.sqrt (((Real.sqrt m)⁻¹ • x) ⬝ᵥ ((Real.sqrt m)⁻¹ • x)) = radial x := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact (div_eq_inv_mul ..).symm

open MeasureTheory

theorem avg_columnFlip (f : Col r m → ℝ) (hf : Pleasant f := by fun_prop) :
    avg (gauss _) (fun w => f (columnFlip w)) = avg (gauss _) f :=
  avg_comp ((MeasurePreserving.id _).prod (preserving_neg _)) f hf

theorem avg_plug_sign (hm : 0 < m) (f : Param r → ℝ) (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r m)) (fun w => avg (signLaw m) (fun q => f (plug w (signDiag q)))) =
      avg (gauss _) f := by
  rw [avg_comm (by fun_prop)]
  calc
    _ = avg (signLaw m) (fun _ => avg (gauss _) f) := avg_congr fun q => by
      simpa only [signUnit_dot hm q, Real.sqrt_one, one_smul] using!
        avg_eval (signUnit q, signUnit q) f
    _ = _ := by simp only [avg_pull]

theorem avg_plug (m k : ℕ) (f : Param r → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x y, f (a • x, b • y) = (a*b)^k * f (x,y))
    (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r m)) (fun w => avg (gauss _) (fun z => f (plug w z))) =
      correction m k * avg (gauss _) f := by
  rw [avg_comm (by fun_prop)]
  calc
    _ = avg (gauss (Param m)) (fun z =>
          (radial z.1 ^ k * radial z.2 ^ k) * avg (gauss _) f) :=
        avg_congr fun z => by
          unfold plug
          rw [avg_eval _ f, ← mul_pow, ← avg_const_mul]
          simp only [Prod.smul_fst, Prod.smul_snd, radial_eq]
          exact avg_congr fun _ => h _ _ (radial_nonneg _) (radial_nonneg _) _ _
    _ = _ := by
      have hp : Pleasant (fun x : Half m => radial x ^ k) := by fun_prop
      rw [avg_mul_const, gauss_prod_mul hp hp, ← sq]
      rfl

theorem avg_plug_le (m : ℕ) (f : Param r → ℝ)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x y, f (a • x, b • y) ≤ (a^4+b^4) * f (x,y))
    (hf : Pleasant f := by fun_prop) :
    avg (gauss (Col r m)) (fun w => avg (gauss _) (fun z => f (plug w z))) ≤
      2 * avg (gauss (Half m)) (fun x => radial x ^ 4) * avg (gauss _) f := by
  rw [avg_comm (by fun_prop)]
  calc
    _ ≤ avg (gauss (Param m)) (fun z =>
          (radial z.1 ^ 4 + radial z.2 ^ 4) * avg (gauss _) f) :=
        amono _ fun z => by
          unfold plug
          rw [avg_eval _ f, ← avg_const_mul]
          simp only [Prod.smul_fst, Prod.smul_snd, radial_eq]
          exact amono _ fun _ => h _ _ (radial_nonneg _) (radial_nonneg _) _ _
    _ = _ := by
      rw [avg_mul_const, gauss_fubini (by fun_prop), two_mul]
      simp only [avg_pull]

namespace Plan

variable (p : Plan A r)

abbrev compress (w : Col r m) := p.pre (xplug w) (yplug w)

section

variable (w : Col r m)

theorem cmp_L (z) : (p.compress w).L z = p.L (plug w z) := rfl

theorem cmp_c (z) : (p.compress w).c z = p.c (plug w z) := rfl

theorem cmp_pc (z) : (p.compress w).pc z = p.pc (plug w z) := rfl

theorem cmp_test (i z) : (p.compress w).test i z = p.test i (plug w z) := rfl

theorem cmp_G (i z) : (p.compress w).G i z = p.G i (plug w z) := rfl

theorem compatible : (p.compress w).Compatible (design p.cxy w) :=
  fun _ => design_vec ..

open PermCharge

theorem cmp_bias :
    (p.compress w).bias + (p.compress (columnFlip w)).bias =
      (p.compress w).K + (p.compress w).K := by
  have h (i : Bool) (q : Sign m) :
      (p.compress (columnFlip w)).test i (signDiag q) =
        (p.compress w).test i (signVec q, -signVec q) := by
    rw [cmp_test, signDiag, plug_columnFlip, cmp_test]
  unfold Shape.bias Shape.K Shape.T
  simp only [h]
  rw [add_add_add_comm, sign_split, sign_split, add_add_add_comm]

end

@[fun_prop] theorem ple_cmp_S :
    Pleasant (fun w : Col r m => (p.compress w).S) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    ‖p.c (plug w z)‖ ^ 2))
  fun_prop

theorem avg_cmp_S (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).S) =
      p.S := by
  rw [← one_mul p.S, ← correction_sq hm]
  exact avg_plug m 2 (fun z => ‖p.c z‖ ^ 2) (by
    intro a b ha hb x y
    rw [p.c_scale, norm_smul, Real.norm_of_nonneg (mul_nonneg ha hb), mul_pow])

@[fun_prop] theorem ple_cmp_D [A.Valid] :
    Pleasant (fun w : Col r m => (p.compress w).D) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    ‖p.R.proj (p.pc (plug w z))‖ ^ 2))
  fun_prop

theorem avg_cmp_D [A.Valid] (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).D) =
      p.D := by
  rw [← one_mul p.D, ← correction_sq hm]
  exact avg_plug m 2 (fun z => ‖p.R.proj (p.pc z)‖ ^ 2) (by
    intro a b ha hb x y
    unfold pc
    rw [p.c_scale, A.p_scale _ (mul_nonneg ha hb), proj_scale (mul_nonneg ha hb),
      norm_smul, Real.norm_of_nonneg (mul_nonneg ha hb), mul_pow])

@[fun_prop] theorem ple_cmp_B [A.Valid] :
    Pleasant (fun w : Col r m => (p.compress w).B) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    ‖p.c (plug w z)‖ ^ 2 + p.pc (plug w z) ⬝ A.p p.h (-p.c (plug w z))))
  fun_prop

theorem avg_cmp_B [A.Valid] (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).B) =
      p.B := by
  rw [← one_mul p.B, ← correction_sq hm]
  exact avg_plug m 2 (fun z => ‖p.c z‖ ^ 2 + p.pc z ⬝ A.p p.h (-p.c z)) (by
    intro a b ha hb x y
    have hab := mul_nonneg ha hb
    unfold pc
    rw [p.c_scale, norm_smul, Real.norm_of_nonneg hab, mul_pow, ← smul_neg,
      A.p_scale _ hab, A.p_scale _ hab, dot_scale _ hab, scaleR hab,
      ← mul_assoc, ← sq, ← mul_add])

@[fun_prop] theorem ple_cmp_Q4 :
    Pleasant (fun w : Col r m => (p.compress w).Q4) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    ‖p.c (plug w z)‖ ^ 4))
  fun_prop

theorem avg_cmp_Q4 :
    avg (gauss (Col r m)) (fun w => (p.compress w).Q4) =
      correction m 4 * p.Q4 := by
  exact avg_plug m 4 (fun z => ‖p.c z‖ ^ 4) (by
    intro a b ha hb x y
    rw [p.c_scale, norm_smul, Real.norm_of_nonneg (mul_nonneg ha hb), mul_pow])

@[fun_prop] theorem ple_cmp_M [A.Valid] (j) :
    Pleasant (fun w : Col r m => (p.compress w).M j) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    A.moment j (p.c (plug w z))))
  fun_prop

theorem avg_cmp_M [A.Valid] (j) :
    avg (gauss (Col r m)) (fun w => (p.compress w).M j) =
      correction m (2*j+2) * p.M j := by
  exact avg_plug m (2*j+2) (fun z => A.moment j (p.c z)) (by
    intro a b ha hb x y
    rw [p.c_scale, moment_smul j (mul_nonneg ha hb)])

@[fun_prop] theorem ple_cmp_E [A.Valid] :
    Pleasant (fun w : Col r m => (p.compress w).E) := by
  change Pleasant (fun w : Col r m => avg (gauss _) (fun z =>
    A.env (p.L (plug w z))))
  fun_prop

@[fun_prop] theorem ple_cmp_hatS :
    Pleasant (fun w : Col r m => (p.compress w).hatS) := by
  change Pleasant (fun w : Col r m => avg (signLaw m) (fun q =>
    ‖p.c (plug w (signDiag q))‖ ^ 2))
  fun_prop

theorem avg_cmp_hatS (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).hatS) =
      p.S :=
  avg_plug_sign hm (fun z => ‖p.c z‖ ^ 2)

@[fun_prop] theorem ple_cmp_hatD :
    Pleasant (fun w : Col r m => (p.compress w).hatD) := by
  change Pleasant (fun w : Col r m => avg (signLaw m) (fun q =>
    ‖p.g false (plug w (signDiag q))‖ ^ 2))
  fun_prop

theorem avg_cmp_hatD (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => (p.compress w).hatD) =
      p.gg false :=
  avg_plug_sign hm (fun z => ‖p.g false z‖ ^ 2)

@[fun_prop] theorem ple_cmp_hatC :
    Pleasant (fun w : Col r m => (p.compress w).hatC) := by
  change Pleasant (fun w : Col r m => avg (signLaw m) (fun q =>
    p.c (plug w (signDiag q))))
  fun_prop

@[fun_prop] theorem ple_cmp_hatCal [A.Valid] (i) :
    Pleasant (fun w : Col r m => (p.compress w).hatCal i) := by
  change Pleasant (fun w : Col r m => avg (signLaw m) (fun q =>
    dist (p.G i (plug w (signDiag q))) (p.pc (plug w (signDiag q)))^2))
  fun_prop

theorem avg_cmp_hatCal [A.Valid] (hm : 0 < m) (i) :
    avg (gauss (Col r m)) (fun w => (p.compress w).hatCal i) =
      p.calibration i :=
  avg_plug_sign hm (fun z => dist (p.G i z) (p.pc z)^2)

theorem avg_design (B : Mat m) :
    avg (gauss (Col r m)) (fun w => ‖design p.cxy w B‖ ^ 2) = ‖B‖ ^ 2 * p.S :=
  avg_design_sq ..

theorem avg_design_one :
    avg (gauss (Col r m)) (fun w => ‖design p.cxy w 1‖ ^ 2) = m * p.S := by
  rw [p.avg_design, mat_one_sq]

theorem avg_cmp_hatC (hm : 0 < m) :
    avg (gauss (Col r m)) (fun w => ‖(p.compress w).hatC‖ ^ 2) = p.S / m := by
  simp only [(p.compatible _).hatC, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), mul_pow]
  rw [avg_const_mul, p.avg_design_one]
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem avg_cmp_E [A.Valid] :
    avg (gauss (Col r m)) (fun w => (p.compress w).E) ≤
      2 * avg (gauss (Half m)) (fun x => radial x ^ 4) * p.E :=
  avg_plug_le m (fun z => A.env (p.L z)) (by
    intro a b ha hb x y
    simp only [Shape.L_apply, map_smul]
    exact env_scale ha hb _ _)

/-! ## Compressed slope -/

def biasCap (w : Col r m) := (p.compress w).biasCost (design p.cxy w)

def slopeCap (w : Col r m) := p.biasCap w + p.biasCap (columnFlip w)

variable [A.Valid]

theorem biasCap_nn (w : Col r m) : 0 ≤ p.biasCap w :=
  (p.compress w).biasCost_nn _

theorem slopeCap_nn (w : Col r m) : 0 ≤ p.slopeCap w :=
  add_nonneg (p.biasCap_nn _) (p.biasCap_nn _)

@[fun_prop] theorem ple_biasCap : Pleasant (p.biasCap (m := m)) := by
  unfold biasCap biasCost
  show Pleasant (fun w =>
    8 * ((‖design p.cxy w 1‖ ^ 2 + A.loss p.h (design p.cxy w) 0) / (m : ℝ)^2 +
      ((p.compress w).hatCal false + (p.compress w).hatCal true)))
  fun_prop

@[fun_prop] theorem ple_slopeCap : Pleasant (p.slopeCap (m := m)) := by
  unfold slopeCap
  fun_prop

theorem cmp_slope (hm : 0 < m) (w : Col r m) :
    (p.compress w).slope ^ 2 ≤ p.slopeCap w := by
  let Y := A.G p.h (p.compress w).K
  have h (v : Col r m) :
      A.d p.h Y (p.compress v).bias ≤ p.biasCap v + ‖Y‖ ^ 2 / 2 :=
    (p.compress v).d_bias hm (p.compatible v) Y
  have hY : A.d p.h Y (p.compress w).K = ‖Y‖ ^ 2 :=
    A.d_G _ (p.compress w).good_K
  have hh := add_le_add (h w) (h (columnFlip w))
  rw [← map_add, cmp_bias, map_add, hY] at hh
  change ‖Y‖ ^ 2 ≤ _ + _
  linarith only [hh]

theorem avg_slopeCap (hm : 0 < m) :
    avg (gauss (Col r m)) p.slopeCap ≤
      2 * (8 * ((m * p.S + p.lossCap m 0) / (m : ℝ)^2 +
        (p.calibration false + p.calibration true))) := by
  unfold slopeCap
  rw [avg_add, avg_columnFlip p.biasCap, ← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold biasCap biasCost
  simp only [avg_pull, p.avg_design_one, p.avg_cmp_hatCal hm]
  gcongr
  exact p.avg_loss hm Matrix.PosSemidef.zero (by simp)

end Plan

end OAI.NumberTheory.BSD.RADCOM.Frames
