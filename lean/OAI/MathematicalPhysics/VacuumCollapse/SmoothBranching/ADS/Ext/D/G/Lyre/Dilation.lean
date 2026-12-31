module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Rosen TT readings under a dilation

For the transition oscillator and especially for D10. The null polarization
is represented in a slice, by tensors near the pure screen tensors in ordinary
Rosen coordinates. We are using an **exact** statement about the complementary
subspace: in the slice, vanishing of the TT reading of a metric perturbation is
unchanged under the boost and tilt we use. Likewise vanishing of the four
complementary tests of a density.

See also `SW.Core`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Dilation

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix
open SW SW.Rosen EE

variable {R : Type} [Field R]

/-- Penrose boost. -/
def diag (a : R) : Mat R := Matrix.diagonal ![a ^ 2, a, a, 1]

theorem diag_symm (a : R) : (diag a)ᵀ = diag a := Matrix.diagonal_transpose _

theorem diag_one : diag (1 : R) = 1 := by
  rw [diag, ← Matrix.diagonal_one]
  congr
  funext i
  fin_cases i <;> simp

theorem diag_mul (a b : R) : diag a * diag b = diag (a * b) := by
  rw [diag, diag, diag, Matrix.diagonal_mul_diagonal]
  congr
  funext i
  fin_cases i <;> simp [mul_pow]

theorem inv_diag {a : R} (ha : a ≠ 0) : (diag a)⁻¹ = diag a⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [diag_mul, inv_mul_cancel₀ ha, diag_one])

/-- Action on metric components. -/
def push (a : R) (y : Mat R) : Mat R := diag a * y * diag a

theorem push_push (a b : R) (y : Mat R) :
    push a (push b y) = push (a * b) y := by
  simp only [push]
  rw [← mul_assoc, ← mul_assoc, diag_mul, mul_assoc, diag_mul, mul_comm b]

theorem push_one (y : Mat R) : push 1 y = y := by
  rw [push, diag_one, one_mul, mul_one]

theorem pair_symm (x y : Mat R) : pair x y = pair y x := by simp [pair, mul_comm]

theorem pair_shift (d x y : Mat R) :
    pair (d * x * dᵀ) y = pair x (dᵀ * y * d) := by
  have h (a b : Mat R) : pair a b = (a * bᵀ).trace := rfl
  rw [h, h, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem pair_push (a : R) (x y : Mat R) :
    pair (push a x) y = pair x (push a y) := by
  simpa only [diag_symm, push] using pair_shift (diag a) x y

theorem pair_smul (c : R) (x y : Mat R) : pair x (c • y) = c * pair x y :=
  (lin_pair x).map_smul _ _

theorem smul_pair (c : R) (x y : Mat R) : pair (c • x) y = c * pair x y := by
  rw [pair_symm, pair_smul, pair_symm]

theorem sym_eq (x y : Vec R) :
    sym x y = Matrix.vecMulVec x y + Matrix.vecMulVec y x := rfl

theorem shift_pols (d : Mat R) (c : Fin 2 → Vec R) (j) :
    d * pols c j * dᵀ = pols (fun i => d *ᵥ c i) j := by
  unfold pols
  split <;>
    simp only [mul_sub, sub_mul, sym_eq, mul_add, add_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

theorem pols_smul (a : R) (c : Fin 2 → Vec R) (j) :
    pols (fun i => a • c i) j = a ^ 2 • pols c j := by
  unfold pols
  split <;>
    simp only [sym_eq, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul,
      pow_two, smul_sub, smul_add, smul_smul]

/-- Null gauge or null covector. -/
abbrev e : Vec R := gauge 1

theorem diag_gauge (a b : R) :
    diag a *ᵥ gauge b = a ^ 2 • gauge b := by
  funext i
  rw [diag, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [gauge, vec]

theorem slice_gauge_iff {b : R} (hb : b ≠ 0) (y : Mat R) :
    Slice (gauge b) y ↔ Slice e y := by
  have h : gauge b = b • e := by
    funext i
    fin_cases i <;> simp [e, gauge, vec]
  simp [Slice, h, Matrix.mulVec_smul, hb]

theorem slice_push {y : Mat R} (hy : Slice e y) (a : R) :
    Slice e (push a y) := by
  constructor
  · rw [Matrix.IsSymm, push, Matrix.transpose_mul, Matrix.transpose_mul, diag_symm,
      hy.1.eq, mul_assoc]
  · rw [push, ← Matrix.mulVec_mulVec, diag_gauge, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, hy.2, Matrix.mulVec_zero, smul_zero]

theorem slice_push_iff {a : R} (ha : a ≠ 0) (y : Mat R) :
    Slice e (push a y) ↔ Slice e y :=
  ⟨fun h => by simpa [push_push, ha, push_one] using slice_push h a⁻¹, fun h => slice_push h a⟩

/-- Project away the gauge coordinate. -/
private def drop : Mat R :=
  Matrix.diagonal (fun i => if i = 0 then 0 else 1)

private theorem drop_symm : (drop : Mat R)ᵀ = drop := Matrix.diagonal_transpose _

private theorem drop_slice {y : Mat R} (hy : Slice e y) :
    drop * y * drop = y := by
  have hz (i) : y i 0 = 0 := by
    simpa [e, gauge, vec, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hy.2 i
  ext i j
  rw [drop, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hi : i = 0
  · rw [hy.1.apply j i]
    simp [hi, hz]
  by_cases hj : j = 0
  · simp [hj, hz]
  simp [hi, hj]

variable (Γ G P : Mat2 R) (v : Vec2 R)

theorem diag_co {a : R} (ha : a ≠ 0) (j) :
    diag a⁻¹ *ᵥ co Γ P v j = a⁻¹ • co Γ P (a • v) j := by
  funext i
  rw [diag, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [co, vec, ha]

theorem push_pols {a : R} (ha : a ≠ 0) (j) :
    push a⁻¹ (pols (co Γ P v) j) = a⁻¹ ^ 2 • pols (co Γ P (a • v)) j := by
  have h := shift_pols (diag a⁻¹) (co Γ P v) j
  simpa only [push, diag_symm, diag_co _ _ _ ha, pols_smul] using h

private theorem raised_co (i) :
    metric G *ᵥ co Γ P v i =
      vec (-(Pᵀ i ⬝ᵥ v)) (G *ᵥ (Γ *ᵥ Pᵀ i)) 0 := by
  funext j
  simp only [co]
  generalize Pᵀ i ⬝ᵥ v = s
  generalize Γ *ᵥ Pᵀ i = y
  fin_cases j <;> simp [metric, vec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, Fin.sum_univ_two]

private theorem shift_co (a : R) (i) :
    drop *ᵥ (diag a *ᵥ (metric G *ᵥ co Γ P v i)) =
      a • (metric G *ᵥ co Γ P 0 i) := by
  rw [raised_co, raised_co]
  funext j
  rw [drop, Matrix.mulVec_diagonal, diag, Matrix.mulVec_diagonal]
  fin_cases j <;> simp [vec]

variable [Algebra ℚ R]

/-- On the slice the TT reading after a boost is scaled exactly, and
may use zero tilt. -/
theorem read_push (hg : (metric G).IsSymm) {y} (hy : Slice e y) (a : R) :
    readTT (metric G) (pols (co Γ P v)) (push a y) =
      a ^ 2 • readTT (metric G) (pols (co Γ P 0)) y := by
  funext j
  simp only [readTT, raise, Pi.smul_apply, smul_eq_mul]
  have hd := shift_pols (metric G) (co Γ P v) j
  have h0 := shift_pols (metric G) (co Γ P 0) j
  rw [hg.eq] at hd h0
  rw [hd, h0, ← pair_push]
  have hs (t : Mat R) : pair t y = pair (drop * t * dropᵀ) y := by
    rw [pair_shift, drop_symm, drop_slice hy]
  have hx (c) : push a (pols c j) = pols (fun i => diag a *ᵥ c i) j := by
    simpa only [diag_symm, push] using shift_pols (diag a) c j
  rw [hs, hx, shift_pols]
  simp only [shift_co, pols_smul, smul_pair]
  rw [mul_left_comm]

theorem pair_zero [SW.Theory] {g u : Mat R} {p l} (s : Setup g u p l)
    (q : sq u p = 0) {h} (hh : Frame u p l h) {f} (hf : complement g p l f = 0)
    {y} (hy : Slice l y) (h0 : readTT u h y = 0) : pair y f = 0 := by
  have hy' := SW.Theory.complement_symbol s q hh hy.1
  rw [SW.Theory.cut_slice _ hy, h0, (lin_writeTT _).map_zero, sub_zero] at hy'
  rw [← hy', SW.Theory.complement_pair s q, hf, (lin_pair _).map_zero]

/-! ## Drift at the ordinary-coordinate symbol

That metric may have additional terms `sym p w`. The screen itself
is unchanged. When `w` annihilates the ray, also the ray
(with its scaling) is unchanged.
-/

omit [Algebra ℚ R] in
theorem drift_apply (p w v : Vec R) :
    sym p w *ᵥ v = (w ⬝ᵥ v) • p + (p ⬝ᵥ v) • w := by
  rw [sym_eq, Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  exact congrArg₂ (fun x y : R => x + y) (mul_comm (p i) _) (mul_comm (w i) _)

private theorem two_halves (s : R) : half * (s + s) = s := by
  have h : (half : R) + half = 1 := by
    rw [half, ← map_add, show (2 : ℚ)⁻¹ + 2⁻¹ = 1 from by ring, map_one]
  rw [mul_add, ← add_mul, h, one_mul]

theorem drift_partner (g : Mat R) (p w v : Vec R) (h : p ⬝ᵥ v = 1) :
    partner (g + sym p w) p v = partner g p v + w := by
  unfold partner SW.sq
  rw [Matrix.add_mulVec, drift_apply, h, one_smul, dotProduct_add,
    dotProduct_add, dotProduct_smul, dotProduct_comm v p, h, smul_eq_mul, mul_one,
    dotProduct_comm v w, mul_add, two_halves, add_smul, add_comm _ w,
    ← add_assoc, add_sub_add_right_eq_sub, add_sub_right_comm]

theorem drift_screen (g : Mat R) (p w v : Vec R) (h : p ⬝ᵥ v = 1) :
    screen (g + sym p w) p v = screen g p v := by
  rw [screen, screen, drift_partner _ _ _ _ h, (lin_sym _).map_add, add_sub_add_right_eq_sub]

variable {g u : Mat R} {p v : Vec R}

theorem drift_coframe (s : Setup g u p v) (q : sq u p = 0)
    {c} (hc : Coframe g u p v c) {w} (hw : w ⬝ᵥ (u *ᵥ p) = 0)
    {n} (hn : (g + sym p w) * n = 1) :
    n *ᵥ p = u *ᵥ p ∧ Coframe (g + sym p w) n p v c := by
  have ray : n *ᵥ p = u *ᵥ p := by
    have q' : p ⬝ᵥ (u *ᵥ p) = 0 := q
    have h := Matrix.mulVec_mulVec (u *ᵥ p) n (g + sym p w)
    rwa [mul_eq_one_comm.mp hn, Matrix.one_mulVec, Matrix.add_mulVec, drift_apply,
      hw, q', zero_smul, zero_smul, add_zero, add_zero, Matrix.mulVec_mulVec _ g,
      s.inv, Matrix.one_mulVec] at h
  refine ⟨ray, hc.v_dot, fun i => by rw [ray, hc.ray_dot], ?_,
    by rw [drift_screen _ _ _ _ s.gauge, hc.sum]⟩
  intro i j
  have hu : u.IsSymm := by
    rw [← Matrix.inv_eq_right_inv s.inv]
    exact s.g_symm.inv
  have e : p ⬝ᵥ (u *ᵥ c j) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hu.eq, dotProduct_comm, hc.ray_dot]
  have h := Matrix.mulVec_mulVec (u *ᵥ c j) n (g + sym p w)
  rw [mul_eq_one_comm.mp hn, Matrix.one_mulVec, Matrix.add_mulVec, drift_apply,
    e, zero_smul, add_zero, Matrix.mulVec_mulVec _ g, s.inv, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, ray] at h
  rw [← hc.pair, ← h, dotProduct_add, dotProduct_smul, hc.ray_dot, smul_zero, add_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Dilation
