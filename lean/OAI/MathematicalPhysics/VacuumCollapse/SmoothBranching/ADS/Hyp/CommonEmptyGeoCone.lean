module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoDisk
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.ScopedNS

/-!
# Ambient curvature computation

Conclusion of the ambient disk formulas. Here we prove the
immersion and curvature formulas, both

* compact, via the cone immersion in six dimensions, and
* physical, via the hyperboloid in five dimensions.

The induced metric and pairings among normals are computed first.
Completeness of these tangential and normal frames is expressed by
`resolve`, `resolve6`. We then use the Gauss equation (derived here in
the local calculus for the EE curvature convention) to compute Riemann
and Ricci. The curvature formulas are encoded in the second fundamental
forms; for instance the hyperboloid has second fundamental form
`Bᵢⱼ = Gᵢⱼ X`, and the Gauss equation with timelike unit normal `X` gives
constant curvature −1.

Besides the Einstein equation itself we need several precise identities
for computations with perturbations and gauges, the relation between the
metric and its compactification, frame symmetries etc. See ADS (especially
the echo construction). We work in the local calculus throughout to
accommodate both ordinary and zoom-field calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Proof

open Matrix Filter Collar Cal Cal.Circle Ext.EE.Spot

variable {F : Type} [Field F]

section

variable {ι κ τ : Type} [Fintype ι]

theorem gram_col (A : Matrix ι κ F) (H : Matrix ι ι F) (B : Matrix ι τ F) (j k) :
    (Aᵀ * H * B) j k = A.col j ⬝ᵥ H *ᵥ B.col k := by
  rw [Matrix.mul_assoc]; rfl

omit [Field F] [Fintype ι] in
theorem ext_col {A B : Matrix ι κ F} (h : ∀ j, A.col j = B.col j) : A = B :=
  Matrix.ext fun i j => congrFun (h j) i

end

/-! ## Both ambient spaces -/

section
variable {ι κ : Type}

theorem mul_col {σ : Type} [Fintype σ] (A : Matrix ι σ F) (B : Matrix σ κ F) (j : κ) :
    (A * B).col j = A *ᵥ B.col j := rfl

theorem sub_col (A B : Matrix ι κ F) (j : κ) : (A - B).col j = A.col j - B.col j := rfl

theorem smul_col (a : F) (A : Matrix ι κ F) (j : κ) : (a • A).col j = a • A.col j := rfl

theorem outer_col (u : ι → F) (v : κ → F) (j : κ) :
    (vecMulVec u v).col j = v j • u := funext fun i => mul_comm (u i) (v j)

theorem bil_symm [Fintype ι] {H : Matrix ι ι F} (h : H.IsSymm) (u v : ι → F) :
    u ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ u := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.eq]

end

section Pair
variable (a c r s t : F) (u w : V3 F)

theorem dot_pair :
    pair a c u ⬝ᵥ pair r s w = a*r + (c*s + u ⬝ᵥ w) := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [pair, Fin.cons_zero, Fin.cons_succ]
  rw [←dot_put]; rfl

theorem eta_pair :
    eta *ᵥ pair a c u = pair (-a) (-c) u := by
  funext i
  rw [eta, mulVec_diagonal]
  cases i using Fin.cases with
  | zero => change -1 * a = -a; rw [neg_one_mul]
  | succ i =>
    simp only [pair, Fin.cons_succ]
    cases i using Fin.cases <;> simp [put_succ]

theorem sub_pair : pair a c u - pair r s w = pair (a-r) (c-s) (u-w) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Pi.sub_apply, pair, Fin.cons_succ]
    cases i using Fin.cases <;> simp only [put_zero, put_succ, Pi.sub_apply]

theorem smul_pair : t • pair a c u = pair (t*a) (t*c) (t • u) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Pi.smul_apply, pair, Fin.cons_succ]
    cases i using Fin.cases <;> simp only [put_zero, put_succ, Pi.smul_apply, smul_eq_mul]

theorem zero_pair : pair (0:F) 0 0 = 0 := by
  simpa only [zero_smul, mul_zero] using (smul_pair (0:F) 0 0 0).symm

end Pair

theorem smul_last (r : F) (u : V5 F) (a : F) :
    r • last u a = last (r • u) (r*a) := by
  funext i
  cases i using Fin.lastCases <;>
    simp only [Pi.smul_apply, last, Fin.snoc_castSucc, Fin.snoc_last, smul_eq_mul]

theorem zero_last : last 0 (0:F) = 0 := by
  simpa only [zero_smul, mul_zero] using (smul_last (0:F) 0 0).symm

theorem dot_last (u w : V5 F) (a c : F) :
    last u a ⬝ᵥ last w c = u ⬝ᵥ w + a*c := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [last, Fin.snoc_castSucc, Fin.snoc_last]
  rfl

theorem eta_last (u : V5 F) (a : F) :
    η6 *ᵥ last u a = last (eta *ᵥ u) a := by
  funext i
  cases i using Fin.lastCases <;>
    simp only [last, η6, eta, mulVec_diagonal, Fin.snoc_castSucc, Fin.snoc_last, one_mul]

theorem eta_symm : (eta : M5 F).IsSymm := isSymm_diagonal _

theorem eta6_symm : (η6 : M6 F).IsSymm := isSymm_diagonal _

def δ (i : Fin 4) : F := (Pi.single i 1 : V4 F) 0

theorem g_apply (x : V4 F) (i j : Fin 4) :
    g x i j = -(δ i * δ j) + h x i j := by
  have : Matrix.single 0 0 (1:F) i j = δ i * δ j := by
    simp only [δ, single, of_apply, Pi.single_apply]
    by_cases hi : 0 = i <;> simp [hi]
  rw [h, Matrix.add_apply, this]
  ring

def du (x : V4 F) (i : Fin 4) : V3 F :=
  f x • b i + v x i • tail x

theorem v_formula (x : V4 F) (i : Fin 4) :
    v x i = - (f x ^ 2 * (tail x ⬝ᵥ b i)) := by
  rw [v, put_eval, smul_dotProduct, smul_eq_mul, neg_mul]

section
variable [LinearOrder F] [IsStrictOrderedRing F]

theorem spatial_du (x : V4 F) (i : Fin 4) :
    spatial x ⬝ᵥ du x i = -z x * v x i := by
  rw [du, spatial, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul, v_formula]
  simp only [z, smul_eq_mul, f]
  linear_combination -factor (tail x) ^ 2 * (tail x ⬝ᵥ b i) * factor_cancel (tail x)

theorem du_sq (x : V4 F) (i j : Fin 4) :
    du x i ⬝ᵥ du x j = h x i j - v x i * v x j := by
  simp only [du, h_apply, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, v_formula, f, dotProduct_comm (b i) (tail x)]
  linear_combination factor (tail x)^3 * (tail x ⬝ᵥ b i) * (tail x ⬝ᵥ b j) * factor_cancel (tail x)
end

section
variable [Cal.Circle F]

theorem dn_col (x : V4 F) (i : Fin 4) :
    (dn x).col i = pair (-sin (x 0) * δ i) (cos (x 0) * δ i) (du x i) := rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem e6_col (x : V4 F) (i : Fin 4) :
    (e6 x).col i = last ((dn x).col i) (v x i) := by
  funext j
  cases j using Fin.lastCases <;>
    simp only [Matrix.col, transpose_apply, e6, of_apply, last, Fin.snoc_last, Fin.snoc_castSucc]

theorem m6_e (x : V4 F) : m6 x ᵥ* η6 ᵥ* e6 x = 0 := by
  funext i
  change _ ⬝ᵥ (e6 x).col i = 0
  rw [← dotProduct_mulVec, e6_col, eta_last, m6, dot_last, dn_col, eta_pair, dot_pair,
    zero_dotProduct]
  ring

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem n_dn_col (x : V4 F) (i : Fin 4) :
    n x ⬝ᵥ eta *ᵥ (dn x).col i = -z x * v x i := by
  rw [dn_col, eta_pair, n, dot_pair, spatial_du]
  ring

theorem n_dn (x : V4 F) : n x ᵥ* eta ᵥ* dn x = (-z x) • v x := by
  funext i
  change _ ⬝ᵥ (dn x).col i = _
  rw [← dotProduct_mulVec, n_dn_col]
  rfl

theorem n6_e (x : V4 F) : n6 x ᵥ* η6 ᵥ* e6 x = 0 := by
  funext i
  change _ ⬝ᵥ (e6 x).col i = 0
  rw [← dotProduct_mulVec, e6_col, eta_last, n6, dot_last, n_dn_col]
  ring
end

section
variable [Spots F F] [Cal.Circle F] [CircleLaw F]

theorem m6_dot (x : V4 F) : dot6 (m6 x) (m6 x) = -1 := by
  rw [dot6, m6, eta_last, dot_last, eta_pair, dot_pair, zero_dotProduct]
  linear_combination -CircleLaw.sin_sq_add_cos_sq (x 0)

theorem n6_m6 (x : V4 F) : dot6 (n6 x) (m6 x) = 1 := by
  rw [dot6, n6, m6, eta_last, dot_last, eta_pair, n, dot_pair, dotProduct_zero]
  linear_combination CircleLaw.sin_sq_add_cos_sq (x 0)

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem n_dot' (x : V4 F) : n x ⬝ᵥ eta *ᵥ n x = -(z x ^ 2) := by
  rw [n, eta_pair, dot_pair]
  linear_combination spatial_sq x - CircleLaw.sin_sq_add_cos_sq (x 0)

theorem n_dot (x : V4 F) : Hyp.dot (n x) (n x) = -(z x ^ 2) := n_dot' x

theorem n6_null (x : V4 F) : dot6 (n6 x) (n6 x) = 0 := by
  rw [dot6, n6, eta_last, dot_last, n_dot']
  ring

theorem dn_metric_col (x : V4 F) (i j : Fin 4) :
    (dn x).col i ⬝ᵥ eta *ᵥ (dn x).col j = g x i j - v x i * v x j := by
  rw [dn_col, dn_col, eta_pair, dot_pair, du_sq, g_apply]
  linear_combination - (δ i : F) * δ j * CircleLaw.sin_sq_add_cos_sq (x 0)

theorem dn_metric (x : V4 F) :
    (dn x)ᵀ * eta * dn x = g x - vecMulVec (v x) (v x) := by
  ext i j
  rw [gram_col, dn_metric_col]
  rfl

theorem e6_metric (x : V4 F) : (e6 x)ᵀ * η6 * e6 x = g x := by
  ext i j
  rw [gram_col, e6_col, e6_col, eta_last, dot_last, dn_metric_col, sub_add_cancel]

variable {x : V4 F} (hz : z x ≠ 0)
include hz

theorem X_dot' : X x ⬝ᵥ eta *ᵥ X x = -1 := by
  rw [X, smul_dotProduct, mulVec_smul, dotProduct_smul, n_dot', smul_eq_mul, smul_eq_mul]
  field_simp

theorem X_dot : Hyp.dot (X x) (X x) = -1 := X_dot' hz

omit [Spots F F] [CircleLaw F] in
theorem X_dn (i : Fin 4) :
    X x ⬝ᵥ eta *ᵥ (dn x).col i = - v x i := by
  rw [X, smul_dotProduct, n_dn_col, smul_eq_mul]
  field_simp

theorem X_e_col (i : Fin 4) :
    X x ⬝ᵥ eta *ᵥ (e x).col i = 0 := by
  rw [e, sub_col, outer_col, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul,
    X_dn hz, X_dot' hz, smul_eq_mul, mul_neg_one, sub_self]

theorem X_e : X x ᵥ* eta ᵥ* e x = 0 := by
  funext i
  change _ ⬝ᵥ (e x).col i = 0
  rw [← dotProduct_mulVec, X_e_col hz]

theorem X_ee_col (i : Fin 4) :
    X x ⬝ᵥ eta *ᵥ (ee x).col i = 0 := by
  rw [ee, smul_col, mulVec_smul, dotProduct_smul, X_e_col hz, smul_zero]

theorem e_metric : (e x)ᵀ * eta * e x = g x := by
  ext i j
  rw [gram_col]
  nth_rw 1 [e]
  rw [sub_col, outer_col, sub_dotProduct, smul_dotProduct, X_e_col hz, smul_zero, sub_zero,
    e, sub_col, outer_col, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul,
    dn_metric_col, bil_symm eta_symm, X_dn hz, smul_eq_mul]
  ring

theorem ee_metric : (ee x)ᵀ * eta * ee x = G x := by
  rw [ee, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    e_metric hz, ← sq, inv_pow]
  rfl
end

/-! ## Resolving in tangent and normal directions

The asserted identity matrix preserves every column of the frame (and the
normals), hence is idempotent. Use trace to conclude.
-/

section
variable {ι : Type} [Fintype ι]

theorem idem_eq_one [CharZero F] [DecidableEq ι] (A : Matrix ι ι F)
    (ha : A * A = A) (ht : A.trace = Fintype.card ι) : A = 1 := by
  have h : IsIdempotentElem (1 - A).toLin' := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
      show (1 - A) * (1 - A) = _ from IsIdempotentElem.one_sub ha]
  symm
  rw [← sub_eq_zero, ← Matrix.toLin'.injective.eq_iff, map_zero,
    ← LinearMap.IsIdempotentElem.trace_eq_zero_iff h, Matrix.trace_toLin'_eq, trace_sub,
    trace_one, ht, sub_self]

theorem tangent_mul {E : Matrix ι (Fin 4) F} {H : Matrix ι ι F} {k : M4 F}
    (hu : IsUnit k.det) (he : Eᵀ * H * E = k) :
    E * k⁻¹ * Eᵀ * H * E = E := by
  rw [Matrix.mul_assoc (E * _) Eᵀ, Matrix.mul_assoc, he, Matrix.mul_assoc,
    nonsing_inv_mul _ hu, Matrix.mul_one]

theorem tangent_trace {E : Matrix ι (Fin 4) F} {H : Matrix ι ι F} {k : M4 F}
    (hu : IsUnit k.det) (he : Eᵀ * H * E = k) :
    (E * k⁻¹ * Eᵀ * H).trace = 4 := by
  rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, he, mul_nonsing_inv _ hu,
    trace_one, Fintype.card_fin, Nat.cast_ofNat]

theorem tangent_zero {E : Matrix ι (Fin 4) F} {H : Matrix ι ι F} (h : H.IsSymm)
    {u : ι → F} (hu : u ᵥ* H ᵥ* E = 0) (B : M4 F) : (E * B * Eᵀ * H) *ᵥ u = 0 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← vecMul_transpose H, h.eq, hu,
    mulVec_zero]

theorem outer_times_zero {E : Matrix ι (Fin 4) F} {H : Matrix ι ι F} {u : ι → F}
    (hu : u ᵥ* H ᵥ* E = 0) (w : ι → F) : vecMulVec w u * H * E = 0 := by
  rw [vecMulVec_mul, vecMulVec_mul, hu]
  ext i j; exact mul_zero _

theorem outer_apply (u w d : ι → F) (H : Matrix ι ι F) :
    (vecMulVec u w * H) *ᵥ d = (w ⬝ᵥ H *ᵥ d) • u := by
  rw [← mulVec_mulVec, outer_mulVec]

theorem outer_trace (u w : ι → F) (H : Matrix ι ι F) :
    (vecMulVec u w * H).trace = w ⬝ᵥ H *ᵥ u := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

end

section
variable [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [Cal.Circle F] [CircleLaw F]

theorem resolve {x : V4 F} (hz : z x ≠ 0) :
    (eUp x * (e x)ᵀ - vecMulVec (X x) (X x)) * eta = 1 := by
  rw [eUp, sub_mul]
  set Q := e x * (g x)⁻¹ * (e x)ᵀ * eta - vecMulVec (X x) (X x) * eta with hQ
  have he : Q * e x = e x := by
    rw [hQ, Matrix.sub_mul, tangent_mul (g_unit x) (e_metric hz), outer_times_zero (X_e hz),
      sub_zero]
  have hu : Q *ᵥ X x = X x := by
    rw [hQ, sub_mulVec, tangent_zero eta_symm (X_e hz), outer_apply, X_dot' hz, neg_smul,
      one_smul, zero_sub, neg_neg]
  apply idem_eq_one
  · nth_rw 2 [hQ]
    simp only [mul_sub, ← Matrix.mul_assoc, he, mul_vecMulVec, hu]
    exact hQ.symm
  · rw [hQ, trace_sub, tangent_trace (g_unit x) (e_metric hz), outer_trace, X_dot' hz]
    norm_num

theorem resolve6 (x : V4 F) :
    (e6 x * (g x)⁻¹ * (e6 x)ᵀ + vecMulVec (n6 x) (n6 x) +
      vecMulVec (n6 x) (m6 x) + vecMulVec (m6 x) (n6 x)) * η6 = 1 := by
  simp only [add_mul]
  set Q := _ + vecMulVec (m6 x) (n6 x) * η6 with hQ
  have hn := n6_null x
  have hp := n6_m6 x
  have hm := m6_dot x
  unfold dot6 at hn hp hm
  have hr : m6 x ⬝ᵥ η6 *ᵥ n6 x = 1 := (bil_symm eta6_symm ..).trans hp
  have he : Q * e6 x = e6 x := by
    simp only [hQ, Matrix.add_mul, tangent_mul (g_unit x) (e6_metric x),
      outer_times_zero (n6_e x), outer_times_zero (m6_e x), add_zero]
  have hu : Q *ᵥ n6 x = n6 x := by
    simp only [hQ, add_mulVec, tangent_zero eta6_symm (n6_e x),
      outer_apply, hn, hr, zero_smul, one_smul, zero_add, add_zero]
  have hw : Q *ᵥ m6 x = m6 x := by
    simp only [hQ, add_mulVec, tangent_zero eta6_symm (m6_e x),
      outer_apply, hp, hm, neg_smul, one_smul, zero_add, add_neg_cancel]
  apply idem_eq_one
  · nth_rw 2 [hQ]
    simp only [mul_add, ← Matrix.mul_assoc, he, mul_vecMulVec, hu, hw]
    exact hQ.symm
  · simp only [hQ, trace_add, tangent_trace (g_unit x) (e6_metric x), outer_trace, hn, hp, hr]
    norm_num

end

/-! ## Radial formulas -/

section
variable [Cal.Circle F]

theorem dn_row0 (x : V4 F) :
    dn x 0 = (-sin (x 0)) • Pi.single 0 1 := by
  funext i
  change -sin (x 0) * δ i = _
  simp only [δ, Pi.smul_apply, Pi.single_apply, eq_comm (a := i), smul_eq_mul]

theorem dn_row1 (x : V4 F) :
    dn x (Fin.succ 0) = cos (x 0) • Pi.single 0 1 := by
  funext i
  change cos (x 0) * δ i = _
  simp only [δ, Pi.smul_apply, Pi.single_apply, eq_comm (a := i), smul_eq_mul]

theorem dn_row (x : V4 F) (j : Fin 3) :
    dn x j.succ.succ = f x • Pi.single j.succ 1 + tail x j • v x := by
  funext i
  change (dn x).col i j.succ.succ = _
  rw [dn_col, pair, Fin.cons_succ, put_succ, du]
  simp only [Pi.add_apply, Pi.smul_apply, b, tail, Pi.single_apply,
    eq_comm (a := i), smul_eq_mul, mul_comm (v x i)]

theorem dn_mul (x u : V4 F) :
    dn x *ᵥ u = pair (-sin (x 0) * u 0) (cos (x 0) * u 0)
      (f x • tail u + (v x ⬝ᵥ u) • tail x) := by
  funext a
  simp only [Matrix.mulVec]
  cases a using Fin.cases with
  | zero => rw [dn_row0, smul_dotProduct, single_dotProduct, one_mul]; rfl
  | succ a =>
    cases a using Fin.cases with
    | zero => rw [dn_row1, smul_dotProduct, single_dotProduct, one_mul]; rfl
    | succ j =>
      rw [dn_row, add_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct,
        one_mul, smul_eq_mul (tail x j), mul_comm (tail x j), pair, Fin.cons_succ, put_succ]
      rfl

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem dn_radial_comp (x : V4 F) :
    dn x *ᵥ vsharp x = pair 0 0 ((-(z x * f x)) • tail x) := by
  rw [dn_mul, v_sq, vsharp, put_zero, mul_zero, mul_zero, tail_put, smul_neg, ← neg_smul,
    ← add_smul, show -f x + (1-z x^2) = -(z x * f x) by unfold z f; ring]

theorem dn_radial (x : V4 F) :
    dn x *ᵥ vsharp x = m x - z x • n x := by
  rw [dn_radial_comp, m, n, smul_pair, smul_pair, sub_pair, sub_self, sub_self, smul_zero,
    zero_sub, neg_smul, spatial, smul_smul]

theorem m_eq {x : V4 F} (hz : z x ≠ 0) : X x + e x *ᵥ vsharp x = m x := by
  rw [e, sub_mulVec, outer_mulVec, dn_radial, v_sq, sub_smul, one_smul, X,
    smul_smul, sq, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  abel

open Collar.Proof (factor_pt scale_rad scale_slope)

theorem n_pt {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) (t : F) :
    n (pt y t w) = pair (cos t) (sin t) (((1-y^2/4) / co y) • w) := by
  have h : factor (rad y • w) * rad y = (1-y^2/4) / co y := by
    rw [eq_div_iff (Collar.Proof.co_pos y).ne', mul_comm _ (co y),
      ← mul_assoc, factor_pt hy hw, mul_comm, scale_rad hy]
  rw [n, pt, put_zero, spatial, tail_put, smul_smul, h]

omit [LinearOrder F] [IsStrictOrderedRing F] [Cal.Circle F] in
theorem frame_radial (y t : F) (w : V3 F) :
    rad y • (Collar.frame y w).col 0 = (-slope y) • vsharp (pt y t w) := by
  funext i
  simp only [Collar.frame, Pi.smul_apply, Matrix.col, transpose_apply, vsharp, pt, tail_put]
  cases i using Fin.cases
  · simp
  · rw [block_succ, put_zero, put_succ, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply,
      neg_smul_neg, smul_comm]

theorem dn_pt {y : F} (hy : |y| < 2) {w : V3 F} (hw : w ⬝ᵥ w = 1) (t : F) :
    dn (pt y t w) *ᵥ (Collar.frame y w).col 0 =
      (-y / co y ^ 2) • pair 0 0 w := by
  apply smul_right_injective _ (Collar.Proof.rad_pos hy).ne'
  dsimp only
  let x := pt y t w
  have ht : tail x = rad y • w := tail_put ..
  have hz := Collar.Proof.z_pt hy hw t
  have hf : slope y * (co y * f x) = -1 := by rw [f, ht, factor_pt hy hw, scale_slope hy]
  have h : -slope y * (-(z x * f x)) = -y / co y ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ (Collar.Proof.co_pos y).ne')]
    calc _ = (co y * z x) * (slope y * (co y * f x)) := by ring
         _ = _ := by rw [hf, mul_neg_one, hz]
  rw [← mulVec_smul, frame_radial y t, mulVec_smul, dn_radial_comp, ht,
    smul_pair, smul_smul _ _ (rad y • w), h, smul_smul, smul_smul, smul_pair]
  simp only [mul_zero, mul_comm (rad y)]

end

/-! ## Symmetries -/

section

omit [Field F] in
theorem exists_pair (v : V5 F) : ∃ a c u, v = pair a c u := by
  refine ⟨v 0, v (Fin.succ 0), fun i => v i.succ.succ, ?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [pair, Fin.cons_succ]
    cases i using Fin.cases
    · rfl
    · rw [put_succ]

omit [Field F] in
theorem exists_last (v : V6 F) : ∃ u a, v = last u a := by
  refine ⟨fun i => v i.castSucc, v (Fin.last 5), ?_⟩
  funext i
  cases i using Fin.lastCases <;> simp only [last, Fin.snoc_castSucc, Fin.snoc_last]

variable [Cal.Circle F]

theorem rot_pair (τ : F) (R : M3 F) (a c : F) (u : V3 F) :
    rot τ R *ᵥ pair a c u =
      pair (a * cos τ - c * sin τ) (c * cos τ + a * sin τ) (R *ᵥ u) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change pair _ _ 0 ⬝ᵥ pair a c u = a * cos τ - c * sin τ
    rw [dot_pair, zero_dotProduct]
    ring
  | succ i =>
    change (pair (pair (cos τ) (-sin τ) 0) (pair _ _ 0) (fun j => pair 0 0 (R j))) i.succ ⬝ᵥ
      pair a c u = _
    rw [pair, Fin.cons_succ]
    conv_rhs => rw [pair, Fin.cons_succ]
    cases i using Fin.cases
    · rw [put_zero, dot_pair, put_zero, zero_dotProduct]
      ring
    · rw [put_succ, dot_pair, put_succ, zero_mul, zero_mul, zero_add, zero_add]
      rfl

theorem rot_last (τ : F) (R : M3 F) (v : V5 F) (a : F) :
    rot6 τ R *ᵥ last v a = last (rot τ R *ᵥ v) a := by
  funext i
  change last (fun j => last (rot τ R j) 0) (last 0 1) i ⬝ᵥ last v a = _
  conv_rhs => rw [last]
  rw [last]
  cases i using Fin.lastCases
  · rw [Fin.snoc_last, Fin.snoc_last, dot_last, zero_dotProduct, zero_add, one_mul]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, dot_last, zero_mul, add_zero]; rfl

variable [Spots F F] [CircleLaw F] {R : M3 F} (hR : Rᵀ * R = 1) (τ : F)
include hR

theorem dot_rot (u w : V5 F) :
    (rot τ R *ᵥ u) ⬝ᵥ eta *ᵥ rot τ R *ᵥ w = u ⬝ᵥ eta *ᵥ w := by
  obtain ⟨a,c,u,rfl⟩ := exists_pair u
  obtain ⟨s,t,w,rfl⟩ := exists_pair w
  rw [rot_pair, rot_pair, eta_pair, eta_pair, dot_pair, dot_pair, dot_orth hR]
  linear_combination -(a*s+c*t) * CircleLaw.sin_sq_add_cos_sq τ

theorem rot_orth : (rot τ R)ᵀ * eta * rot τ R = eta := by
  apply ext_bilinear
  intro u w
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_transpose, dot_rot hR]

theorem rot6_orth : (rot6 τ R)ᵀ * η6 * rot6 τ R = η6 := by
  apply ext_bilinear
  intro u w
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_transpose]
  obtain ⟨u,a,rfl⟩ := exists_last u
  obtain ⟨w,c,rfl⟩ := exists_last w
  rw [rot_last, rot_last, eta_last, eta_last, dot_last, dot_last, dot_rot hR]

variable (x : V4 F)

theorem n_transform : n (transform τ R x) = rot τ R *ᵥ n x := by
  rw [n, spatial_transform hR, n, rot_pair, transform, put_zero, CircleLaw.cos_add,
    CircleLaw.sin_add]

theorem m_transform : m (transform τ R x) = rot τ R *ᵥ m x := by
  rw [m, m, mulVec_smul, z_transform hR, transform, put_zero, CircleLaw.cos_add,
    CircleLaw.sin_add, rot_pair, mulVec_zero]

theorem X_transform : X (transform τ R x) = rot τ R *ᵥ X x := by
  rw [X, X, n_transform hR, z_transform hR, mulVec_smul]

theorem n6_transform : n6 (transform τ R x) = rot6 τ R *ᵥ n6 x := by
  rw [n6, n6, n_transform hR, z_transform hR, rot_last]

omit hR in
theorem m6_transform' : m6 (transform τ R x) = rot6 τ R *ᵥ m6 x := by
  rw [m6, m6, transform, put_zero, rot_last, rot_pair, CircleLaw.cos_add,
    CircleLaw.sin_add, mulVec_zero]
  ring_nf

end

/-! ## First derivatives -/

variable [Spots F F]

omit [Field F] in
theorem jac_col {ι : Type} (a : V4 F → ι → F) (x : V4 F) (i : Fin 4) :
    (Jac a x).col i = dv a x i := rfl

section
variable {x : V4 F}

omit [Field F] in
theorem nice_pair {a c : V4 F → F} {u : V4 F → V3 F}
    (ha : nice a x) (hc : nice c x) (hu : niceV u x) :
    niceV (fun y => pair (a y) (c y) (u y)) x := by
  intro i
  cases i using Fin.cases with
  | zero => exact ha
  | succ i =>
    simp only [pair, Fin.cons_succ]
    exact Collar.Proof.nice_put hc hu i

omit [Field F] in
theorem dv_pair (a c : V4 F → F) (u : V4 F → V3 F) (i : Fin 4) :
    dv (fun y => pair (a y) (c y) (u y)) x i =
      pair (D i a x) (D i c x) (dv u x i) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases
    · rfl
    · simp only [dv, pair, Fin.cons_succ, put_succ]

omit [Field F] in
theorem nice_last {u : V4 F → V5 F} {a : V4 F → F}
    (hu : niceV u x) (ha : nice a x) :
    niceV (fun y => last (u y) (a y)) x := by
  intro i
  cases i using Fin.lastCases <;> simp only [last, Fin.snoc_castSucc, Fin.snoc_last]
  · exact ha
  · exact hu _

omit [Field F] in
theorem dv_last (u : V4 F → V5 F) (a : V4 F → F) (i : Fin 4) :
    dv (fun y => last (u y) (a y)) x i = last (dv u x i) (D i a x) := by
  funext j
  cases j using Fin.lastCases <;> simp only [dv, last, Fin.snoc_castSucc, Fin.snoc_last]

end

section

variable [Cal.Circle F] [CircleLaw F]

theorem niceAt_cos (t : F) : niceAt cos t := CircleLaw.nice_cos _
theorem niceAt_sin (t : F) : niceAt sin t := CircleLaw.nice_sin _
theorem dot_cos (t : F) : Cal.dot cos t = -sin t := CircleLaw.D_cos _
theorem dot_sin (t : F) : Cal.dot sin t = cos t := CircleLaw.D_sin _

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [City F] [Laws F F]

section
variable (x : V4 F)

theorem nice_cos : nice (fun y => cos (y 0)) x :=
  (niceAt_cos _).comp_spatial (nice_proj 0)
theorem nice_sin : nice (fun y => sin (y 0)) x :=
  (niceAt_sin _).comp_spatial (nice_proj 0)

theorem nice_n : niceV n x :=
  nice_pair (nice_cos x) (nice_sin x) (nice_spatial x)
theorem nice_n6 : niceV n6 x := nice_last (nice_n x) (Collar.Proof.nice_z x)

theorem nice_m : niceV m x :=
  (nice_pair (nice_cos x) (nice_sin x) (niceV.const _)).smul (Collar.Proof.nice_z x)
theorem nice_m6 : niceV m6 x :=
  nice_last (nice_pair (nice_cos x).neg (nice_sin x).neg (niceV.const _)) (nice_const _)

theorem d_cos (i : Fin 4) :
    D i (fun y => cos (y 0)) x = -sin (x 0) * δ i := by
  rw [D_comp_scalar (niceAt_cos _) (nice_proj 0), dot_cos, D_proj, smul_eq_mul, mul_comm]
  simp only [δ, Pi.single_apply, eq_comm (a := i)]

theorem d_sin (i : Fin 4) :
    D i (fun y => sin (y 0)) x = cos (x 0) * δ i := by
  rw [D_comp_scalar (niceAt_sin _) (nice_proj 0), dot_sin, D_proj, smul_eq_mul, mul_comm]
  simp only [δ, Pi.single_apply, eq_comm (a := i)]

omit [Cal.Circle F] [CircleLaw F] in
theorem dv_spatial (i : Fin 4) : dv spatial x i = du x i := by
  change dv (fun y => f y • tail y) x i = _
  rw [dv_smul (nice_f x) (Collar.Proof.nice_tail x), D_f, dv_tail, add_comm]
  rfl

theorem dv_n (i : Fin 4) : dv n x i = (dn x).col i := by
  unfold n
  simp only [dv_pair, d_cos, d_sin, dv_spatial, dn_col]

theorem dv_n6 (i : Fin 4) : dv n6 x i = (e6 x).col i := by
  unfold n6
  simp only [dv_last, dv_n, D_z, e6_col]

theorem jac_n : Jac n x = dn x := ext_col (dv_n x)
theorem jac_n6 : Jac n6 x = e6 x := ext_col (dv_n6 x)

theorem nice_dn : niceM dn x := by
  rw [← show Jac n = _ from funext jac_n]
  exact (nice_n x).jac

theorem nice_e6 : niceM e6 x := by
  rw [← show Jac n6 = _ from funext jac_n6]
  exact (nice_n6 x).jac

theorem dm6 (i : Fin 4) :
    dv m6 x i = if i = 0 then -(e6 x).col i else 0 := by
  unfold m6
  rw [dv_last, dv_pair, D_neg (nice_cos x), D_neg (nice_sin x), d_cos, d_sin,
    dv_const, D_const, e6_col, dn_col]
  split
  · subst i
    have hb : b 0 = (0 : V3 F) := by funext j; simp [b, tail]
    have hv : v x 0 = 0 := rfl
    rw [← neg_one_smul F (last _ _), smul_last, smul_pair]
    simp only [du, hb, hv, smul_zero, zero_smul, zero_add, mul_zero, Pi.zero_apply, neg_one_mul]
  · rename_i hi
    rw [show δ i = (0:F) by simp [δ, Ne.symm hi]]
    simp only [mul_zero, neg_zero, Pi.zero_apply, zero_pair, zero_last]

end

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

theorem nice_X : niceV X x := (nice_n x).smul ((Collar.Proof.nice_z x).inv hz)

theorem nice_e : niceM e x :=
  (nice_dn x).sub (fun i j => (nice_X hz i).mul (nice_v x j))

theorem nice_eUp : niceM eUp x :=
  (nice_e hz).mul ((isMetric_g x).nice.inv (isMetric_g x).det_ne)

theorem nice_ee : niceM ee x := (nice_e hz).smul ((Collar.Proof.nice_z x).inv hz)

theorem jac_X : Jac X x = ee x := by
  apply ext_col
  intro i
  rw [jac_col]
  unfold X
  rw [dv_smul ((Collar.Proof.nice_z x).inv hz) (nice_n x), dv_n, D_z_inv hz,
    ee, smul_col, e, sub_col, outer_col, X]
  rw [smul_sub, smul_smul, smul_smul, neg_mul, neg_mul, neg_smul, sub_eq_add_neg, add_comm,
    mul_right_comm]

end

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Cal.Circle F] [CircleLaw F] in
theorem jac_mat {ι : Type} [Fintype ι] (R : Matrix ι ι F) {a : V4 F → ι → F} {x}
    (ha : niceV a x) :
    Jac (fun y => R *ᵥ a y) x = R * Jac a x := by
  apply ext_col
  intro i
  rw [jac_col, dv_mulVec (niceM.const R) ha, dm_const, Pi.zero_apply, zero_mulVec,
    zero_add, mul_col, jac_col]

variable {R : M3 F} (hR : Rᵀ * R = 1) (τ : F) (x : V4 F)
include hR

theorem dn_transform : dn (transform τ R x) * border R = rot τ R * dn x := by
  have h := Jac_comp (nice_n _) (nice_transform τ R x)
  simp only [n_transform hR, jac_mat _ (nice_n x), jac_n, jac_transform] at h
  exact h.symm

theorem e6_transform : e6 (transform τ R x) * border R = rot6 τ R * e6 x := by
  have h := Jac_comp (nice_n6 _) (nice_transform τ R x)
  simp only [n6_transform hR, jac_mat _ (nice_n6 x), jac_n6, jac_transform] at h
  exact h.symm

theorem e_transform : e (transform τ R x) * border R = rot τ R * e x := by
  rw [e, e, Matrix.sub_mul, Matrix.mul_sub, dn_transform hR, vecMulVec_mul, mul_vecMulVec,
    X_transform hR, v_transform hR, ← vecMul_transpose (border R), vecMul_vecMul,
    border_transpose,
    border_mul, hR, border_one, vecMul_one]

end

/-! ## Gauss equation for immersions -/

variable [Streets F] [Algebra ℚ F]

open Ext

section Connection

/-- Array used in lowering the first index of the Christoffels. -/
def firstKind (d : Fin 4 → M4 F) (i : Fin 4) : M4 F :=
  Matrix.of fun a j => d i j a + d j i a - d a i j

omit [Streets F] [Spots F F] in
theorem christ_mul (u : M4 F) (d : Fin 4 → M4 F) (a i j : Fin 4) :
    EE.christ u d a i j = EE.half * (u * firstKind d i) a j := rfl

variable {k : V4 F → M4 F}

omit [Streets F] in
theorem christMat_mul (x : V4 F) (i) :
    christMat k x i = (EE.half:F) • ((k x)⁻¹ * firstKind (dm k x) i) := rfl

variable [Laws F F] {x : V4 F}

omit [Algebra ℚ F] in
theorem nice_firstKind (hk : niceM k x) (i) :
    niceM (fun y => firstKind (dm k y) i) x :=
  fun a j => ((nice_dm hk i j a).add (nice_dm hk j i a)).sub (nice_dm hk a i j)

omit [Algebra ℚ F] in
theorem dm_firstKind (hk : niceM k x) (i l) :
    dm (fun y => firstKind (dm k y) i) x l = firstKind (ddm k x l) i := by
  ext a j
  rw [dm_apply]
  simp only [firstKind, of_apply]
  rw [D_sub ((nice_dm hk i j a).add (nice_dm hk j i a)) (nice_dm hk a i j),
    D_add (nice_dm hk i j a) (nice_dm hk j i a)]
  rfl

theorem nice_christ (hk : IsMetricAt k x) (i : Fin 4) :
    niceM (fun y => christMat k y i) x := by
  simp only [christMat_mul]
  exact ((hk.nice.inv hk.det_ne).mul (nice_firstKind hk.nice i)).smul (nice_const _)

theorem dm_christ (hk : IsMetricAt k x) (i l a j : Fin 4) :
    dm (fun y => christMat k y i) x l a j = dChrist k x l a i j := by
  have hu := hk.nice.inv hk.det_ne
  have hf := nice_firstKind hk.nice i
  simp only [christMat_mul]
  rw [dm_const_smul _ (hu.mul hf), Pi.smul_apply, dm_mul hu hf, dm_inv hk.nice hk.det_ne,
    dm_firstKind hk.nice, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add, add_comm]
  simp only [dChrist, EE.dChrist, EE.linChrist, Pi.add_apply, christ_mul]

def curvature (k : V4 F → M4 F) (x : V4 F) (i j : Fin 4) : M4 F :=
  dm (fun y => christMat k y j) x i - dm (fun y => christMat k y i) x j +
    (christMat k x i * christMat k x j - christMat k x j * christMat k x i)

theorem curv_apply (hk : IsMetricAt k x) (i j a b : Fin 4) :
    curvature k x i j a b = riemannUp k x a b i j := by
  simp only [curvature, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, dm_christ hk,
    ← Finset.sum_sub_distrib]
  rfl

theorem riemann_eq (hk : IsMetricAt k x) (a b i j : Fin 4) :
    riemann k x a b i j = (k x * curvature k x i j) a b := by
  simp only [Matrix.mul_apply, curv_apply hk]
  rfl

end Connection

section

variable {ι : Type} [Fintype ι]

/-- Local data of an immersion into pseudo-Euclidean space. -/
structure Immersion (A : V4 F → ι → F) (E : V4 F → Matrix ι (Fin 4) F) (H : Matrix ι ι F)
    (k : V4 F → M4 F) (x : V4 F) : Prop where
  nice : niceV A x
  jac : Jac A =ᶠ[hood x] E
  ambient : H.IsSymm
  metric : IsMetricAt k x
  induced : (fun y => (E y)ᵀ * H * E y) =ᶠ[hood x] k

/-- Second fundamental form with its first slot contracted against the i-th unit vector. -/
def second (E : V4 F → Matrix ι (Fin 4) F) (k : V4 F → M4 F) (i : Fin 4)
    (x : V4 F) : Matrix ι (Fin 4) F :=
  dm E x i - E x * christMat k x i

variable [Laws F F]

omit [Algebra ℚ F] in
theorem dm_bil {E B : V4 F → Matrix ι (Fin 4) F} {x} (hE : niceM E x)
    (hB : niceM B x) (H : Matrix ι ι F) (i) :
    dm (fun y => (E y)ᵀ * H * B y) x i = (dm E x i)ᵀ * H * B x + (E x)ᵀ * H * dm B x i := by
  rw [dm_mul (hE.transpose.mul (niceM.const H)) hB, dm_mul hE.transpose (niceM.const H),
    dm_transpose, dm_const, Pi.zero_apply, Matrix.mul_zero, add_zero]

namespace Immersion

variable {A : V4 F → ι → F} {E : V4 F → Matrix ι (Fin 4) F} {H : Matrix ι ι F}
  {k : V4 F → M4 F} {x : V4 F} (ha : Immersion A E H k x)
include ha

omit [Algebra ℚ F] in
theorem niceE : niceM E x := ha.nice.jac.congr ha.jac

theorem nice_second (i : Fin 4) : niceM (second E k i) x :=
  (nice_dm ha.niceE i).sub (ha.niceE.mul (nice_christ ha.metric i))

omit [Algebra ℚ F] in
theorem symmetric (i j) : (dm E x i).col j = (dm E x j).col i := by
  rw [← dm_congr ha.nice.jac ha.jac]
  funext a
  exact D_comm (ha.nice a) i j

omit [Algebra ℚ F] in
theorem dm_metric (a i j) :
    dm k x i j a =
      (dm E x i).col j ⬝ᵥ H *ᵥ (E x).col a + (E x).col j ⬝ᵥ H *ᵥ (dm E x i).col a := by
  have h := (ha.niceE.transpose.mul (niceM.const H)).mul ha.niceE
  rw [← dm_congr h ha.induced, dm_bil ha.niceE ha.niceE, Matrix.add_apply, gram_col, gram_col]

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

omit [Algebra ℚ F] [Laws F F] in
theorem induced_eq : (E x)ᵀ * H * E x = k x := by
  have h := hood_self ha.induced
  exact h

omit [Algebra ℚ F] in
theorem eventually : ∀ᶠ y in hood x, Immersion A E H k y := by
  filter_upwards [ha.nice.eventually, City.hood_hood ha.jac,
    ha.metric.eventually, City.hood_hood ha.induced] with y hA hE hm hi
  exact ⟨hA, hE, ha.ambient, hm, hi⟩

omit [City F] in
/-- Tangential projection formula: the Christoffels. -/
theorem projection (i : Fin 4) :
    (E x)ᵀ * H * dm E x i = k x * christMat k x i := by
  ext a j
  apply mul_left_cancel₀ two_ne_zero
  rw [gram_col, low ha.metric, ha.dm_metric, ha.dm_metric, ha.dm_metric]
  rw [ha.symmetric j i, bil_symm ha.ambient ((dm E x i).col j),
    bil_symm ha.ambient ((dm E x a).col i), ha.symmetric i a, ha.symmetric j a]
  ring

theorem normal (i : Fin 4) : (E x)ᵀ * H * second E k i x = 0 := by
  rw [second, Matrix.mul_sub, ha.projection, ← Matrix.mul_assoc _ (E x), ha.induced_eq,
    sub_self]

-- Differentiate normality Eᵀ H Bⱼ = 0 along i. In the first term, the other
-- factor ∂ᵢE can be replaced by Bᵢ by normality. In the second term expand
-- ∂ᵢBⱼ = ∂ᵢ∂ⱼE − ∂ᵢE Γⱼ − E ∂ᵢΓⱼ. Only the projected piece E Γᵢ
-- of ∂ᵢE survives there. What results antisymmetrizes to the Gauss equation.

theorem gauss_pre (i j : Fin 4) :
    (second E k i x)ᵀ * H * second E k j x =
      k x * (dm (fun y => christMat k y j) x i + christMat k x i * christMat k x j) -
        (E x)ᵀ * H * ddm E x i j := by
  have hn := (ha.niceE.transpose.mul (niceM.const H)).mul (ha.nice_second j)
  have he := dm_congr hn (g := fun _ => 0) (ha.eventually.mono fun _ hy => hy.normal j)
  have h := congrFun he i
  rw [dm_bil ha.niceE (ha.nice_second j), dm_const, Pi.zero_apply] at h
  nth_rw 1 [second]
  rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc _ _ H,
    Matrix.mul_assoc _ ((E x)ᵀ * H), ha.normal, Matrix.mul_zero, sub_zero,
    eq_neg_of_add_eq_zero_left h]
  unfold second ddm
  have hΓ := nice_christ ha.metric j
  rw [dm_sub (nice_dm ha.niceE j) (ha.niceE.mul hΓ), Pi.sub_apply, dm_mul ha.niceE hΓ,
    Matrix.mul_sub, Matrix.mul_add, ← Matrix.mul_assoc _ (dm E x i), ha.projection,
    ← Matrix.mul_assoc _ (E x), ha.induced_eq, Matrix.mul_add,
    Matrix.mul_assoc (k x) (christMat k x i)]
  abel

theorem gauss (i j : Fin 4) :
    k x * curvature k x i j = (second E k i x)ᵀ * H * second E k j x -
      (second E k j x)ᵀ * H * second E k i x := by
  rw [ha.gauss_pre, ha.gauss_pre, ddm_comm ha.niceE, curvature]
  simp only [Matrix.mul_add, Matrix.mul_sub]
  abel

-- Computing second fundamental form along a normal found explicitly.

theorem second_eq {u : V4 F → ι → F} (hu : niceV u x)
    (hn : ∀ᶠ y in hood x, u y ᵥ* H ᵥ* E y = 0) (i : Fin 4) :
    u x ᵥ* H ᵥ* second E k i x = -(dv u x i ᵥ* H ᵥ* E x) := by
  have hh := hu.vecMul (niceM.const H)
  have d := congrFun (dv_congr (hh.vecMul ha.niceE) (g := fun _ => 0) hn) i
  rw [dv_vecMul hh ha.niceE, dv_vecMul hu (niceM.const H), dm_const, dv_const, Pi.zero_apply,
    Pi.zero_apply, vecMul_zero, add_zero] at d
  rw [second, vecMul_sub, ← vecMul_vecMul _ (E x), hood_self hn, zero_vecMul,
    sub_zero, eq_neg_of_add_eq_zero_right d]

end Immersion

end

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
  [Cal.Circle F] [CircleLaw F]

/-! ## Cone immersion -/

section
variable (x : V4 F)

omit [Algebra ℚ F] in
theorem immersion6 : Immersion n6 e6 η6 g x where
  nice := nice_n6 x
  jac := Eventually.of_forall jac_n6
  ambient := eta6_symm
  metric := isMetric_g x
  induced := Eventually.of_forall e6_metric

theorem n6_second (i : Fin 4) :
    n6 x ᵥ* η6 ᵥ* second e6 g i x = -g x i := by
  rw [(immersion6 x).second_eq (nice_n6 x) (Eventually.of_forall n6_e), dv_n6, ← e6_metric]
  rfl

theorem m6_second (i : Fin 4) :
    m6 x ᵥ* η6 ᵥ* second e6 g i x = g x i - h x i := by
  rw [(immersion6 x).second_eq (nice_m6 x) (Eventually.of_forall m6_e), dm6]
  split
  · subst i
    rw [neg_vecMul, neg_vecMul, neg_neg]
    change ((e6 x)ᵀ * (η6 : M6 F) * e6 x) 0 = _
    rw [e6_metric, h_eq, hor, block_zero]
    funext j
    cases j using Fin.cases <;> simp [put_succ]
  · rename_i hi
    rw [zero_vecMul, zero_vecMul, neg_zero, h]
    funext j
    simp [single, Ne.symm hi]

theorem second6 (i : Fin 4) :
    second e6 g i x = - vecMulVec (n6 x) (h x i) - vecMulVec (m6 x) (g x i) := by
  conv_lhs => rw [← Matrix.one_mul (second e6 g i x), ← resolve6 x]
  simp only [Matrix.add_mul, vecMulVec_mul, n6_second, m6_second]
  rw [Matrix.mul_assoc _ (e6 x)ᵀ, Matrix.mul_assoc _ _ (second e6 g i x),
    (immersion6 x).normal, Matrix.mul_zero, zero_add]
  ext a b
  simp only [Matrix.add_apply, vecMulVec_apply, Matrix.sub_apply, Pi.neg_apply, Pi.sub_apply,
    Matrix.neg_apply]
  ring

theorem gauss6 (i : Fin 4) :
    dm e6 x i - e6 x * christMat g x i =
      -vecMulVec (n6 x) (h x i) - vecMulVec (m6 x) (g x i) := second6 x i

theorem hess_z (i j : Fin 4) :
    dv v x i j - ∑ a, christ g x a i j * v x a = -z x * h x i j := by
  have hh := congrFun (congrArg (fun M => M (Fin.last 5)) (gauss6 x i)) j
  simp only [e6, last, n6, m6, Matrix.sub_apply, dm_apply, Matrix.mul_apply, of_apply,
    Fin.snoc_last, Matrix.neg_apply, vecMulVec_apply, zero_mul, sub_zero] at hh
  simp only [mul_comm _ (v x _), neg_mul]
  exact hh

-- Time dyad remainder: cancels in Gauss antisymmetrization.

theorem bil6 (i j a b : Fin 4) :
    ((second e6 g i x)ᵀ * (η6 : M6 F) * second e6 g j x) a b =
      h x i a * h x j b - δ i * δ j * δ a * δ b := by
  nth_rw 1 [second6]
  simp only [transpose_sub, transpose_neg, transpose_vecMulVec, Matrix.sub_mul,
    Matrix.neg_mul, vecMulVec_mul, n6_second, m6_second, Matrix.sub_apply,
    Matrix.neg_apply, vecMulVec_apply, Pi.neg_apply, Pi.sub_apply, g_apply]
  ring

theorem riemann_g (a b i j : Fin 4) :
    riemann g x a b i j = h x a i * h x b j - h x a j * h x b i := by
  rw [riemann_eq (isMetric_g x), (immersion6 x).gauss, Matrix.sub_apply, bil6, bil6]
  rw [(h_symm x).apply a i, (h_symm x).apply a j, (h_symm x).apply b i, (h_symm x).apply b j]
  ring

end

/-! ## Hyperboloid immersion -/

section
variable {x : V4 F} (hz : z x ≠ 0)
include hz

omit [Algebra ℚ F] in
theorem immersion : Immersion X ee eta G x where
  nice := nice_X hz
  jac := ((Collar.Proof.nice_z x).eventually_ne hz).mono fun _ => jac_X
  ambient := eta_symm
  metric := isMetric_G hz
  induced := ((Collar.Proof.nice_z x).eventually_ne hz).mono fun _ => ee_metric

theorem X_second (i : Fin 4) :
    X x ᵥ* eta ᵥ* second ee G i x = -G x i := by
  have hn : ∀ᶠ y in hood x, X y ᵥ* eta ᵥ* ee y = 0 := by
    filter_upwards [(Collar.Proof.nice_z x).eventually_ne hz] with y hy
    funext j
    change _ ⬝ᵥ (ee y).col j = 0
    rw [← dotProduct_mulVec, X_ee_col hy]
  rw [(immersion hz).second_eq (nice_X hz) hn, ← jac_col, jac_X hz, ← ee_metric hz]
  rfl

section
omit [Spots F F] [Streets F] [Algebra ℚ F] [LinearOrder F] [IsStrictOrderedRing F]
  [City F] [Laws F F] [CircleLaw F]

theorem z_ee : z x • ee x = e x := by rw [ee, smul_smul, mul_inv_cancel₀ hz, one_smul]

theorem z_X (i : Fin 4) :
    z x • z x • vecMulVec (X x) (G x i) = vecMulVec (X x) (g x i) := by
  rw [smul_smul, ← sq]
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, vecMulVec_apply, G, Matrix.smul_apply,
    mul_left_comm, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hz)]

end

theorem secondX (i : Fin 4) : second ee G i x = vecMulVec (X x) (G x i) := by
  conv_lhs => rw [← Matrix.one_mul (second ee G i x), ← resolve hz]
  rw [← z_ee hz, transpose_smul, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (eUp x),
    Matrix.mul_assoc (eUp x), Matrix.smul_mul, Matrix.smul_mul, (immersion hz).normal,
    smul_zero, Matrix.mul_zero, vecMulVec_mul, vecMulVec_mul, X_second hz]
  ext a b
  simp [vecMulVec_apply]

theorem gauss (i : Fin 4) :
    dm ee x i - ee x * christMat G x i = vecMulVec (X x) (G x i) := secondX hz i

theorem bilX (i j a b : Fin 4) :
    ((second ee G i x)ᵀ * (eta : M5 F) * second ee G j x) a b =
      -(G x i a * G x j b) := by
  nth_rw 1 [secondX hz]
  rw [transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul, X_second hz,
    vecMulVec_apply, Pi.neg_apply, mul_neg]

theorem riemann_G (a b i j : Fin 4) :
    riemann G x a b i j = G x a j * G x b i - G x a i * G x b j := by
  rw [riemann_eq (isMetric_G hz), (immersion hz).gauss, Matrix.sub_apply, bilX hz, bilX hz]
  have s := (isMetric_G hz).isSymm
  rw [s.apply a i, s.apply a j, s.apply b i, s.apply b j]
  ring

theorem dm_e (i : Fin 4) :
    dm e x i =
      v x i • ee x + z x • vecMulVec (X x) (G x i) + e x * christMat G x i := by
  have he := ((Collar.Proof.nice_z x).eventually_ne hz).mono fun _ h => (z_ee h).symm
  rw [dm_congr (nice_e hz) he, dm_smul (Collar.Proof.nice_z x) (nice_ee hz), D_z,
    sub_eq_iff_eq_add.mp (gauss hz i), smul_add, ← Matrix.smul_mul, z_ee hz, add_assoc]

theorem gauss_compact (i : Fin 4) :
    z x • (dm e x i - e x * christMat g x i) =
      vecMulVec (m x) (g x i) - vecMulVec ((e x).col i) (v x) := by
  rw [dm_e hz, christ_G hz, Matrix.mul_sub, ← add_sub_assoc, sub_right_comm,
    add_sub_cancel_right, Matrix.mul_smul, smul_sub, smul_smul (z x) (z x)⁻¹, mul_inv_cancel₀ hz,
    one_smul, smul_add, smul_comm (z x) (v x i), z_ee hz, z_X hz, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec, mul_vecMulVec,
    mulVec_single_one, ← m_eq hz, add_vecMulVec]
  abel

end

/-! ## Ricci contraction -/

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Cal.Circle F] [CircleLaw F] in
-- Ricci when Riemann = σ times the constant-curvature form on a factor P.
theorem ricci_projector {k : V4 F → M4 F} {x} (hk : IsMetricAt k x)
    (P L : M4 F) (hp : P * P = P) (hl : k x * P = L) (σ : F)
    (hr : ∀ a b i j, riemann k x a b i j = σ * (L a i * L b j - L a j * L b i)) :
    ricci k x = (σ * (P.trace - 1)) • L := by
  have hu : (k x)⁻¹ * L = P := by
    rw [← hl, ← Matrix.mul_assoc, nonsing_inv_mul _ hk.det_ne.isUnit, one_mul]
  have hm : L * P = L := by rw [← hl, Matrix.mul_assoc, hp]
  have hup (a b i j : Fin 4) :
      riemannUp k x a b i j = σ * (P a i * L b j - P a j * L b i) := by
    let C := curvature k x i j
    have eq : curvature k x i j = (k x)⁻¹ * (k x * C) := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hk.det_ne.isUnit, one_mul]
    rw [← curv_apply hk, eq, Matrix.mul_apply]
    simp only [C, ← riemann_eq hk, hr]
    simp_rw [mul_left_comm _ σ]
    rw [← Finset.mul_sum]
    simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
      ← Finset.sum_mul, ← Matrix.mul_apply, hu]

  ext b j
  change ∑ a, riemannUp k x a b a j = _
  simp_rw [hup]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hbj : ∑ a, P a j * L b a = L b j := by
    simp only [mul_comm _ (L b _), ← Matrix.mul_apply, hm]
  rw [hbj, Matrix.smul_apply, smul_eq_mul, mul_assoc, sub_mul, one_mul]
  rfl

theorem ricci_G {x : V4 F} (hz : z x ≠ 0) :
    ricci G x = (-3:F) • G x := by
  rw [ricci_projector (isMetric_G hz) 1 (G x) (one_mul _) (mul_one _) (-1)]
  · norm_num
  · intros; rw [riemann_G hz, neg_one_mul, neg_sub]

theorem ricci_g (x : V4 F) : ricci g x = (2:F) • h x := by
  let P : M4 F := diagonal fun i => if i = 0 then 0 else 1
  have hp : P * P = P := by simp [P, diagonal_mul_diagonal]
  have hl : g x * P = h x := by
    ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [g, h, P, hi, hj, diagonal_apply, single] <;> grind
  have ht : P.trace = 3 := by
    rw [Matrix.trace, Fin.sum_univ_succ]
    simp [P]
  rw [ricci_projector (isMetric_g x) P (h x) hp hl 1]
  · rw [ht]
    norm_num
  · intros; rw [riemann_g, one_mul]

end Proof
end

theorem makeAPI : API where
  factor_pos := Proof.factor_pos
  spatial_sq := Proof.spatial_sq
  D_z := Proof.D_z
  v_sharp := Proof.v_sharp
  v_sq := Proof.v_sq
  v_frame := Proof.v_frame
  hess_z := Proof.hess_z
  axes_t_mul := Proof.axes_t_mul
  axes_mul_t := Proof.axes_mul_t
  axes_det := Proof.axes_det
  co_frame := Proof.co_frame
  frame_co := Proof.frame_co
  det_coframe := Proof.det_coframe
  co_metric := Proof.co_metric
  frame_metric := Proof.frame_metric
  frame_conn := Proof.frame_conn
  co_conn := Proof.co_conn
  jac_n := Proof.jac_n
  n_dot := Proof.n_dot
  n_dn := Proof.n_dn
  dn_metric := Proof.dn_metric
  jac_X := Proof.jac_X
  X_dot := Proof.X_dot
  X_e := Proof.X_e
  e_metric := Proof.e_metric
  ee_metric := Proof.ee_metric
  resolve := Proof.resolve
  gauss := Proof.gauss
  m_eq := Proof.m_eq
  gauss_compact := Proof.gauss_compact
  jac_n6 := Proof.jac_n6
  n6_null := Proof.n6_null
  n6_m6 := Proof.n6_m6
  m6_dot := Proof.m6_dot
  n6_e := Proof.n6_e
  m6_e := Proof.m6_e
  e6_metric := Proof.e6_metric
  resolve6 := Proof.resolve6
  gauss6 := Proof.gauss6
  dm6 := Proof.dm6
  dn_radial := Proof.dn_radial
  christ_G_radial := Proof.christ_G_radial
  n_pt := Proof.n_pt
  dn_pt := Proof.dn_pt
  isMetric_g := Proof.isMetric_g
  isMetric_G := Proof.isMetric_G
  christ_G := Proof.christ_G
  christ_g_time := Proof.christ_g_time
  riemann_g := Proof.riemann_g
  ricci_g := Proof.ricci_g
  riemann_G := Proof.riemann_G
  ricci_G := Proof.ricci_G
  jac_transform := Proof.jac_transform
  rot_orth := Proof.rot_orth
  rot6_orth := Proof.rot6_orth
  z_transform := Proof.z_transform
  v_transform := Proof.v_transform
  g_transform := Proof.g_transform
  n_transform := Proof.n_transform
  m_transform := Proof.m_transform
  X_transform := Proof.X_transform
  n6_transform := Proof.n6_transform
  m6_transform := fun _ => Proof.m6_transform'
  dn_transform := Proof.dn_transform
  e_transform := Proof.e_transform
  e6_transform := Proof.e6_transform
  frame_transform := Proof.frame_transform
  co_transform := Proof.co_transform
  frameRot_eq := Proof.frameRot_eq
  frameRot_orth := Proof.frameRot_orth
  det_frameRot := Proof.det_frameRot
  frameRot_rot := Proof.frameRot_rot
  dm_frameRot := Proof.dm_frameRot
  nice_transform := Proof.nice_transform
  nice_frameRot := Proof.nice_frameRot
  nice_axes := Proof.nice_axes
  nice_frame := Proof.nice_frame
  nice_coframe := Proof.nice_coframe
  nice_dn := Proof.nice_dn
  nice_e6 := Proof.nice_e6
  nice_v := Proof.nice_v
  nice_vsharp := Proof.nice_vsharp
  nice_n := Proof.nice_n
  nice_m := Proof.nice_m
  nice_n6 := Proof.nice_n6
  nice_m6 := Proof.nice_m6
  nice_e := Proof.nice_e
  nice_eUp := Proof.nice_eUp
  nice_ee := Proof.nice_ee
  nice_X := Proof.nice_X

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Hyp.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp
