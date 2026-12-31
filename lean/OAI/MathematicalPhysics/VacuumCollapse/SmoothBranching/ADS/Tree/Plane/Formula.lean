module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIAlg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Algebra for the diamond tree

* Coupling profile (`couple`) and its verification.
* Wall-value null contraction (`Wall`).
* Cubic source and density coefficients (`weights`), reversal and regularity.
* Criterion (`Check`) to set up the canonical calculation.

For the direct metric route to the ADS four-wave tree comparison;
see `API.Alg`. The calculations aren't on the momentum shell of
total energy and momentum zero; below we can treat the waves as
independent.

# Coupling profile

For the plane-wave calculation (`AlgAPI`). The particular solution
on pairing two waves. We work directly in radial gauge and verify the
constraints directly; no Green's functions or Bianchi propagation.
Here we set up the tensor operations and establish the algebra for this
profile; other files will take care of geometric bookkeeping and derivatives.

All momenta and tensors here have tangential indices only. The flat
Lorentz metric (`ceta3`) is implicit in contractions. The mode of leg
`l` has tangential logarithmic derivative `I * l.k`, radial `I * l.b`.
Profiles multiply modes; in particular we're leaving off exponentials here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Formula

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open scoped KArith KArith.Vector RealArith TensorLinear

/-! ## Tangential Ricci algebra

Intrinsic connection coefficients (lower their last index with the flat
metric, factor out I) have linearized value `conn`. The corrections
for raising in the perturbed metric use `cross`. Ricci in terms of
these coefficients has linear `div` and bilinear `quad`.
`step` collects the nonlinear terms, including the correction from
`cross`, for two children merging to total momentum `v`.
-/

abbrev Con := Fin 3 → CM 3

def mm (A B : CM 3) := A * ceta3 * B

def ap (A : CM 3) (v : CV 3) := A *ᵥ (ceta3 *ᵥ v)

def dy (v w : CV 3) := vecMulVec v w + vecMulVec w v

def conn (v : CV 3) (A : CM 3) : Con :=
  fun i ↦ of (fun j k ↦ (v i * A j k + v j * A i k - v k * A i j) / 2)

def cross (C : Con) (A : CM 3) : Con := fun i ↦ mm (C i) A

def div (v : CV 3) (C : Con) : CM 3 :=
  of (fun i j ↦ tr (C i) * v j - ap (C i) v j)

def quad (C D : Con) : CM 3 :=
  of (fun i j ↦ dot (D i) (C j) - ap (D i) (fun k ↦ tr (C k)) j)

def step (v : CV 3) (A : CM 3) (C : Con) (B : CM 3) (D : Con) : CM 3 :=
  quad C D + quad D C - div v (cross C B + cross D A)

section

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]

structure Bi (f : E → F → G) : Prop where
  add_left : ∀ x y z, f (x + y) z = f x z + f y z
  add : ∀ x y z, f x (y + z) = f x y + f x z
  smul_left : ∀ (c : ℂ) x y, f (c • x) y = c • f x y
  smul : ∀ (c : ℂ) x y, f x (c • y) = c • f x y

namespace Bi

variable {f : E → F → G}

def linear (h : Bi f) : E →ₗ[ℂ] F →ₗ[ℂ] G :=
  LinearMap.mk₂ ℂ f h.add_left h.smul_left h.add h.smul

theorem neg (h : Bi f) (x y) : f x (-y) = -f x y :=
  map_neg (h.linear x) y

theorem neg_left (h : Bi f) (x y) : f (-x) y = -f x y :=
  map_neg (h.linear.flip y) x

theorem sub (h : Bi f) (x y z) : f x (y - z) = f x y - f x z :=
  map_sub (h.linear x) y z

theorem sub_left (h : Bi f) (x y z) : f (x - y) z = f x z - f y z :=
  map_sub (h.linear.flip z) x y

theorem zero (h : Bi f) (x) : f x 0 = 0 :=
  map_zero (h.linear x)

theorem zero_left (h : Bi f) (x) : f 0 x = 0 :=
  map_zero (h.linear.flip x)

theorem both (h : Bi f) (c d : ℂ) (x y) :
    f (c • x) (d • y) = (c * d) • f x y := by
  rw [h.smul_left, h.smul, smul_smul]

theorem neg_neg (h : Bi f) (x y) : f (-x) (-y) = f x y := by
  rw [h.neg, h.neg_left, _root_.neg_neg]

end Bi
end

namespace Bi

variable {E F G : Type*} [NormedAddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup F] [Module ℂ F] [NormedAddCommGroup G] [Module ℂ G] {f : E → F → G}

theorem bil [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] (h : Bi f) : Bil f :=
  ⟨fun y ↦ .of_linear ((h.linear.flip y).restrictScalars ℝ),
    fun x ↦ .of_linear ((h.linear x).restrictScalars ℝ)⟩

end Bi

local macro "tensor3" " [" ts:SmoothBranching.TensorLinear.triggerRule,* "]" : tactic =>
  `(tactic| tensor_linear unfolding [mm, cmink, ap, dy, dot, tr, Matrix.trace, Matrix.diag,
      conn, cross, div, quad] [$ts,*])

local macro "bi3" : tactic => `(tactic| (constructor <;> intros <;> tensor3 []))

theorem bi_mm : Bi mm := by bi3
theorem bi_cmink : Bi cmink := by bi3
theorem bi_ap : Bi ap := by bi3
theorem bi_dy : Bi dy := by bi3
theorem bi_dot : Bi dot := ⟨add_dot, dot_add, fun _ _ _ ↦ smul_dot .., fun _ _ _ ↦ dot_smul ..⟩
theorem bi_conn : Bi conn := by bi3
theorem bi_cross : Bi cross := by bi3
theorem bi_div : Bi div := by bi3
theorem bi_quad : Bi quad := by bi3

theorem dy_transpose (v w : CV 3) : (dy v w)ᵀ = dy v w := by tensor3 []

theorem mm_transpose (A B : CM 3) : (mm A B)ᵀ = mm Bᵀ Aᵀ := by tensor3 [ceta3_transpose]

section

variable (v : CV 3) (A A' B : CM 3) (C C' D : Con) (x : ℂ)

theorem step_swap : step v A C B D = step v B D A C := by
  rw [step, step, add_comm, add_comm (cross C B)]

theorem step_add_left : step v (A + A') (C + C') B D = step v A C B D + step v A' C' B D := by
  simp only [step, bi_quad.add, bi_quad.add_left, bi_div.add, bi_cross.add_left, bi_cross.add]
  kmodule ℂ

theorem step_smul_left : step v (x • A) (x • C) B D = x • step v A C B D := by
  simp only [step, bi_quad.smul, bi_quad.smul_left, bi_cross.smul_left, bi_cross.smul,
    ← smul_add, bi_div.smul, ← smul_sub]

theorem step_smul_right : step v A C (x • B) (x • D) = x • step v A C B D := by
  rw [step_swap, step_smul_left, step_swap]

theorem step_neg_left : step v (-A) (-C) B D = -step v A C B D := by
  simpa using step_smul_left v A B C D (-1)

theorem step_neg_right : step v A C (-B) (-D) = -step v A C B D := by
  rw [step_swap, step_neg_left, step_swap]

end

/-! ## Profile formula -/

def k (l : Leg) := vec l.k
def c (l : Leg) := conn (k l) l.A

def gauge (v : CV 3) (A : CM 3) := ap A v - (tr A / 2) • v

section

variable (l m : Leg)

def p := k l + k m
def b := l.b + m.b
def x := l.b * m.b
def α := cmink (k l) (k m)
def q := cmink (p l m) (p l m) + b l m ^ 2

def h := dot l.A m.A
def C := mm l.A m.A + mm m.A l.A

/-- Tangential Ricci mixed term. -/
def R := step (p l m) l.A (c l) m.A (c m)

/-- Invert the tensor operator q id − p ⊙ gauge. -/
def resolvent (A : CM 3) :=
  (q l m * b l m ^ 2)⁻¹ •
    (b l m ^ 2 • A + dy (p l m) (gauge (p l m) A))

def tau := (-(x l m ^ 2) * h l m / 2) / b l m ^ 2

def W := resolvent l m ((-2 * x l m) • R l m + x l m ^ 2 • C l m)

def U := resolvent l m ((2 : ℂ) • (W l m - R l m - tau l m • ceta3))

end

def couple : Coupling := fun l m ↦ (U l m, W l m)

theorem bi_gauge : Bi gauge := by
  unfold gauge; bi3

section

variable (l m : Leg)

theorem k_rev : k l.rev = k l := rfl

theorem c_rev : c l.rev = -c l := bi_conn.neg ..

theorem p_rev : p l.rev m.rev = p l m := rfl

theorem b_rev : b l.rev m.rev = -(b l m) := (neg_add ..).symm

theorem x_rev : x l.rev m.rev = x l m := neg_mul_neg ..

theorem q_rev : q l.rev m.rev = q l m := by rw [q, b_rev, neg_sq]; rfl

theorem R_rev : R l.rev m.rev = R l m := by
  rw [R, p_rev, Leg.rev_A, Leg.rev_A, c_rev, c_rev, step_neg_left, step_neg_right, neg_neg]
  rfl

theorem tau_rev : tau l.rev m.rev = tau l m := by
  simp only [tau, x_rev, h, Leg.rev_A, bi_dot.neg_neg, b_rev, neg_sq]

theorem resolvent_rev : resolvent l.rev m.rev = resolvent l m := by
  funext A
  simp only [resolvent, p_rev, q_rev, b_rev, neg_sq]

theorem W_rev : W l.rev m.rev = W l m := by
  simp only [W, x_rev, C, Leg.rev_A, bi_mm.neg_neg, R_rev, resolvent_rev]

theorem U_rev : U l.rev m.rev = U l m := by
  simp only [U, resolvent_rev, W_rev, R_rev, tau_rev]

theorem couple_rev : couple l.rev m.rev = couple l m :=
  Prod.ext (U_rev ..) (W_rev ..)

/- scale the polarization -/

def scale (z : ℂ) : Leg := (l.k, l.b, z • l.A)

variable (z t : ℂ)

theorem C_scale : C (scale l z) (scale m t) = (z * t) • C l m := by
  change mm (z • l.A) (t • m.A) + mm (t • m.A) (z • l.A) = _
  rw [bi_mm.both, bi_mm.both, mul_comm t z, ← smul_add]; rfl

theorem R_scale : R (scale l z) (scale m t) = (z * t) • R l m := by
  change step (p l m) (z • l.A) (conn _ (z • l.A)) (t • m.A) (conn _ (t • m.A)) = _
  rw [bi_conn.smul, bi_conn.smul, step_smul_left, step_smul_right, smul_smul]; rfl

theorem tau_scale : tau (scale l z) (scale m t) = z * t * tau l m := by
  change (-(x l m ^ 2) * dot (z • l.A) (t • m.A) / 2) / b l m ^ 2 = _
  rw [bi_dot.both, smul_eq_mul, tau, h]
  karith

theorem resolvent_smul (A : CM 3) : resolvent l m (z • A) = z • resolvent l m A := by
  rw [resolvent, resolvent, bi_gauge.smul, bi_dy.smul]
  kmodule ℂ

theorem W_scale : W (scale l z) (scale m t) = (z * t) • W l m := by
  rw [W, W, R_scale, C_scale, ← resolvent_smul,
    show x (scale l z) (scale m t) = x l m from rfl]
  apply congrArg (resolvent l m)
  kmodule ℂ

theorem U_scale : U (scale l z) (scale m t) = (z * t) • U l m := by
  rw [U, U, W_scale, R_scale, tau_scale, ← resolvent_smul]
  apply congrArg (resolvent l m)
  kmodule ℂ

end

/-! ## Resolvent algebra -/

theorem p_vec (l m : Leg) : p l m = vec (l.k + m.k) := (lin_vec.map_add ..).symm

theorem q_minkSq (l m : Leg) :
    q l m = (minkSq (l.k + m.k) : ℂ) + (l.b + m.b) ^ 2 := by
  rw [q, p_vec, cmink_vec]; rfl

theorem b_ne {l m : Leg} (hlm : Compatible l m) : b l m ≠ 0 := hlm.radial

theorem q_ne {l m : Leg} (hlm : Compatible l m) : q l m ≠ 0 := by
  rw [q_minkSq]; exact hlm.mass

theorem gauge_dy (v w : CV 3) : gauge v (dy v w) = cmink v v • w := by
  unfold gauge
  tensor3 [ceta3_transpose]

theorem gauge_metric (v : CV 3) : gauge v ceta3 = (-1 / 2 : ℂ) • v := by
  unfold gauge
  tensor3 [ceta3_mul_self]

theorem tr_metric : tr ceta3 = 3 := by tensor3 [ceta3_mul_self]

theorem tr_dy (v w : CV 3) : tr (dy v w) = 2 * cmink v w := by tensor3 [ceta3_transpose]

/-- Linear tangential Ricci symbol. -/
theorem div_conn (v : CV 3) (A : CM 3) :
    div v (conn v A) =
      (1 / 2 : ℂ) • (cmink v v • A - dy v (gauge v A)) := by
  unfold gauge
  tensor3 [ceta3_transpose]

section

variable {l m : Leg} (hlm : Compatible l m)
include hlm

theorem clear_resolvent (A : CM 3) : b l m ^ 2 • q l m • resolvent l m A =
    b l m ^ 2 • A + dy (p l m) (gauge (p l m) A) := by
  rw [smul_smul, mul_comm, resolvent, smul_inv_smul₀]
  exact mul_ne_zero (q_ne hlm) (pow_ne_zero _ (b_ne hlm))

theorem gauge_resolvent (A : CM 3) :
    b l m ^ 2 • gauge (p l m) (resolvent l m A) = gauge (p l m) A := by
  apply smul_right_injective _ (q_ne hlm)
  dsimp only
  rw [smul_comm, ← bi_gauge.smul, ← bi_gauge.smul, clear_resolvent hlm,
    bi_gauge.add, bi_gauge.smul, gauge_dy, q]
  kmodule ℂ

theorem eq_resolvent (A : CM 3) :
    q l m • resolvent l m A = A + dy (p l m) (gauge (p l m) (resolvent l m A)) := by
  apply smul_right_injective _ (pow_ne_zero 2 (b_ne hlm))
  dsimp only
  rw [clear_resolvent hlm, smul_add, ← bi_dy.smul, gauge_resolvent hlm]

theorem eq_W : q l m • W l m =
    (-2 * x l m) • R l m + x l m ^ 2 • C l m + dy (p l m) (gauge (p l m) (W l m)) :=
  eq_resolvent hlm _

theorem eq_U : q l m • U l m =
    (2 : ℂ) • (W l m - R l m - tau l m • ceta3) + dy (p l m) (gauge (p l m) (U l m)) :=
  eq_resolvent hlm _

theorem eq_tau : b l m ^ 2 * tau l m = -(x l m ^ 2) * h l m / 2 := by
  rw [tau, mul_div_cancel₀ _ (pow_ne_zero _ (b_ne hlm))]

end

/-! ## Mixed tangential Ricci at a pair -/

section

variable (l m : Leg)

theorem h_comm : h l m = h m l := dot_comm ..
theorem α_comm : α l m = α m l := cmink_comm ..
theorem C_comm : C l m = C m l := add_comm ..

def a := ap l.A (k m)
def P := ap m.A (a l m) - (h l m / 2) • k m

end

section

variable {l : Leg} (hl : GoodLeg l)
include hl

theorem transverse : ap l.A (k l) = 0 := hl.tt.trans

theorem null : cmink (k l) (k l) = -(l.b ^ 2) := by
  rw [k, cmink_vec]
  exact eq_neg_of_add_eq_zero_left hl.null

theorem gauge_zero : gauge (k l) l.A = 0 := by
  rw [gauge, transverse hl, hl.tt.tf, zero_div, zero_smul, sub_zero]

theorem div_c : div (k l) (c l) = (-(l.b ^ 2) / 2) • l.A := by
  rw [c, div_conn, null hl, gauge_zero hl, bi_dy.zero]
  kmodule ℂ

theorem tr_c (i) : tr (c l i) = 0 := by
  unfold c
  tensor3 [ceta3_transpose, hl.tt.tf]

end

section

variable {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
include hl hm

theorem q_pair : q l m = 2 * (α l m + x l m) := by
  simp only [q, p, α, x, b, bi_cmink.add, bi_cmink.add_left, cmink_comm (k m) (k l),
    null hl, null hm]
  karith

omit hm in
theorem dot_c (m : Leg) (i) : dot (c m i) l.A = k m i * h l m / 2 := by
  unfold c h
  tensor3 [ceta3_transpose, hl.tt.symm.eq]

omit hm in
theorem div_cross (m : Leg) :
    (2 : ℂ) • div (p l m) (cross (c m) l.A) =
      h l m • vecMulVec (k m) (p l m) - dy (k m) (ap m.A (a l m)) +
      cmink (k m) (a l m) • m.A := by
  unfold c p h a
  tensor3 [ceta3_transpose, hl.tt.symm.eq, transverse hl]

theorem quad_c :
    (4 : ℂ) • quad (c m) (c l) =
      h l m • vecMulVec (k l) (k m) + (2 : ℂ) • vecMulVec (a l m) (a m l) -
      (2 * α l m) • mm l.A m.A := by
  unfold c h a α
  tensor3 [ceta3_transpose, hl.tt.symm.eq, hm.tt.symm.eq, hm.tt.tf]

theorem expand_R :
    (2 : ℂ) • R l m =
      dy (k m) (ap m.A (a l m)) - cmink (k m) (a l m) • m.A +
      dy (k l) (ap l.A (a m l)) - cmink (k l) (a m l) • l.A +
      (h l m / 2) • (dy (k l) (k m) - dy (p l m) (p l m)) +
      dy (a l m) (a m l) - α l m • C l m := by
  rw [R, step, bi_div.add]
  have hd := div_cross hm l
  have hq := quad_c hm hl
  rw [show p m l = p l m from add_comm .., h_comm m l] at hd
  rw [α_comm m l, h_comm m l] at hq
  have he : dy (p l m) (p l m) =
      (2 : ℂ) • (vecMulVec (k l) (p l m) + vecMulVec (k m) (p l m)) := by
    rw [← add_vecMulVec, dy, two_smul]
    rfl
  rw [he, dy.eq_def (k l) (k m), dy.eq_def (a l m), C]
  kmodule ℂ [hd, hq, div_cross hl m, quad_c hl hm]

theorem symm_C : (C l m).IsSymm := by
  simp only [Matrix.IsSymm, C, transpose_add, mm_transpose, hl.tt.symm.eq, hm.tt.symm.eq]
  exact add_comm ..

theorem symm_R : (R l m).IsSymm := by
  apply smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0)
  dsimp only
  rw [← transpose_smul, expand_R hl hm]
  simp only [transpose_add, transpose_sub, transpose_smul, dy_transpose, (symm_C hl hm).eq,
    hl.tt.symm.eq, hm.tt.symm.eq]

omit hl hm in
theorem symm_resolvent {A : CM 3} (hA : A.IsSymm) : (resolvent l m A).IsSymm := by
  simp only [resolvent, Matrix.IsSymm, transpose_add, transpose_smul, dy_transpose, hA.eq]

theorem symm_W : (W l m).IsSymm :=
  symm_resolvent (((symm_R hl hm).smul _).add ((symm_C hl hm).smul _))

theorem symm_U : (U l m).IsSymm :=
  symm_resolvent
    ((((symm_W hl hm).sub (symm_R hl hm)).sub (.smul ceta3_transpose _)).smul _)

omit hl hm in
theorem tr_C (l m : Leg) : tr (C l m) = 2 * h l m := by
  rw [C, tr_add]
  change dot l.A m.A + dot m.A l.A = _
  rw [dot_comm m.A, two_mul]; rfl

omit hm in
theorem ap_p (m : Leg) : ap l.A (p l m) = a l m := by
  rw [p, bi_ap.add, transverse hl, zero_add]; rfl

omit hl hm in
theorem p_comm (l m : Leg) : p l m = p m l := add_comm ..

omit hl hm in
theorem ap_mm (A B : CM 3) (v : CV 3) : ap (mm A B) v = ap A (ap B v) := by
  tensor3 []

omit hm in
theorem k_ap (v : CV 3) : cmink (k l) (ap l.A v) = 0 := by
  tensor3 [ceta3_transpose, hl.tt.symm.eq, transverse hl]

omit hm in
theorem p_ap (m : Leg) (v : CV 3) : cmink (p l m) (ap l.A v) = cmink (a l m) v := by
  rw [← ap_p hl]
  tensor3 [ceta3_transpose, hl.tt.symm.eq]

theorem gauge_C :
    gauge (p l m) (C l m) = P l m + P m l - (h l m / 2) • p l m := by
  unfold gauge; rw [tr_C]
  rw [C, bi_ap.add_left, ap_mm, ap_mm, ap_p hl, p_comm, ap_p hm, p, P, P, h_comm m l]
  kmodule ℂ

theorem tr_R :
    2 * tr (R l m) =
      2 * cmink (a l m) (a m l) - (cmink (p l m) (p l m) + α l m) * h l m := by
  rw [← tr_smul, expand_R hl hm]
  simp only [tr_sub, tr_add, tr_smul, tr_dy, tr_C, hl.tt.tf, hm.tt.tf, k_ap hl, k_ap hm, α]
  karith

omit hl hm in
theorem gauge_dy' (v w z : CV 3) : gauge v (dy w z) =
    cmink v z • w + cmink v w • z - cmink w z • v := by
  unfold gauge
  tensor3 [ceta3_transpose]

omit hm in
theorem p_k (m : Leg) : cmink (p l m) (k l) = α l m - l.b ^ 2 := by
  rw [p, bi_cmink.add_left, null hl, cmink_comm, α]
  karith

omit hm in
theorem p_a (m : Leg) : cmink (p l m) (a l m) = cmink (k m) (a l m) := by
  rw [p, bi_cmink.add_left, a, k_ap hl, zero_add]

omit hm in
theorem gauge_A (m : Leg) : gauge (p l m) l.A = a l m := by
  rw [gauge, ap_p hl, hl.tt.tf, zero_div, zero_smul, sub_zero]

theorem gauge_R :
    (2 : ℂ) • gauge (p l m) (R l m) =
      -(m.b ^ 2) • P l m - l.b ^ 2 • P m l := by
  have hp : cmink (p l m) (p l m) = cmink (p l m) (k l) + cmink (p l m) (k m) :=
    bi_cmink.add ..
  rw [← bi_gauge.smul, expand_R hl hm]
  simp only [bi_gauge.add, bi_gauge.sub, bi_gauge.smul, gauge_dy', k_ap hl, k_ap hm,
    gauge_C hl hm, hp, p_ap hl, p_k hl, p_a hl, gauge_A hl]
  rw [p_comm]
  simp only [p_ap hm, p_k hm, p_a hm, gauge_A hm, cmink_comm (a m l) (a l m)]
  rw [P, P, p, h_comm m l, α_comm m l, α]
  kmodule ℂ

omit hl in
theorem p_P (l : Leg) :
    cmink (p l m) (P l m) =
      cmink (a l m) (a m l) - (α l m - m.b ^ 2) * h l m / 2 := by
  rw [P, p_comm, bi_cmink.sub, bi_cmink.smul, smul_eq_mul, p_ap hm, p_k hm, cmink_comm,
    α_comm m l]
  karith

/-! ## Solve the trace and longitudinal equations -/

variable (hlm : Compatible l m)
include hlm

theorem gauge_W :
    b l m • gauge (p l m) (W l m) =
      x l m • (m.b • P l m + l.b • P m l) + (b l m * tau l m) • p l m := by
  apply smul_right_injective _ (b_ne hlm)
  dsimp only
  rw [smul_smul, ← pow_two, W, gauge_resolvent hlm, bi_gauge.add, bi_gauge.smul, bi_gauge.smul,
    gauge_C hl hm, smul_add (b l m), smul_smul (b l m) (b l m * tau l m), ← mul_assoc,
    ← pow_two, eq_tau hlm, x, b]
  kmodule ℂ [gauge_R hl hm * (l.b * m.b)]

theorem gauge_U :
    b l m ^ 2 • gauge (p l m) (U l m) =
      (2 : ℂ) • gauge (p l m) (W l m) + m.b ^ 2 • P l m + l.b ^ 2 • P m l +
        tau l m • p l m := by
  rw [U, gauge_resolvent hlm, bi_gauge.smul, bi_gauge.sub, bi_gauge.sub, bi_gauge.smul,
    gauge_metric]
  kmodule ℂ [gauge_R hl hm]

theorem p_gauge_W : cmink (p l m) (gauge (p l m) (W l m)) =
    x l m * (cmink (a l m) (a m l) - (α l m - b l m ^ 2 + 3 * x l m) * h l m / 2) +
      tau l m * cmink (p l m) (p l m) := by
  apply mul_left_cancel₀ (b_ne hlm)
  rw [← smul_eq_mul, ← bi_cmink.smul, gauge_W hl hm hlm]
  simp only [bi_cmink.add, bi_cmink.smul, smul_eq_mul, p_P hm]
  rw [p_comm, p_P hl, cmink_comm (a m l) (a l m), α_comm m l, h_comm m l, b, x]
  karith

theorem tr_W : tr (W l m) = 2 * tau l m + x l m * h l m := by
  apply mul_left_cancel₀ (q_ne hlm)
  rw [← tr_smul, eq_W hlm]
  simp only [tr_add, tr_smul, tr_C, tr_dy, p_gauge_W hl hm hlm]
  unfold q
  karith [tr_R hl hm * x l m, eq_tau hlm]

theorem tr_U : b l m ^ 2 * tr (U l m) = 6 * tau l m + b l m ^ 2 * h l m := by
  apply mul_left_cancel₀ (q_ne hlm)
  rw [mul_left_comm, ← tr_smul (U l m), eq_U hlm]
  simp only [tr_add, tr_sub, tr_smul, tr_dy, tr_metric, tr_W hl hm hlm]
  have hu := congrArg (cmink (p l m)) (gauge_U hl hm hlm)
  simp only [bi_cmink.add, bi_cmink.smul, smul_eq_mul, p_P hm,
    p_gauge_W hl hm hlm] at hu
  rw [p_comm, p_P hl, cmink_comm (a m l), α_comm m l, h_comm m l, p_comm] at hu
  have ht := eq_tau hlm
  have hr := tr_R hl hm
  unfold q
  simp only [x, b] at hu ht ⊢
  karith [hu, ht, hr * (l.b + m.b) ^ 2]

end

/-! ## Verification at one and two legs

After factoring off the mode, use z = i r as variable. In radial gauge,
write G for the tangential metric, H for its derivative divided by r,
L = η G⁻¹ H (literal matrix product) and T = tr L / 2. Also J = H − r H′.
In particular at the empty slot G is the flat metric and the other
quantities vanish.

* Tangential equation: Ric(G) + J/2 + r²(HL − T H)/2 + T G, with
  η implicit again in HL.
* Mixed constraint: div L − 2 grad T (indices as for the shape
  operator ηL).
* Radial: −r T′ − r² tr(L²)/4.

Here we collect and verify the algebraic identities for each nonempty
slot of size ≤ 2. The ingredients at such a slot are

* tangential: `principalPart`, and the `source` from any unordered split;
* mixed (divide by i): `moment`, and the `flux` from any ordered split;
* radial: J not needed, just −r T′ and `dot` between L slots.

The radial differentiations (hence J and −r T′ formulas), and the
geometric derivation of these equations, are to be justified in other files.
-/

@[ext]
structure Slot where
  G : CM 3
  H : CM 3
  L : CM 3
  T : ℂ
  ch : Con

def principalPart (v : CV 3) (a : Slot) (J : CM 3) :=
  div v (conn v a.G) + (1 / 2 : ℂ) • J + a.T • ceta3

def source (z : ℂ) (v : CV 3) (a b : Slot) :=
  step v a.G a.ch b.G b.ch -
  (z ^ 2 / 2) • (mm a.H b.L + mm b.H a.L - a.T • b.H - b.T • a.H) +
  a.T • b.G + b.T • a.G

def moment (v : CV 3) (a : Slot) :=
  ap a.Lᵀ v - (2 * a.T) • v

def flux (d : Con) (A : CM 3) :=
  ap Aᵀ (fun i ↦ tr (d i)) - fun i ↦ dot (d i) Aᵀ

def f (w z : ℂ) := 1 - w * z

section

variable (l m : Leg) (z : ℂ)

def Gsingle := f l.b z • l.A
def Hsingle := l.b ^ 2 • l.A
def chSingle := f l.b z • c l
def Jsingle := l.b ^ 2 • Gsingle l z

def single : Slot :=
  ⟨Gsingle l z, Hsingle l, Hsingle l, 0, chSingle l z⟩

def H₀ := b l m ^ 2 • U l m - (2 : ℂ) • W l m
def H₁ := (-b l m) • W l m

def Gpair := f (b l m) z • U l m + z ^ 2 • W l m
def Hpair := H₀ l m + z • H₁ l m
def Lpair := Hpair l m z - mm (Gsingle l z) (Hsingle m) - mm (Gsingle m z) (Hsingle l)
def Tpair := tau l m * f (b l m) z
def chPair := conn (p l m) (Gpair l m z) -
  cross (chSingle l z) (Gsingle m z) - cross (chSingle m z) (Gsingle l z)
def Jpair := b l m ^ 2 • Gpair l m z - (2 * f (b l m) z) • W l m

def pair : Slot :=
  ⟨Gpair l m z, Hpair l m z, Lpair l m z, Tpair l m z, chPair l m z⟩

theorem conn_single : conn (k l) (Gsingle l z) = chSingle l z := bi_conn.smul ..

theorem f_pair : f l.b z * f m.b z = f (b l m) z + x l m * z ^ 2 := by
  unfold f b x
  karith

theorem source_pair : source z (p l m) (single l z) (single m z) =
    f (b l m) z • R l m +
    z ^ 2 • (x l m • R l m - (x l m ^ 2 / 2) • C l m) := by
  simp only [source, single, Gsingle, chSingle, Hsingle, step_smul_left, step_smul_right,
    bi_mm.both, R, C]
  have hf := f_pair l m z
  unfold x at hf ⊢
  kmodule ℂ [hf * step (p l m) l.A (c l) m.A (c m)]

end

section

variable {l : Leg} (hl : GoodLeg l) (z : ℂ)
include hl

theorem tr_single : tr (Hsingle l) = 0 := by rw [Hsingle, tr_smul, hl.tt.tf, mul_zero]

theorem tangential_single : principalPart (k l) (single l z) (Jsingle l z) = 0 := by
  simp only [principalPart, single, conn_single, chSingle, bi_div.smul, div_c hl]
  rw [Jsingle, Gsingle]
  kmodule ℂ

theorem moment_single : moment (k l) (single l z) = 0 := by
  simp only [moment, single, Hsingle, transpose_smul, hl.tt.symm.eq, bi_ap.smul_left,
    transverse hl, smul_zero, mul_zero, zero_smul, sub_self]

end

section

variable {l m : Leg} (hlm : Compatible l m) (z : ℂ)
include hlm

theorem tangential_pair :
    principalPart (p l m) (pair l m z) (Jpair l m z) +
    source z (p l m) (single l z) (single m z) = 0 := by
  simp only [source_pair, principalPart, pair, Jpair, Gpair, Tpair, div_conn,
    bi_gauge.add, bi_gauge.smul, bi_dy.add, bi_dy.smul]
  have ew := eq_W hlm
  have eu := eq_U hlm
  unfold q at ew eu
  kmodule ℂ [ew * z ^ 2, eu * f (b l m) z]

theorem radial_pair :
    z ^ 2 * b l m ^ 2 * tau l m +
    z ^ 2 / 4 * (dot (Hsingle l) (Hsingle m) + dot (Hsingle m) (Hsingle l)) = 0 := by
  rw [dot_comm (Hsingle m), Hsingle, Hsingle, smul_dot, dot_smul, mul_assoc, eq_tau hlm, x, h]
  karith

end

section

variable {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
include hl hm

theorem flux_single (z : ℂ) : flux (chSingle l z) (Hsingle m) =
    -(m.b ^ 2 * f l.b z * h l m / 2) • k l := by
  rw [flux, Hsingle, transpose_smul, hm.tt.symm.eq, chSingle]
  have he : (fun i ↦ tr ((f l.b z • c l) i)) = (0 : CV 3) := by
    funext i; rw [Pi.smul_apply, tr_smul, tr_c hl, mul_zero]; rfl
  rw [he, bi_ap.zero, zero_sub]
  funext i
  rw [Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_dot, dot_smul, dot_c hm,
    h_comm m l]
  karith

theorem symm_Hpair (z : ℂ) : (Hpair l m z).IsSymm :=
  (((symm_U hl hm).smul _).sub ((symm_W hl hm).smul _)).add
    (((symm_W hl hm).smul _).smul _)

variable (hlm : Compatible l m) (z : ℂ)
include hlm

theorem tr_Hpair : tr (Hpair l m z) =
    2 * Tpair l m z + (m.b ^ 2 * f l.b z + l.b ^ 2 * f m.b z) * h l m := by
  simp only [Hpair, H₀, H₁, tr_add, tr_sub, tr_smul, tr_W hl hm hlm, tr_U hl hm hlm]
  unfold Tpair f b x
  karith

theorem tr_pair : tr (Lpair l m z) = 2 * Tpair l m z := by
  have h₁ : tr (mm l.A m.A) = h l m := rfl
  have h₂ : tr (mm m.A l.A) = h l m := h_comm ..
  simp only [Lpair, Gsingle, Hsingle, bi_mm.both, tr_sub, tr_smul, h₁, h₂,
    tr_Hpair hl hm hlm]
  karith

theorem gauge_Hpair : gauge (p l m) (Hpair l m z) =
    (m.b ^ 2 * f l.b z) • P l m + (l.b ^ 2 * f m.b z) • P m l +
    Tpair l m z • p l m := by
  simp only [Hpair, H₀, H₁, bi_gauge.add, bi_gauge.sub, bi_gauge.smul, gauge_U hl hm hlm]
  have ew := gauge_W hl hm hlm
  unfold Tpair f
  unfold x at ew
  kmodule ℂ [ew * z]

theorem moment_pair :
    moment (p l m) (pair l m z) + flux (chSingle l z) (Hsingle m) +
    flux (chSingle m z) (Hsingle l) = 0 := by
  have e := gauge_Hpair hl hm hlm z
  rw [gauge, P, P, tr_Hpair hl hm hlm, h_comm m l] at e
  rw [flux_single hl hm, flux_single hm hl, h_comm m l]
  have am : ap m.A (p l m) = a m l := by rw [p_comm, ap_p hm]
  simp only [moment, pair, Lpair, Gsingle, Hsingle, bi_mm.both, transpose_sub,
    transpose_smul, mm_transpose, hl.tt.symm.eq, hm.tt.symm.eq, (symm_Hpair hl hm z).eq,
    bi_ap.sub_left, bi_ap.smul_left, ap_mm, ap_p hl, am]
  unfold p at e ⊢
  kmodule ℂ [e]

end

/-! ## Null contraction of the wall value

The null test `vecMulVec v v` transverse to the sum tangential
momentum kills trace and longitudinal terms. Adding up the two
branches (radial sheets) in one slot eliminates a second-order mass
denominator in favor of a common denominator. When both polarizations
are squares as for our planes, the numerator is a perfect square.
Finally for two physical spinors with common real column and for
our particular null test, this square is the common denominator.
These cancellations give a constant wall contraction.
-/

namespace Wall

def sqv (v : CV 3) := vecMulVec v v

theorem dot_dy (v w z : CV 3) :
    dot (sqv v) (dy w z) = 2 * cmink v w * cmink v z := by
  unfold sqv; tensor3 [ceta3_transpose]

theorem branch {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
    (hlm : Compatible l m) {v : CV 3} (hv : cmink v v = 0) (hp : cmink v (p l m) = 0) :
    (α l m + x l m) ^ 2 * dot (sqv v) (U l m) =
    -(α l m + 2 * x l m) * dot (sqv v) (R l m) + x l m ^ 2 / 2 * dot (sqv v) (C l m) := by
  have ht : dot (sqv v) ceta3 = 0 := by rw [dot_eta, sqv, tr_outer, hv]
  have hu := congrArg (dot (sqv v)) (eq_U hlm)
  have hw := congrArg (dot (sqv v)) (eq_W hlm)
  simp only [dot_smul, dot_add, dot_sub, dot_dy, ht, hp, q_pair hl hm] at hw hu
  karith [hw, hu * (α l m + x l m)]

def D (l m : Leg) := α l m ^ 2 - x l m ^ 2

section

variable {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
    (hm' : GoodLeg m.rev) (hlm : Compatible l m) (hlm' : Compatible l m.rev)
include hl hm hm' hlm hlm'

theorem D_ne : D l m ≠ 0 := by
  have he : q l m * q l m.rev = 4 * D l m := by
    rw [q_pair hl hm, q_pair hl hm', show α l m.rev = α l m from rfl, D, x, x, Leg.rev_b]
    karith
  exact right_ne_zero_of_mul (he ▸ mul_ne_zero (q_ne hlm) (q_ne hlm'))

variable {v : CV 3} (hv : cmink v v = 0) (hp : cmink v (p l m) = 0)
include hv hp

theorem branch_sum :
    D l m ^ 2 * dot (sqv v) (U l m + U l m.rev) =
    -2 * x l m ^ 3 * dot (sqv v) ((2 : ℂ) • R l m + α l m • C l m) := by
  have hb := branch hl hm hlm hv hp
  have hr := branch hl hm' hlm' hv hp
  have hc : C l m.rev = -C l m := by
    rw [C, C, Leg.rev_A, bi_mm.neg, bi_mm.neg_left, neg_add]
  have he : R l m.rev = -R l m := by
    rw [R, R, Leg.rev_A, c_rev, step_neg_right]
    rfl
  rw [hc, he, dot_neg, dot_neg, show α l m.rev = α l m from rfl,
    show x l m.rev = -x l m from mul_neg ..] at hr
  simp only [D, dot_add, dot_smul]
  karith [hb * (α l m - x l m) ^ 2, hr * (α l m + x l m) ^ 2]

end

theorem ap_sqv (v w : CV 3) : ap (sqv v) w = cmink w v • v := by
  unfold sqv; tensor3 [ceta3_transpose]

theorem dot_sqv (v w : CV 3) : dot (sqv v) (sqv w) = cmink v w ^ 2 := by
  unfold sqv; tensor3 [ceta3_transpose]

def cubic (k l v z w : CV 3) :=
  cmink l z * cmink v w - cmink k w * cmink v z + cmink v k * cmink z w

theorem square {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
    {v : CV 3} (hp : cmink v (p l m) = 0) {z w : CV 3} {a₁ a₂ : ℂ}
    (hz : l.A = a₁ • sqv z) (hw : m.A = a₂ • sqv w) :
    dot (sqv v) ((2 : ℂ) • R l m + α l m • C l m) =
      -(a₁ * a₂ * cubic (k l) (k m) v z w ^ 2) := by
  have he : cmink v (k m) = -cmink v (k l) := by
    rw [p, bi_cmink.add] at hp; karith [hp]
  rw [expand_R hl hm, sub_add_cancel]
  simp only [dot_add, dot_sub, dot_smul, dot_dy, h, a, he, hp]
  simp only [hz, hw, bi_ap.smul_left, bi_ap.smul, bi_cmink.smul, smul_eq_mul, dot_smul,
    smul_dot, dot_sqv, ap_sqv, cmink_comm w z, cubic]
  karith

theorem half_sum {l m : Leg} (hl : GoodLeg l) (hm : GoodLeg m)
    (hm' : GoodLeg m.rev) (hlm : Compatible l m) (hlm' : Compatible l m.rev)
    {v : CV 3} (hv : cmink v v = 0) (hp : cmink v (p l m) = 0) {z w : CV 3}
    (hz : l.A = (l.b ^ 3)⁻¹ • sqv z) (hw : m.A = (m.b ^ 3)⁻¹ • sqv w)
    (hx : x l m ≠ 0) (hc : cubic (k l) (k m) v z w = -D l m) :
    dot (sqv v) (U l m + U l m.rev) = 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (D_ne hl hm hm' hlm hlm'))
  rw [branch_sum hl hm hm' hlm hlm' hv hp, square hl hm hp hz hw, ← mul_inv, ← mul_pow,
    ← x, hc]
  karith [mul_inv_cancel₀ (pow_ne_zero 3 hx) * D l m ^ 2]

theorem wall_sum (a b : V 4) :
    wallMatrix couple false true (a, b) =
    (2 : ℂ) • (U (plane false false a) (plane true false b) +
      U (plane false false a) (plane true false b).rev) := by
  have hu (l m : Leg) : U l.rev m = U l m.rev := by
    rw [← U_rev l m.rev, show m.rev.rev = m by simp [Leg.rev, Leg.k, Leg.b, Leg.A]]
  have hr (o t) : plane o true (mirror true t) = (plane o false t).rev := plane_rev o false t
  simp only [wallMatrix, Fintype.sum_prod_type, Fintype.sum_bool, couple, mirror_false, hr]
  rw [U_rev, hu]
  kmodule ℂ

/-- Spin identity behind the perfect-square numerator. For spinors
`s`, `t` giving the two polarizations and cut spinor `d`, take
k = polar(s,t−d), l = −polar(t,s−d) and test against the null
v = −polar(d,d). -/
theorem spin (s t d : CV 2) :
    let K := polar s (t - d)
    let L := -polar t (s - d)
    let v := -polar d d
    cmink v v = 0 ∧ cmink v (K + L) = 0 ∧
    cubic K L v (polar s s) (polar t t) =
      -(cmink K L ^ 2 - cmink K K * cmink L L) := by
  have hb : Bi (wedge (R := ℂ)) := by
    constructor <;> intros <;>
      simp only [wedge, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> karith
  simp only [cubic, bi_cmink.add, bi_cmink.neg, bi_cmink.neg_left, cmink_polar,
    hb.sub, hb.sub_left, wedge_self, wedge_comm d s, wedge_comm d t, wedge_comm t s]
  exact ⟨by karith, by karith, by karith⟩

theorem wall_spin (a b : V 4) (ha : rad a ≠ 0) (hb : rad b ≠ 0)
    (ht : Transverse a b) (s t d : CV 2)
    (hk : vec (tang a) = polar s (t - d)) (hl : vec (tang b) = polar t (s - d))
    (hs : Spin.asSpin a = s) (hu : Spin.asSpin (mirror true b) = t) :
    dot (sqv (-polar d d)) (wallMatrix couple false true (a, b)) = 4 := by
  let l := plane false false a
  let m := plane true false b
  have hm : k m = -polar t (s - d) := by
    change vec (-tang b) = _
    rw [lin_vec.map_neg, hl]
  change k l = _ at hk
  have gl : GoodLeg l := goodLeg_plane ..
  have gm : GoodLeg m := goodLeg_plane ..
  have hr : m.rev = plane true true (mirror true b) := (plane_rev true false b).symm
  obtain ⟨hv, hp, hc⟩ := spin s t d
  rw [← hk, ← hm] at hp hc
  rw [null gl, null gm, neg_mul_neg, ← mul_pow] at hc
  rw [wall_sum, dot_smul]
  convert congrArg (fun x : ℂ ↦ 2 * x) (half_sum gl gm ?_ ?_ ?_ hv hp ?_ ?_ ?_ hc) using 1
  · norm_num
  · rw [hr]; exact goodLeg_plane ..
  · exact compatible_plane ht ..
  · rw [hr]; exact compatible_plane (ht.mirror false true) ..
  · rw [← hs]; rfl
  · rw [← hu]; rfl
  · simpa [x, l, m, plane_b] using And.intro ha hb

def cast2 (v : V 2) : CV 2 := fun i ↦ v i

open Complex (I)

theorem cast_polar (v w : V 2) :
    vec (polar v w) = polar (cast2 v) (cast2 w) := by
  apply ext3 <;> simp [vec, polar, cast2]

theorem cast_tang (n b : V 2) : vec (tang (ofCols n b)) =
    polar (cast2 n + I • cast2 b) (cast2 n - I • cast2 b) := by
  rw [tang, reCol_ofCols, imCol_ofCols, lin_vec.map_add, cast_polar, cast_polar,
    (bil_polar.right _).map_sub, add_polar, add_polar,
    smul_polar, smul_polar, polar_smul, polar_smul, polar_comm (cast2 b) (cast2 n)]
  kmodule ℂ [Complex.I_sq * polar (cast2 b) (cast2 b)]

theorem main (n b c : V 2)
    (hx : rad (ofCols n b) ≠ 0) (hy : rad (ofCols n c) ≠ 0)
    (ht : Transverse (ofCols n b) (ofCols n c)) :
    dot (sqv (vec (polar (b - c) (b - c))))
      (wallMatrix couple false true (ofCols n b, ofCols n c)) = 4 := by
  let s := cast2 n + I • cast2 b
  let t := cast2 n - I • cast2 c
  let d := I • (cast2 b - cast2 c)
  have hd : vec (polar (b - c) (b - c)) = -polar d d := by
    have he : cast2 (b - c) = cast2 b - cast2 c := funext fun _ ↦ Complex.ofReal_sub ..
    rw [cast_polar, he]
    unfold d
    rw [smul_polar, polar_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  rw [hd]
  apply wall_spin _ _ hx hy ht s t d
  · rw [cast_tang]; apply congrArg (polar s); unfold t d; kmodule ℂ
  · rw [cast_tang, polar_comm]; apply congrArg (polar t); unfold s d; kmodule ℂ
  · funext i; fin_cases i <;> apply Complex.ext <;> simp [Spin.asSpin, ofCols, s, cast2]
  · funext i; fin_cases i <;> apply Complex.ext <;>
      simp [Spin.asSpin, mirror_true, Spin.flip, ofCols, t, cast2]

end Wall

/-!
# Cubic source and density coefficients

Continuing the plane-wave calculation for `AlgAPI`. At third mixed order
the source is a sum over splits, or channels. For a split into a pair
and a singleton, we collect its monomial coefficients in z = i r. We
also collect the effect of pairing against a test (fourth leg). Finally,
sum the three channels and take the legs with their spinor polarizations
(`plane`); these are our coefficients.

Like the pair calculation, this stays within pure algebra, leaving
the geometric verification to other files. We also prove symmetry
under radial reversal and regularity; in particular we exhibit a
common domain covering both good points and visible canonical points.
-/

/-! ## Splitting source -/

section

variable (l m n : Leg)

def X := cross (c l) m.A + cross (c m) l.A

def chU := conn (p l m) (U l m) - X l m
def chW := conn (p l m) (W l m) - x l m • X l m

def mix := m.b ^ 2 • mm l.A m.A

def L₀ := H₀ l m - mix l m - mix m l
def L₁ := H₁ l m + l.b • mix l m + m.b • mix m l
def T₁ := -(b l m * tau l m)

def A := step (p l m + k n) (U l m) (chU l m) n.A (c n) + tau l m • n.A
def B := step (p l m + k n) (W l m) (chW l m) n.A (c n)

def kinetic (h j : CM 3) (t : ℂ) (o : Leg) :=
  (o.b ^ 2 / 2) • (mm h o.A + mm o.A j - t • o.A)

def Y₀ := kinetic (H₀ l m) (L₀ l m) (tau l m) n
def Y₁ := kinetic (H₁ l m) (L₁ l m) (T₁ l m) n

def A₁ := (-(b l m + n.b)) • A l m n
def A₂ := (b l m * n.b) • A l m n + B l m n - Y₀ l m n
def A₃ := (-n.b) • B l m n - Y₁ l m n

variable (z : ℂ)

theorem chPair_eq : chPair l m z =
    f (b l m) z • chU l m + z ^ 2 • chW l m := by
  simp only [chPair, Gpair, bi_conn.add, bi_conn.smul, chSingle, Gsingle, bi_cross.both]
  rw [mul_comm (f m.b z), f_pair, chU, chW, X]
  kmodule ℂ

theorem Lpair_eq : Lpair l m z = L₀ l m + z • L₁ l m := by
  simp only [Lpair, L₀, L₁, mix, Hpair, Gsingle, Hsingle, bi_mm.both, f]
  kmodule ℂ

theorem Tpair_eq : Tpair l m z = tau l m + z * T₁ l m := by
  unfold Tpair T₁ f
  karith

theorem kinetic_eq : kinetic (Hpair l m z) (Lpair l m z) (Tpair l m z) n =
    Y₀ l m n + z • Y₁ l m n := by
  simp only [Hpair, Lpair_eq, Tpair_eq, Y₀, Y₁, kinetic, bi_mm.add_left, bi_mm.smul_left,
    bi_mm.add, bi_mm.smul]
  kmodule ℂ

theorem source_eq :
    source z (p l m + k n) (pair l m z) (single n z) =
      (f (b l m) z * f n.b z) • A l m n + (z ^ 2 * f n.b z) • B l m n -
        z ^ 2 • kinetic (Hpair l m z) (Lpair l m z) (Tpair l m z) n := by
  simp only [source, pair, single, Hsingle, Gsingle, Gpair, chPair_eq, chSingle, Tpair,
    step_smul_right, step_add_left, step_smul_left, bi_mm.smul, bi_mm.smul_left,
    A, B, kinetic, zero_smul]
  kmodule ℂ

theorem source_poly :
    source z (p l m + k n) (pair l m z) (single n z) =
      A l m n + z • A₁ l m n + z ^ 2 • A₂ l m n + z ^ 3 • A₃ l m n := by
  rw [source_eq, kinetic_eq]
  unfold A₁ A₂ A₃ f
  kmodule ℂ

end

/-! ## Coefficients -/

section

variable (l m n t : Leg)

/-- Coefficient with test leg included, from one pair channel. -/
def part : ℕ → ℂ
  | 0 => -dot t.A (A l m n)
  | 1 => -dot t.A (A₁ l m n - t.b • A l m n)
  | 2 => -dot t.A (A₂ l m n - t.b • A₁ l m n)
  | 3 => -dot t.A (A₃ l m n - t.b • A₂ l m n)
  | 4 => t.b * dot t.A (A₃ l m n)
  | _ => 0

def weight (j : ℕ) := part l m n t j + part m n l t j + part l n m t j

def totalSource (z : ℂ) :=
  let v := p l m + k n
  source z v (pair l m z) (single n z) +
  source z v (pair m n z) (single l z) +
  source z v (pair l n z) (single m z)

theorem sum_part (z : ℂ) :
    ∑ j ∈ Finset.range 5, z ^ j * part l m n t j =
    -dot (Gsingle t z) (source z (p l m + k n) (pair l m z) (single n z)) := by
  rw [source_poly, Gsingle, smul_dot]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, part, dot_add, dot_sub, dot_smul, f]
  karith

theorem sum_weight (z : ℂ) :
    ∑ j ∈ Finset.range 5, z ^ j * weight l m n t j =
    -dot (Gsingle t z) (totalSource l m n z) := by
  have hp : p m n + k l = p l m + k n := by unfold p; kmodule ℂ
  have hp' : p l n + k m = p l m + k n := by unfold p; kmodule ℂ
  simp only [weight, mul_add, Finset.sum_add_distrib, sum_part, hp, hp',
    totalSource, dot_add, neg_add]

theorem part_one :
    part l m n t 1 = -(l.b + m.b + n.b + t.b) * part l m n t 0 := by
  rw [part, part, A₁, dot_sub, dot_smul, dot_smul, b]
  karith

theorem weight_one :
    weight l m n t 1 = -(l.b + m.b + n.b + t.b) * weight l m n t 0 := by
  simp only [weight, part_one]
  karith

end

def weights (j : ℕ) (e : Branch) (a : Quad) :=
  weight (plane false e.1.1 a.1.1) (plane false e.1.2 a.1.2)
    (plane true e.2.1 a.2.1) (plane true e.2.2 a.2.2) j

theorem weights_one (e : Branch) (a : Quad) :
    weights 1 e a = -(radial a : ℂ) * weights 0 e a := by
  simp only [weights, weight_one, plane_b, radial, depth, negate_true, negate_false]
  push_cast
  karith

/-! ## Reversal -/

section

variable (l m n t : Leg)

theorem X_rev : X l.rev m.rev = X l m := by
  simp only [X, c_rev, Leg.rev_A, bi_cross.neg_neg]

theorem chU_rev : chU l.rev m.rev = chU l m := by
  simp only [chU, p_rev, U_rev, X_rev]

theorem chW_rev : chW l.rev m.rev = chW l m := by
  simp only [chW, p_rev, W_rev, x_rev, X_rev]

theorem A_rev : A l.rev m.rev n.rev = -A l m n := by
  simp only [A, p_rev, k_rev, U_rev, chU_rev, Leg.rev_A, c_rev, step_neg_right, tau_rev,
    smul_neg, neg_add]

theorem B_rev : B l.rev m.rev n.rev = -B l m n := by
  simp only [B, p_rev, k_rev, W_rev, chW_rev, Leg.rev_A, c_rev, step_neg_right]

theorem H₀_rev : H₀ l.rev m.rev = H₀ l m := by
  simp only [H₀, b_rev, neg_sq, U_rev, W_rev]

theorem H₁_rev : H₁ l.rev m.rev = -H₁ l m := by
  simp only [H₁, b_rev, W_rev, neg_smul]

theorem mix_rev : mix l.rev m.rev = mix l m := by
  simp only [mix, Leg.rev_b, neg_sq, Leg.rev_A, bi_mm.neg_neg]

theorem L₀_rev : L₀ l.rev m.rev = L₀ l m := by
  simp only [L₀, H₀_rev, mix_rev]

theorem L₁_rev : L₁ l.rev m.rev = -L₁ l m := by
  simp only [L₁, H₁_rev, Leg.rev_b, mix_rev, neg_smul, neg_add]

theorem T₁_rev : T₁ l.rev m.rev = -T₁ l m := by
  simp only [T₁, b_rev, tau_rev, neg_mul]

theorem Y₀_rev : Y₀ l.rev m.rev n.rev = -Y₀ l m n := by
  simp only [Y₀, kinetic, H₀_rev, L₀_rev, tau_rev, Leg.rev_A, Leg.rev_b, neg_sq,
    bi_mm.neg, bi_mm.neg_left]
  kmodule ℂ

theorem Y₁_rev : Y₁ l.rev m.rev n.rev = Y₁ l m n := by
  simp only [Y₁, kinetic, H₁_rev, L₁_rev, T₁_rev, Leg.rev_A, Leg.rev_b, neg_sq,
    bi_mm.neg_neg, neg_smul_neg]

theorem A₁_rev : A₁ l.rev m.rev n.rev = A₁ l m n := by
  simp only [A₁, b_rev, Leg.rev_b, A_rev]; kmodule ℂ

theorem A₂_rev : A₂ l.rev m.rev n.rev = -A₂ l m n := by
  simp only [A₂, b_rev, Leg.rev_b, A_rev, B_rev, Y₀_rev]; kmodule ℂ

theorem A₃_rev : A₃ l.rev m.rev n.rev = A₃ l m n := by
  simp only [A₃, Leg.rev_b, B_rev, Y₁_rev]; kmodule ℂ

theorem part_rev (j : ℕ) :
    part l.rev m.rev n.rev t.rev j = (-1) ^ j * part l m n t j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [part, A_rev, A₁_rev, A₂_rev, A₃_rev, Leg.rev_A, Leg.rev_b,
      neg_dot, dot_sub, dot_smul, dot_neg]
    karith

theorem weight_rev (j : ℕ) :
    weight l.rev m.rev n.rev t.rev j = (-1) ^ j * weight l m n t j := by
  simp only [weight, part_rev, mul_add]

end

theorem parity (j : ℕ) (e : Branch) (a : Quad) :
    weights j (branchCompl e) (quadFlips (branchCompl e) a) =
      (-1) ^ j * weights j e (quadFlips e a) := by
  have hp (o i : Bool) (x : V 4) :
      plane o (!i) (mirror (!i) x) = (plane o i (mirror i x)).rev := by
    rw [← plane_rev, ← mirror_xor, show (true ^^ i) = !i by cases i <;> rfl]
  simp only [weights, branchCompl, signsCompl, quadFlips, flips, hp, weight_rev]

/-! ## Fractional dependence on legs -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {l m n t : E → Leg}

theorem frac_A_leg (hl : Fractional s l) : Fractional s (fun i ↦ (l i).A) :=
  hl.lin Leg.lin_A

theorem frac_b_leg (hl : Fractional s l) : Fractional s (fun i ↦ (l i).b) :=
  hl.lin Leg.lin_b

theorem frac_k (hl : Fractional s l) : Fractional s (fun i ↦ k (l i)) :=
  (hl.lin Leg.lin_k).lin lin_vec

theorem frac_c (hl : Fractional s l) : Fractional s (fun i ↦ c (l i)) :=
  (frac_k hl).bil (frac_A_leg hl) bi_conn.bil

theorem frac_step {v : E → CV 3} {a b : E → CM 3} {g h : E → Con}
    (hv : Fractional s v) (ha : Fractional s a) (hg : Fractional s g)
    (hb : Fractional s b) (hh : Fractional s h) :
    Fractional s (fun i ↦ step (v i) (a i) (g i) (b i) (h i)) :=
  ((hg.bil hh bi_quad.bil).add (hh.bil hg bi_quad.bil)).sub
    (hv.bil ((hg.bil hb bi_cross.bil).add (hh.bil ha bi_cross.bil)) bi_div.bil)

variable (hl : Fractional s l) (hm : Fractional s m)
include hl hm

theorem frac_p : Fractional s (fun i ↦ p (l i) (m i)) :=
  (frac_k hl).add (frac_k hm)

theorem frac_b : Fractional s (fun i ↦ b (l i) (m i)) :=
  (frac_b_leg hl).add (frac_b_leg hm)

theorem frac_x : Fractional s (fun i ↦ x (l i) (m i)) :=
  (frac_b_leg hl).mul (frac_b_leg hm)

theorem frac_q : Fractional s (fun i ↦ q (l i) (m i)) :=
  ((frac_p hl hm).bil (frac_p hl hm) bil_cmink).add ((frac_b hl hm).pow 2)

theorem frac_R : Fractional s (fun i ↦ R (l i) (m i)) :=
  frac_step (frac_p hl hm) (frac_A_leg hl) (frac_c hl) (frac_A_leg hm) (frac_c hm)

theorem frac_mm : Fractional s (fun i ↦ mm (l i).A (m i).A) :=
  (frac_A_leg hl).bil (frac_A_leg hm) bi_mm.bil

theorem frac_mix : Fractional s (fun i ↦ mix (l i) (m i)) :=
  ((frac_b_leg hm).pow 2).smul (frac_mm hl hm)

theorem frac_X : Fractional s (fun i ↦ X (l i) (m i)) :=
  ((frac_c hl).bil (frac_A_leg hm) bi_cross.bil).add
    ((frac_c hm).bil (frac_A_leg hl) bi_cross.bil)

variable (hlm : ∀ i ∈ s, Compatible (l i) (m i))
include hlm

theorem frac_resolvent {a : E → CM 3} (ha : Fractional s a) :
    Fractional s (fun i ↦ resolvent (l i) (m i) (a i)) := by
  have hb := (frac_b hl hm).pow 2
  have hd := ((frac_q hl hm).mul hb).cinv (fun i hi ↦
    mul_ne_zero (q_ne (hlm i hi)) (pow_ne_zero _ (b_ne (hlm i hi))))
  have hp := frac_p hl hm
  exact hd.smul ((hb.smul ha).add (hp.bil (hp.bil ha bi_gauge.bil) bi_dy.bil))

omit hl hm hlm in
theorem frac_half {a : E → ℂ} (ha : Fractional s a) : Fractional s (fun i ↦ a i / 2) :=
  ha.cdiv (.const 2) (fun _ _ ↦ two_ne_zero)

theorem frac_tau : Fractional s (fun i ↦ tau (l i) (m i)) :=
  (frac_half (((frac_x hl hm).pow 2).neg.mul
    ((frac_A_leg hl).bil (frac_A_leg hm) bil_pair))).cdiv
      ((frac_b hl hm).pow 2) (fun i hi ↦ pow_ne_zero _ (b_ne (hlm i hi)))

theorem frac_W : Fractional s (fun i ↦ W (l i) (m i)) := by
  have hx := frac_x hl hm
  have hc := (frac_mm hl hm).add (frac_mm hm hl)
  have hr := ((Fractional.const (-2 : ℂ)).mul hx).smul (frac_R hl hm)
  exact frac_resolvent hl hm hlm (hr.add ((hx.pow 2).smul hc))

theorem frac_U : Fractional s (fun i ↦ U (l i) (m i)) :=
  frac_resolvent hl hm hlm ((Fractional.const (2 : ℂ)).smul
    (((frac_W hl hm hlm).sub (frac_R hl hm)).sub
      ((frac_tau hl hm hlm).smul (.const ceta3))))

theorem frac_H₀ : Fractional s (fun i ↦ H₀ (l i) (m i)) :=
  (((frac_b hl hm).pow 2).smul (frac_U hl hm hlm)).sub
    ((Fractional.const (2 : ℂ)).smul (frac_W hl hm hlm))

theorem frac_H₁ : Fractional s (fun i ↦ H₁ (l i) (m i)) :=
  (frac_b hl hm).neg.smul (frac_W hl hm hlm)

theorem frac_chU : Fractional s (fun i ↦ chU (l i) (m i)) :=
  ((frac_p hl hm).bil (frac_U hl hm hlm) bi_conn.bil).sub (frac_X hl hm)

theorem frac_chW : Fractional s (fun i ↦ chW (l i) (m i)) :=
  ((frac_p hl hm).bil (frac_W hl hm hlm) bi_conn.bil).sub
    ((frac_x hl hm).smul (frac_X hl hm))

variable (hn : Fractional s n)
include hn

omit hl hm hlm in
theorem frac_kinetic {u v : E → CM 3} {w : E → ℂ}
    (hu : Fractional s u) (hv : Fractional s v) (hw : Fractional s w) :
    Fractional s (fun i ↦ kinetic (u i) (v i) (w i) (n i)) := by
  have ha := frac_A_leg hn
  exact (frac_half ((frac_b_leg hn).pow 2)).smul
    (((hu.bil ha bi_mm.bil).add (ha.bil hv bi_mm.bil)).sub (hw.smul ha))

theorem frac_Y₀ : Fractional s (fun i ↦ Y₀ (l i) (m i) (n i)) := by
  have hh := frac_H₀ hl hm hlm
  exact frac_kinetic hn hh ((hh.sub (frac_mix hl hm)).sub (frac_mix hm hl))
    (frac_tau hl hm hlm)

theorem frac_Y₁ : Fractional s (fun i ↦ Y₁ (l i) (m i) (n i)) := by
  have hh := frac_H₁ hl hm hlm
  have hu := (frac_b_leg hl).smul (frac_mix hl hm)
  have hv := (frac_b_leg hm).smul (frac_mix hm hl)
  exact frac_kinetic hn hh ((hh.add hu).add hv)
    ((frac_b hl hm).mul (frac_tau hl hm hlm)).neg

theorem frac_A : Fractional s (fun i ↦ A (l i) (m i) (n i)) :=
  (frac_step ((frac_p hl hm).add (frac_k hn)) (frac_U hl hm hlm) (frac_chU hl hm hlm)
    (frac_A_leg hn) (frac_c hn)).add ((frac_tau hl hm hlm).smul (frac_A_leg hn))

theorem frac_B : Fractional s (fun i ↦ B (l i) (m i) (n i)) :=
  frac_step ((frac_p hl hm).add (frac_k hn)) (frac_W hl hm hlm) (frac_chW hl hm hlm)
    (frac_A_leg hn) (frac_c hn)

theorem frac_A₁ : Fractional s (fun i ↦ A₁ (l i) (m i) (n i)) :=
  ((frac_b hl hm).add (frac_b_leg hn)).neg.smul (frac_A hl hm hlm hn)

theorem frac_A₂ : Fractional s (fun i ↦ A₂ (l i) (m i) (n i)) :=
  ((((frac_b hl hm).mul (frac_b_leg hn)).smul (frac_A hl hm hlm hn)).add
    (frac_B hl hm hlm hn)).sub (frac_Y₀ hl hm hlm hn)

theorem frac_A₃ : Fractional s (fun i ↦ A₃ (l i) (m i) (n i)) :=
  ((frac_b_leg hn).neg.smul (frac_B hl hm hlm hn)).sub (frac_Y₁ hl hm hlm hn)

theorem frac_part (ht : Fractional s t) (j : ℕ) :
    Fractional s (fun i ↦ part (l i) (m i) (n i) (t i) j) := by
  have h := frac_A hl hm hlm hn
  have h₁ := frac_A₁ hl hm hlm hn
  have h₂ := frac_A₂ hl hm hlm hn
  have h₃ := frac_A₃ hl hm hlm hn
  have ha := frac_A_leg ht
  have hb := frac_b_leg ht
  match j with
  | 0 => exact (ha.bil h bil_pair).neg
  | 1 => exact (ha.bil (h₁.sub (hb.smul h)) bil_pair).neg
  | 2 => exact (ha.bil (h₂.sub (hb.smul h₁)) bil_pair).neg
  | 3 => exact (ha.bil (h₃.sub (hb.smul h₂)) bil_pair).neg
  | 4 => exact hb.mul (ha.bil h₃ bil_pair)
  | _ + 5 => exact Fractional.const 0

theorem frac_weight (ht : Fractional s t)
    (hmn : ∀ i ∈ s, Compatible (m i) (n i)) (hln : ∀ i ∈ s, Compatible (l i) (n i))
    (j : ℕ) : Fractional s (fun i ↦ weight (l i) (m i) (n i) (t i) j) :=
  ((frac_part hl hm hlm hn ht j).add (frac_part hm hn hmn hl ht j)).add
    (frac_part hl hn hln hm ht j)

end

theorem nhds_compatible {l m : Leg} (h : Compatible l m) :
    ∀ᶠ x : Leg × Leg in 𝓝 (l, m), Compatible x.1 x.2 := by
  have hu : Fractional Set.univ (fun t : Leg × Leg ↦ t.1) := .of_smooth contDiff_fst
  have hv : Fractional Set.univ (fun t : Leg × Leg ↦ t.2) := .of_smooth contDiff_snd
  filter_upwards [
    ((frac_b hu hv).contDiffAt (x := (l, m)) univ_mem).continuousAt.eventually_ne h.radial,
    ((frac_q hu hv).contDiffAt (x := (l, m)) univ_mem).continuousAt.eventually_ne (q_ne h)]
    with x hb hq
  exact ⟨hb, by rwa [← q_minkSq]⟩

theorem smooth_couple {l m : Leg} (h : Compatible l m) :
    ContDiffAt ℝ ∞ (uncurry couple) (l, m) := by
  apply ContDiffAt.of_le _ le_top
  apply Fractional.contDiffAt _ (nhds_compatible h)
  exact Fractional.prod
    (frac_U (.of_smooth contDiff_fst) (.of_smooth contDiff_snd) (fun _ ht ↦ ht))
    (frac_W (.of_smooth contDiff_fst) (.of_smooth contDiff_snd) (fun _ ht ↦ ht))

/-! ## Common denominator

Doesn't involve polarizations, so global smoothness is straightforward.
-/

def pole (l m : Leg) := q l m * b l m ^ 2

def denom (l m n t : Leg) :=
  pole l m ^ 2 * pole m n ^ 2 * pole l n ^ 2 * (l.b * m.b * n.b * t.b) ^ 3

structure Regular (l m n t : Leg) : Prop where
  first : l.b ≠ 0
  second : m.b ≠ 0
  third : n.b ≠ 0
  fourth : t.b ≠ 0
  lm : Compatible l m
  mn : Compatible m n
  ln : Compatible l n

theorem pole_ne (l m : Leg) : pole l m ≠ 0 ↔ Compatible l m := by
  rw [pole, q_minkSq, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0)]
  exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.mass, h.radial⟩⟩

theorem denom_ne (l m n t : Leg) : denom l m n t ≠ 0 ↔ Regular l m n t := by
  simp only [denom, mul_ne_zero_iff, pow_ne_zero_iff (by decide : 2 ≠ 0),
    pow_ne_zero_iff (by decide : 3 ≠ 0), pole_ne]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, ⟨⟨⟨d, e⟩, f⟩, g⟩⟩ ↦ ⟨d, e, f, g, a, b, c⟩,
    fun ⟨d, e, f, g, a, b, c⟩ ↦ ⟨⟨⟨a, b⟩, c⟩, ⟨⟨⟨d, e⟩, f⟩, g⟩⟩⟩

section

variable (e : Branch) (a : Quad)

def row₁ := plane false e.1.1 a.1.1
def row₂ := plane false e.1.2 a.1.2
def row₃ := plane true e.2.1 a.2.1
def row₄ := plane true e.2.2 a.2.2

end

def bare (o : Bool) (a : V 4) : Leg :=
  (negate o (tang a), (negate o (rad a) : ℝ), 0)

def common (a : Quad) :=
  denom (bare false a.1.1) (bare false a.1.2) (bare true a.2.1) (bare true a.2.2)

def domain : Set Quad := {a | common a ≠ 0}

theorem denom_rows (e : Branch) (a : Quad) :
    denom (row₁ e a) (row₂ e a) (row₃ e a) (row₄ e a) = common a := rfl

theorem domain_iff (e : Branch) (a : Quad) :
    a ∈ domain ↔ Regular (row₁ e a) (row₂ e a) (row₃ e a) (row₄ e a) :=
  by rw [← denom_ne, denom_rows]; rfl

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {l m n t : E → Leg}

theorem frac_pole (hl : Fractional s l) (hm : Fractional s m) :
    Fractional s (fun i ↦ pole (l i) (m i)) :=
  (frac_q hl hm).mul ((frac_b hl hm).pow 2)

theorem frac_denom (hl : Fractional s l) (hm : Fractional s m)
    (hn : Fractional s n) (ht : Fractional s t) :
    Fractional s (fun i ↦ denom (l i) (m i) (n i) (t i)) :=
  ((((frac_pole hl hm).pow 2).mul ((frac_pole hm hn).pow 2)).mul
    ((frac_pole hl hn).pow 2)).mul
      (((((frac_b_leg hl).mul (frac_b_leg hm)).mul (frac_b_leg hn)).mul (frac_b_leg ht)).pow 3)

end

theorem smooth_bare (o : Bool) : ContDiff ℝ ω (bare o) :=
  ((lin_negate o).contDiff.comp qua_tang.contDiff).prodMk
    ((lin_cast.contDiff.comp ((lin_negate o).contDiff.comp qua_rad.contDiff)).prodMk contDiff_const)

theorem smooth_common : ContDiff ℝ ω common := by
  have h : Fractional Set.univ common := frac_denom
    (.of_smooth ((smooth_bare false).comp contDiff_fst.fst))
    (.of_smooth ((smooth_bare false).comp contDiff_fst.snd))
    (.of_smooth ((smooth_bare true).comp contDiff_snd.fst))
    (.of_smooth ((smooth_bare true).comp contDiff_snd.snd))
  exact contDiff_iff_contDiffAt.mpr (fun _ ↦ h.contDiffAt univ_mem)

theorem isOpen_domain : IsOpen domain := isOpen_ne_fun smooth_common.continuous continuous_const

theorem plane_b_ne (o e : Bool) (a : V 4) : (plane o e a).b ≠ 0 ↔ rad a ≠ 0 := by
  rw [plane_b, Complex.ofReal_ne_zero, negate_ne_zero]

theorem regular_good (e : Branch) {a : Quad} (h : Good a) :
    Regular (row₁ e a) (row₂ e a) (row₃ e a) (row₄ e a) where
  first := (plane_b_ne ..).mpr (h.rad_ne 0)
  second := (plane_b_ne ..).mpr (h.rad_ne 1)
  third := (plane_b_ne ..).mpr (h.rad_ne 2)
  fourth := (plane_b_ne ..).mpr (h.rad_ne 3)
  lm := compatible_plane (h.transverse (by decide : (0 : Fin 4) ≠ 1)) ..
  mn := compatible_plane (h.transverse (by decide : (1 : Fin 4) ≠ 2)) ..
  ln := compatible_plane (h.transverse (by decide : (0 : Fin 4) ≠ 2)) ..

theorem good_sub : good ⊆ domain :=
  fun _ ha ↦ (domain_iff default _).mpr (regular_good _ ha)

theorem fractional (j : ℕ) (e : Branch) : Fractional domain (weights j e) := by
  have hr a (ha : a ∈ domain) := (domain_iff e a).mp ha
  have h₁ : Fractional domain (row₁ e) :=
    (fractional_plane ..).comp contDiff_fst.fst (fun {a} ha ↦
      (plane_b_ne ..).mp (hr a ha).first)
  have h₂ : Fractional domain (row₂ e) :=
    (fractional_plane ..).comp contDiff_fst.snd (fun {a} ha ↦
      (plane_b_ne ..).mp (hr a ha).second)
  have h₃ : Fractional domain (row₃ e) :=
    (fractional_plane ..).comp contDiff_snd.fst (fun {a} ha ↦
      (plane_b_ne ..).mp (hr a ha).third)
  have h₄ : Fractional domain (row₄ e) :=
    (fractional_plane ..).comp contDiff_snd.snd (fun {a} ha ↦
      (plane_b_ne ..).mp (hr a ha).fourth)
  exact frac_weight h₁ h₂ (fun a ha ↦ (hr a ha).lm) h₃ h₄
    (fun a ha ↦ (hr a ha).mn) (fun a ha ↦ (hr a ha).ln) j

/-! ## Canonical membership -/

open Can in
theorem compatible_axisCol (o e f : Bool) {u v w z : ℝ}
    (hr : u ^ 2 - v ^ 2 + negate o (w ^ 2 - z ^ 2) ≠ 0)
    (hd : u * z - v * w ≠ 0) :
    Compatible (plane false e (axisCol u v)) (plane o f (axisCol w z)) where
  radial := by
    rwa [plane_b, plane_b, negate_false, ← Complex.ofReal_add, Complex.ofReal_ne_zero,
      rad_axisCol, rad_axisCol]
  mass := by
    rw [plane_k, plane_k, plane_b, plane_b, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    apply ne_of_eq_of_ne _ (show negate o (-4 * (u * z - v * w) ^ 2) ≠ 0 by
      rw [negate_ne_zero]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
    cases o <;>
      simp only [tang_axisCol, rad_axisCol, minkSq, mink_def, negate_false, negate_true,
        Pi.add_apply, Pi.neg_apply, arr3_0, arr3_1, arr3_2] <;> rarith

open Can in
theorem canonical_mem {t : ℝ} (h : Visible t) : canonical t 0 ∈ domain := by
  have ha := aSq_pos t
  have hb := bSq_pos t
  have ht := h.pos
  rw [via_axisCol, domain_iff default]
  unfold row₁ row₂ row₃ row₄
  constructor
  · rw [plane_b_ne, rad_axisCol, Real.sq_sqrt ha.le]
    simpa using ha.ne'
  · rw [plane_b_ne, rad_axisCol, Real.sq_sqrt hb.le]
    simpa using hb.ne'
  · rw [plane_b_ne, rad_axisCol, sq_sub_sq]
    exact mul_ne_zero (by positivity) (fun he ↦ h.ne_half (by rarith [he]))
  · rw [plane_b_ne, rad_axisCol, neg_sq, sq_sub_sq]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr h.ne_two)
  · apply compatible_axisCol
    · rw [negate_false, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
      unfold aSq bSq
      rarith [canR_pos t]
    · rw [zero_mul, sub_zero]; positivity
  · apply compatible_axisCol
    · rw [negate_true, Real.sq_sqrt hb.le]
      unfold bSq canR
      rarith
    · rw [zero_mul, zero_sub, neg_ne_zero]; positivity
  · apply compatible_axisCol
    · rw [negate_true, Real.sq_sqrt ha.le]
      unfold aSq canR
      rarith [sq_pos_of_pos ht]
    · rw [zero_mul, sub_zero]; positivity

/-! ## Criterion for the canonical coefficients

Absorb the distributional lower-jet corrections in `Values` as
a divisibility by the cube of the fault, say B. We reduce to proving
such divisibility for one scalar residual, which has also been cleared
of denominators. The multiplier on the weights side clears
denominators in the required values; `common` clears those in our
weight formulas.

Here and in the canonical verification we use B as a real variable;
the identically named channel coefficient is unrelated.
-/

namespace Check

open Can hiding h

def multiplier (t : ℝ) := 2 * t ^ 4 * canR t ^ 2

def pol (t : ℝ) (e : Branch) : ℝ :=
  if e.1.1 = e.1.2 then
    if e.2 = e.1 then canR t ^ 4 else 0
  else if e.2 = e.1 then 1
  else if e.2 = signsCompl e.1 then t ^ 8 else 0

def turn (e : Branch) : ℝ := if e.1.1 = e.1.2 then 9 else 25

def target (t : ℝ) (e : Branch) (B : ℝ) : ℝ :=
  t ^ 2 * (128 * canR t ^ 2 + B * 24 * canR t) +
  B ^ 2 * (4 * canR t ^ 2 - t ^ 2 * (16 * κ e + 4 * turn e))

def combo (f : ℕ → ℂ) (B : ℝ) := 2 * f 4 - B * f 3 + (B : ℂ) ^ 2 * f 2

def residual (t : ℝ) (e : Branch) (B : ℝ) :=
  let a := canonical t B
  (multiplier t : ℂ) * (common a * combo (fun j ↦ weights j e a) B) -
  common a * pol t e * target t e B

section

variable (e : Branch)

theorem pol_eq (t : ℝ) : pol t e = Can.h t e.1 e.2 * canR t ^ 4 := by
  unfold pol Can.h
  have h := pow_ne_zero 4 (canR_pos t).ne'
  split_ifs <;> simp only [one_mul, zero_mul, div_mul_cancel₀ _ h]

theorem turn_eq : turn e = 4 * shift e ^ 2 := by
  rcases e with ⟨⟨i, j⟩, p⟩
  cases i <;> cases j <;> simp [turn, shift] <;> rarith

variable {t : ℝ} (ht : Visible t)
include ht

theorem s_eq : t ^ 2 * (16 / s2 t) = 4 * canR t ^ 2 := by
  rw [s2, div_div_eq_mul_div, ← mul_div_assoc, div_eq_iff]
  · rarith
  · exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht.pos.ne')

theorem mult_w : multiplier t * w t e = t ^ 2 * pol t e := by
  rw [w, multiplier, pol_eq]
  rarith [s_eq ht * (t ^ 2 * canR t ^ 2 * Can.h t e.1 e.2)]

theorem required_values (B : ℝ) :
    pol t e * target t e B =
      multiplier t * (2 * K2 t e - B * K1 t e + B ^ 2 * K0 t e) := by
  have hs : target t e B = t ^ 2 *
      (128 * canR t ^ 2 + B * 24 * canR t +
       B ^ 2 * (16 / s2 t - 16 * κ e - 16 * shift e ^ 2)) := by
    rw [target, turn_eq]; rarith [s_eq ht * B ^ 2]
  rw [hs, ← mul_assoc, mul_comm _ (t ^ 2), ← mult_w e ht, K2, K1, K0]
  rarith

end

theorem d_cast (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt

theorem of_factor {f g : ℝ → ℂ} {a : ℂ}
    (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), f x = a + x * g x) :
    f 0 = a ∧ deriv f 0 = g 0 ∧ deriv (deriv f) 0 = 2 * deriv g 0 := by
  have hd : ∀ᶠ x in 𝓝 (0 : ℝ), deriv f x = g x + x * deriv g x := by
    filter_upwards [hg.eventually (by simp), eventually_eventually_nhds.mpr he] with x hx h
    have hp := ((d_cast x).mul ((hx.differentiableAt (by simp)).hasDerivAt)).const_add a
    simpa only [one_mul] using (hp.congr_of_eventuallyEq h).deriv
  refine ⟨by simpa using he.self_of_nhds, by simpa using hd.self_of_nhds, ?_⟩
  have hg' := (hg.differentiableAt (by simp)).hasDerivAt
  have hg'' := ((hg.derivWithin (m := ω) le_top).differentiableAt (by simp)).hasDerivAt
  simpa [two_mul] using ((hg'.add ((d_cast 0).mul hg'')).congr_of_eventuallyEq hd).deriv

theorem values_of_cubic {t : ℝ} {e : Branch} {c : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hc : ∀ j, ContDiffAt ℝ ω (c j) 0)
    (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ),
      2 * (c 4 x - K2 t e) - x * (c 3 x - K1 t e) + (x : ℂ) ^ 2 * (c 2 x - K0 t e) =
        (x : ℂ) ^ 3 * g x) :
    Values c t e := by
  let h (x : ℝ) := x * g x + K0 t e - c 2 x
  let f (x : ℝ) := (c 3 x - K1 t e + x * h x) / 2
  have eq : ∀ᶠ x in 𝓝 (0 : ℝ), c 4 x = K2 t e + x * f x := by
    filter_upwards [he] with x hx
    unfold f h
    karith [hx]
  have hh : ContDiffAt ℝ ω h 0 :=
    (((lin_cast.contDiff.contDiffAt.mul hg).add contDiffAt_const).sub (hc 2))
  have hf : ContDiffAt ℝ ω f 0 :=
    (((hc 3).sub contDiffAt_const).add (lin_cast.contDiff.contDiffAt.mul hh)).div_const _
  obtain ⟨h₀, h₁, h₂⟩ := of_factor hf eq
  have df : deriv f 0 = (deriv (c 3) 0 + h 0) / 2 := by
    have dc := ((hc 3).differentiableAt (by simp)).hasDerivAt
    have dh := (hh.differentiableAt (by simp)).hasDerivAt
    simpa only [Complex.ofReal_zero, zero_mul, one_mul, add_zero] using!
      (((dc.sub_const (K1 t e : ℂ)).add ((d_cast 0).mul dh)).div_const 2).deriv
  refine ⟨h₀, ?_, ?_⟩
  · rw [h₁]; unfold f; rw [Complex.ofReal_zero]; karith
  · rw [h₂, df]; unfold h; rw [Complex.ofReal_zero]; karith

theorem criterion {t : ℝ} (ht : Visible t) (e : Branch) {g : ℝ → ℂ}
    (hg : ContDiffAt ℝ ω g 0)
    (he : ∀ᶠ B in 𝓝 (0 : ℝ), residual t e B = (B : ℂ) ^ 3 * g B) :
    Values (fun j B ↦ weights j e (canonical t B)) t e := by
  let d (B : ℝ) := (multiplier t : ℂ) * common (canonical t B)
  have hd : ContDiffAt ℝ ω d 0 :=
    contDiffAt_const.mul (smooth_common.contDiffAt.comp 0 (smooth_canonical t))
  have hm := canonical_mem ht
  have hn : d 0 ≠ 0 := by
    have hp := canR_pos t
    have hp' := ht.pos
    have hmult : multiplier t ≠ 0 := by unfold multiplier; positivity
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hmult) hm
  apply values_of_cubic _ (hg.mul (hd.inv hn))
  · filter_upwards [he, hd.continuousAt.eventually_ne hn] with B hB hdB
    dsimp only [Pi.mul_apply, Pi.inv_apply]
    rw [← div_eq_mul_inv (g B), ← mul_div_assoc, eq_div_iff hdB, ← hB]
    have hv := congrArg Complex.ofReal (required_values e ht B)
    push_cast at hv
    dsimp only [d, residual, combo]
    karith [hv * common (canonical t B)]
  · intro j
    exact ((fractional j e).contDiffAt (isOpen_domain.mem_nhds hm)).comp 0 (smooth_canonical t)

end Check

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Plane.Formula
