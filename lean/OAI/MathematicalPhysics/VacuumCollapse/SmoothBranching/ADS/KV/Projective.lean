module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The lifted projective action

Here we supply `KV.API`.

1. Matrix model of the algebra; adjoint and coadjoint action.
2. `L`: section of the ray cone over the covered cylinder. Linear action plus
   normalization gives a projective action. We lift this action using
   covering-space homotopy lifting; then the lifted action is also smooth.
3. Tangent calculus: `bil_dL`, `tangent_unique`, `dL_ckv`. Apply these to
   the differentiated action to identify velocities, conformality, and
   transport of the infinitesimal generators.
4. Infinitesimal conformality: `lie_comap`, `lie_pullback`, `lie_projective`
   (general local identities), then `isCK_ckv`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open ChargeVec
open scoped _root_.Matrix _root_.ContDiff

section Algebra
open scoped RealArith

def tuple {A} (a b c d e : A) (i : Fin 5) :=
  if i.val == 0 then a else if i.val == 1 then b else if i.val == 2 then c
  else if i.val == 3 then d else e

private def table (x : ChargeVec) : Mat 5 5 :=
  let (a,b,u,v) := x
  Matrix.of (tuple
    (tuple 0 (-a) (u 0) (u 1) (u 2))
    (tuple a 0    (v 0) (v 1) (v 2))
    (tuple (u 0) (v 0) 0      (-b 2) (b 1))
    (tuple (u 1) (v 1) (b 2)  0      (-b 0))
    (tuple (u 2) (v 2) (-b 1) (b 0)  0))

private lemma tuple0 {A} (a b c d e : A) :
    tuple a b c d e 0 = a := rfl
private lemma space0 (v : V 5) :
    space v 0 = v 2 := rfl
private lemma three0 {A} (a b c : A) :
    ![a, b, c] 0 = a := rfl
private lemma tuple1 {A} (a b c d e : A) :
    tuple a b c d e 1 = b := rfl
private lemma space1 (v : V 5) :
    space v 1 = v 3 := rfl
private lemma three1 {A} (a b c : A) :
    ![a, b, c] 1 = b := rfl
private lemma tuple2 {A} (a b c d e : A) :
    tuple a b c d e 2 = c := rfl
private lemma space2 (v : V 5) :
    space v 2 = v 4 := rfl
private lemma three2 {A} (a b c : A) :
    ![a, b, c] 2 = c := rfl
private lemma tuple3 {A} (a b c d e : A) :
    tuple a b c d e 3 = d := rfl
private lemma tuple4 {A} (a b c d e : A) :
    tuple a b c d e 4 = e := rfl

local macro "expose_entries" : tactic =>
  `(tactic| (simp only [Matrix.of_apply, Matrix.col_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      Fin.sum_univ_three, cross_apply, table, bracket, read, theta, tuple0, tuple1,
      tuple2, tuple3, tuple4,
      space0, space1, space2, three0, three1, three2, smul_eq_mul, implies_true,
      and_true, true_and]))
local macro "cells" : tactic => `(tactic| (expose_entries <;> rarith))

private lemma five {P : Fin 5 → Prop} (a : P 0) (b : P 1) (c : P 2)
    (d : P 3) (e : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> assumption

private lemma all_five {P : Fin 5 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h => ⟨h _,h _,h _,h _,h _⟩, fun ⟨a,b,c,d,e⟩ => five a b c d e⟩

private lemma pack5 (a b : ℝ) (v : V 3) :
    tx a (tx b v) = tuple a b (v 0) (v 1) (v 2) := by
  funext i
  fin_cases i <;> rfl

private lemma table_mulVec (x : ChargeVec) (w : V 5) :
    table x *ᵥ w = infAct x w := by
  funext i
  simp only [infAct, pack5]
  revert i
  apply five <;> cells

private lemma gen_eq (x : ChargeVec) : gen x = table x := by
  ext i j
  simp [gen, ← table_mulVec, Matrix.mulVec]

lemma gen_mulVec (x v) : gen x *ᵥ v = infAct x v := by
  rw [gen_eq, table_mulVec]

def sig : Mat 5 5 := Matrix.diagonal (tuple (-1) (-1) 1 1 1)

lemma gen_skew (x : ChargeVec) :
    sig * gen x = -(gen x)ᵀ * sig := by
  rw [gen_eq]
  apply Matrix.ext
  simp only [sig, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    Matrix.transpose_apply]
  simp only [all_five]
  expose_entries
  repeat' apply And.intro
  all_goals rarith

private lemma three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2)
    (i : Fin 3) : P i := by
  fin_cases i <;> assumption

local macro "charge_ext" : tactic =>
  `(tactic| (refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
             try (apply funext; apply three)))

private lemma all_three {P : Fin 3 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h _,h _,h _⟩, fun ⟨a,b,c⟩ => three a b c⟩

private lemma charge_eq (x y : ChargeVec)
    (h : x.1 = y.1 ∧ (∀ i, x.2.1 i = y.2.1 i) ∧
      (∀ i, x.2.2.1 i = y.2.2.1 i) ∧ ∀ i, x.2.2.2 i = y.2.2.2 i) : x = y :=
  Prod.ext h.1 (Prod.ext (funext h.2.1)
    (Prod.ext (funext h.2.2.1) (funext h.2.2.2)))

lemma read_gen (x : ChargeVec) : read (gen x) = x := by
  rw [gen_eq]
  charge_ext <;> rfl

lemma gen_injective : Function.Injective gen :=
  Function.LeftInverse.injective read_gen

lemma gen_read {A : Mat 5 5} (h : sig * A = -Aᵀ * sig) :
    gen (read A) = A := by
  suffices ∀ i j, (sig * A) i j = (-Aᵀ * sig) i j → gen (read A) i j = A i j by
    exact Matrix.ext fun i j => this i j (by rw [h])
  rw [gen_eq]
  simp only [sig, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [all_five]
  expose_entries
  repeat' apply And.intro
  all_goals intro e; rarith [e]

lemma gen_bracket (x y : ChargeVec) :
    gen (bracket x y) = gen x * gen y - gen y * gen x := by
  have r : bracket x y = read (gen x * gen y - gen y * gen x) := by
    rw [gen_eq, gen_eq]
    apply charge_eq
    simp only [all_three]
    expose_entries
    repeat' apply And.intro
    all_goals rarith
  rw [r]
  apply gen_read
  rw [mul_sub, ← mul_assoc, gen_skew x, mul_assoc, gen_skew y, ← mul_assoc,
    ← mul_assoc sig, gen_skew y, mul_assoc _ sig, gen_skew x, ← mul_assoc]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub,
    sub_mul]
  simp only [neg_mul_neg]

lemma pair_eq (x y : ChargeVec) :
    pair x y = ((gen x)ᵀ * gen y).trace / 2 := by
  simp only [gen_eq, pair, Matrix.trace, Matrix.diag_apply]
  cells

lemma gen_theta (x : ChargeVec) : gen (theta x) = -(gen x)ᵀ := by
  rw [gen_eq, gen_eq]
  apply Matrix.ext
  simp only [all_five]
  expose_entries
  repeat' apply And.intro
  all_goals rarith

lemma linear_read : IsLinearMap ℝ read := by
  constructor
  · intros; charge_ext <;> rfl
  · intros; charge_ext <;> rfl

lemma linear_theta : IsLinearMap ℝ theta := by
  constructor <;> intros <;> simp [theta, add_comm]

lemma linear_gen : IsLinearMap ℝ gen := by
  constructor
  · intro x y
    rw [show x + y = read (gen x + gen y) by rw [linear_read.map_add, read_gen, read_gen]]
    apply gen_read
    rw [mul_add, gen_skew, gen_skew, Matrix.transpose_add, neg_add, add_mul]
  · intro r x
    rw [show r • x = read (r • gen x) by rw [linear_read.map_smul, read_gen]]
    apply gen_read
    rw [mul_smul_comm, gen_skew, Matrix.transpose_smul, ← smul_neg, smul_mul_assoc]

end Algebra

open scoped FastInstances

section MatrixFlow
open scoped Matrix.Norms.Operator
open NormedSpace

lemma mat_zero : mat 0 = 1 := by rw [mat, linear_gen.map_zero, exp_zero]

lemma mat_add (x : ChargeVec) (s t : ℝ) :
    mat ((s+t) • x) = mat (s • x) * mat (t • x) := by
  simp only [mat, linear_gen.map_smul, add_smul, linear_gen.map_add]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _)

lemma mat_mul_neg (x) : mat x * mat (-x) = 1 := by
  simpa [mat_zero] using (mat_add x 1 (-1)).symm

lemma mat_neg_mul (x) : mat (-x) * mat x = 1 := by
  simpa using mat_mul_neg (-x)

lemma mat_theta (x) : mat (theta x) = (mat (-x))ᵀ := by
  simp only [mat, gen_theta, linear_gen.map_neg, ← Matrix.exp_transpose, Matrix.transpose_neg]

lemma sig_mat (x) : sig * mat x = (mat (-x))ᵀ * sig := by
  rw [← mat_theta]
  simp only [mat, gen_theta]
  exact SemiconjBy.exp_right (gen_skew x)

lemma pull_sig (x) : pull sig (mat x) = sig := by
  rw [pull, mul_assoc, sig_mat, ← mul_assoc, ← Matrix.transpose_mul,
    mat_neg_mul, Matrix.transpose_one, one_mul]

private lemma smooth_mat_op : ContDiff ℝ ∞ mat :=
  (contDiff_iff_contDiffAt.mpr fun _ => (exp_analytic _).contDiffAt).comp
    (linear_gen.mk' _).toContinuousLinearMap.contDiff

lemma hasDerivAt_mat (x) (t : ℝ) :
    HasDerivAt (fun s => mat (s • x)) (gen x * mat (t • x)) t := by
  simp only [mat, linear_gen.map_smul]
  exact hasDerivAt_exp_smul_const' _ _

private lemma smooth_mat_entry (i j : Fin 5) : ContDiff ℝ ∞ (fun x => mat x i j) :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.comp smooth_mat_op

end MatrixFlow

open scoped Matrix.Norms.Elementwise in
lemma smooth_mat : ContDiff ℝ ∞ mat := by
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => smooth_mat_entry i j

section Adjoint
open scoped Matrix.Norms.Operator

lemma gen_drag (x y) : gen (drag x y) = mat x * gen y * mat (-x) := by
  apply gen_read
  rw [← mul_assoc, ← mul_assoc, sig_mat, mul_assoc _ sig, gen_skew,
    ← mul_assoc, mul_assoc _ sig, sig_mat, neg_neg, ← mul_assoc]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_neg, neg_mul, mul_assoc]

lemma drag_zero (y) : drag 0 y = y := by
  rw [drag, neg_zero, mat_zero, one_mul, mul_one, read_gen]

lemma drag_add (x y) (s t : ℝ) :
    drag ((s+t) • x) y = drag (s • x) (drag (t • x) y) := by
  rw [drag]
  conv => rhs; rw [drag, gen_drag]
  rw [mat_add, ← neg_smul, ← neg_smul, ← neg_smul,
    neg_add_rev, mat_add]
  simp only [mul_assoc]

lemma hasDerivAt_drag (x y) :
    HasDerivAt (fun s : ℝ => drag (s • x) y) (bracket x y) 0 := by
  have d₁ := hasDerivAt_mat x 0
  have d₂ := hasDerivAt_mat (-x) 0
  simp only [smul_neg, zero_smul, neg_zero, mat_zero, mul_one,
    linear_gen.map_neg] at d₁ d₂
  have d := (d₁.mul_const (gen y)).mul d₂
  simp only [zero_smul, neg_zero, mat_zero, one_mul, mul_one,
    mul_neg, ← sub_eq_add_neg, ← gen_bracket] at d
  rw [← read_gen (bracket x y)]
  exact ((linear_read.mk' _).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt _ d

lemma contDiff_drag : ContDiff ℝ ∞ (Function.uncurry drag) :=
  (linear_read.mk' _).toContinuousLinearMap.contDiff.comp
    (((smooth_mat_op.comp contDiff_fst).mul
      ((linear_gen.mk' _).toContinuousLinearMap.contDiff.comp contDiff_snd)).mul
        (smooth_mat_op.comp contDiff_fst.neg))

lemma contDiff_act : ContDiff ℝ ∞ (Function.uncurry act) := by
  have h : ContDiff ℝ ∞ theta := (linear_theta.mk' _).toContinuousLinearMap.contDiff
  rw [show Function.uncurry act =
    Function.uncurry drag ∘ (fun p => ((theta ∘ Prod.fst) p, p.2)) from rfl]
  exact contDiff_drag.comp ((h.comp contDiff_fst).prodMk contDiff_snd)

lemma pair_act (x y Q) : pair y (act x Q) = pair (drag (-x) y) Q := by
  rw [pair_eq, pair_eq, act, gen_drag, gen_drag, Matrix.transpose_mul, Matrix.transpose_mul]
  rw [mat_theta, ← linear_theta.map_neg, mat_theta, neg_neg]
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm (mat x)ᵀ]
  simp only [mul_assoc]

lemma act_zero (Q) : act 0 Q = Q := by rw [act, linear_theta.map_zero, drag_zero]

lemma linear_act (x) : IsLinearMap ℝ (act x) := by
  constructor <;> intros <;>
    simp only [act, drag, linear_gen.map_add, linear_gen.map_smul, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, linear_read.map_add, linear_read.map_smul]

lemma hasDerivAt_act (x Q) :
    HasDerivAt (fun s : ℝ => act (s • x) Q) (bracket (theta x) Q) 0 := by
  simpa only [act, linear_theta.map_smul] using hasDerivAt_drag (theta x) Q

end Adjoint

section LightCone

/-- Squared radius in time components. -/
def radius (v : V 5) : ℝ := v 0 ^ 2 + v 1 ^ 2

lemma radius_smul (a : ℝ) (v : V 5) : radius (a • v) = a ^ 2 * radius v := by
  simp only [radius, Pi.smul_apply, smul_eq_mul]
  ring

lemma bil_sig (v w) :
    bil sig v w = -(v 0 * w 0 + v 1 * w 1) + space v ⬝ᵥ space w := by
  simp only [sig, bil, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three,
    Matrix.mulVec_diagonal, space0, space1, space2, tuple0, tuple1, tuple2, tuple3, tuple4]
  ring

lemma cone_space {v} (h : bil sig v v = 0) : space v ⬝ᵥ space v = radius v := by
  rw [bil_sig] at h
  unfold radius
  linear_combination h

lemma ext_sig {v w : V 5} (e : v 0 = w 0) (f : v 1 = w 1)
    (g : space v = space w) : v = w := by
  have p (v : V 5) : tx (v 0) (tx (v 1) (space v)) = v := by
    rw [space, show v 1 = sp v 0 from rfl, tx_sp, tx_sp]
  rw [← p v, e, f, g, p]

lemma radius_pos {v} (h : bil sig v v = 0) (hn : v ≠ 0) : 0 < radius v := by
  have hp : 0 ≤ radius v := by unfold radius; positivity
  apply lt_of_le_of_ne hp
  intro e
  have d := (cone_space h).trans e.symm
  unfold radius at e
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e.symm
  exact hn (ext_sig (sq_eq_zero_iff.mp a) (sq_eq_zero_iff.mp b) (dotProduct_self_eq_zero.mp d))

lemma radius_weight_unique {v : V 5} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : radius (a • v) = 1) (k : radius (b • v) = 1) : a = b := by
  rw [radius_smul] at h k
  exact (sq_eq_sq₀ ha.le hb.le).mp
    (mul_right_cancel₀ (right_ne_zero_of_mul (by rw [h]; exact one_ne_zero)) (h.trans k.symm))

def L (q : cyl) := lift q.1 q.2.1

lemma L₀ (q) : L q 0 = Real.cos q.1 := rfl
lemma L₁ (q) : L q 1 = Real.sin q.1 := rfl
lemma spaceL (q) : space (L q) = q.2.1 := by rw [L,lift,space,sp_tx,sp_tx]

lemma radiusL (q) : radius (L q) = 1 := Real.cos_sq_add_sin_sq _

lemma nullL (q) : bil sig (L q) (L q) = 0 := by
  rw [bil_sig, spaceL, q.2.2, ← pow_two, ← pow_two]
  change -radius (L q) + 1 = 0
  rw [radiusL, neg_add_cancel]

lemma L_ne (q) : L q ≠ 0 :=
  fun h => by simpa [h,radius] using radiusL q

/-- Image ray and its rescaling. -/
def ray (x q) := mat x *ᵥ L q
def rayN (x q) := weight x q • ray x q

lemma weight_def (x q) : weight x q = (Real.sqrt (radius (ray x q)))⁻¹ := rfl
lemma null_ray (x q) : bil sig (ray x q) (ray x q) = 0 := by
  rw [ray, ← bil_pull, pull_sig, nullL]

lemma radius_ray (x q) : 0 < radius (ray x q) := by
  apply radius_pos (null_ray x q)
  unfold ray
  intro h
  exact L_ne q (by
    rw [← Matrix.one_mulVec (L q), ← mat_neg_mul x, ← Matrix.mulVec_mulVec, h,
      Matrix.mulVec_zero])

lemma weight_pos (x q) : 0 < weight x q :=
  inv_pos.mpr (Real.sqrt_pos.mpr (radius_ray x q))

lemma radius_rayN (x q) : radius (rayN x q) = 1 := by
  rw [rayN, radius_smul, weight_def, inv_pow, Real.sq_sqrt (radius_ray x q).le,
    inv_mul_cancel₀ (radius_ray x q).ne']

lemma space_rayN (x q) : space (rayN x q) ⬝ᵥ space (rayN x q) = 1 := by
  rw [cone_space, radius_rayN]
  rw [rayN, bil_smul_left, bil_smul_right, null_ray, mul_zero, mul_zero]

lemma weight_zero (q) : weight 0 q = 1 := by simp [weight_def, ray, mat_zero, radiusL]

lemma rayN_zero (q) : rayN 0 q = L q := by simp [rayN, weight_zero, ray, mat_zero]

end LightCone

open scoped Matrix.Norms.Elementwise
open Function
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

lemma smooth_lift : ContDiff ℝ ∞ (uncurry lift) :=
  contDiff_fst.cos.tx (contDiff_fst.sin.tx contDiff_snd)

lemma cd_L : Cd cyl (flat 5) ∞ L := by
  unfold L
  simpa only [uncurry, Function.comp_def, sph.incl] using
    ((cd_iff_contDiff (line ×ᵐ flat 3) (flat 5)).mpr smooth_lift).comp
      ((cd_fst reg_line).prodMk ((sph.cd_incl _).comp (cd_snd (sph.reg _ _))))

lemma reg_alg {k : ℕ∞ω} : Reg alg k :=
  reg_line.prod (reg_flat.prod (reg_flat.prod reg_flat))

private lemma cd_mv : Cd (alg ×ᵐ flat 5) (flat 5) ∞ (fun p => mat p.1 *ᵥ p.2) :=
  ((cd_iff_contDiff (alg ×ᵐ flat 5) (flat 5)).mpr
    ((smooth_mat.comp contDiff_fst).matrix_mulVec contDiff_snd))

lemma cd_ray : Cd (alg ×ᵐ cyl) (flat 5) ∞ (uncurry ray) := by
  rw [show uncurry ray =
    (fun p : alg × V 5 => mat p.1 *ᵥ p.2) ∘ (fun p => (p.1, (L ∘ Prod.snd) p)) from by
      funext p
      simp only [uncurry, ray, comp_apply]]
  exact cd_mv.comp ((cd_fst reg_alg).prodMk (cd_L.comp (cd_snd reg_cyl)))

lemma cd_weight : Cd (alg ×ᵐ cyl) line ∞ (uncurry weight) := by
  intro p
  refine CdAt.comp p (P := line) (g := normFactor) ?_ (cd_ray p)
  apply (cdAt_iff_contDiffAt (flat 5) line).mpr
  have hr : ContDiffAt ℝ ∞ radius (ray p.1 p.2) :=
    ((contDiffAt_apply ℝ ℝ 0 _).pow 2).add ((contDiffAt_apply ℝ ℝ 1 _).pow 2)
  have hp := radius_ray p.1 p.2
  exact (hr.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

lemma cd_rayN : Cd (alg ×ᵐ cyl) (flat 5) ∞ (uncurry rayN) :=
  cd_weight.smul cd_ray

section Angle

def Points (v : V 5) (t : ℝ) : Prop :=
  Real.cos t = v 0 ∧ Real.sin t = v 1

lemma points_L (q : cyl) : Points (L q) q.1 := ⟨rfl,rfl⟩

lemma Points.unique {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g)
    (H : ∀ a, ∃ v, Points v (f a) ∧ Points v (g a)) (b : A) (h : f b = g b) :
    f = g := by
  refine Circle.isCoveringMap_exp.eq_of_comp_eq hf hg ?_ b h
  funext a
  obtain ⟨v, p, q⟩ := H a
  apply Circle.ext
  simp only [comp_apply, Circle.coe_exp]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, p.1, q.1]
  · rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, p.2, q.2]

open scoped unitInterval in
private lemma lift_points {A : Type*} [TopologicalSpace A]
    {H : I × A → V 5} (hc : Continuous H) (hr : ∀ x, radius (H x) = 1)
    {f : A → ℝ} (hf : Continuous f) (p : ∀ a, Points (H (0, a)) (f a)) :
    ∃ g : I × A → ℝ, Continuous g ∧ (∀ a, g (0,a) = f a) ∧ ∀ x, Points (H x) (g x) := by
  let z (x) : ℂ := ⟨H x 0, H x 1⟩
  have cz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_apply 0).comp hc).prodMk ((continuous_apply 1).comp hc))
  have hz (x) : z x ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simpa only [radius, pow_two] using hr x
  let G : C(I × A, Circle) := ⟨fun x => ⟨z x, hz x⟩, cz.subtype_mk _⟩
  have key (x t) : Circle.exp t = G x ↔ Points (H x) t := by
    have coe (a b : Circle) : a = b ↔ (a : ℂ) = b := Subtype.coe_inj.symm
    rw [coe, Circle.coe_exp, Complex.ext_iff,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  let c : C(A, ℝ) := ⟨f,hf⟩
  have lift0 (a) : G (0,a) = Circle.exp (c a) := ((key _ _).mpr (p a)).symm
  have cover := Circle.isCoveringMap_exp
  exact ⟨cover.liftHomotopy G c lift0, (cover.liftHomotopy G c lift0).continuous,
    cover.liftHomotopy_zero G c lift0,
    fun x => (key _ _).mp (congrFun (cover.liftHomotopy_lifts G c lift0) x)⟩

open scoped unitInterval in
private lemma lift_time :
    ∃ f : ChargeVec × cyl → ℝ, Continuous f ∧
      (∀ q, f (0,q) = q.1) ∧ ∀ x q, Points (rayN x q) (f (x,q)) := by
  let H (p : I × ChargeVec × cyl) := rayN ((p.1 : ℝ) • p.2.1) p.2.2
  have inner : Continuous (fun p : I × ChargeVec × cyl => ((p.1 : ℝ) • p.2.1, p.2.2)) :=
    ((continuous_subtype_val.comp continuous_fst).smul continuous_snd.fst).prodMk
      continuous_snd.snd
  have hc : Continuous H := by
    simpa only [H, Function.comp_def, uncurry] using cd_rayN.continuous.comp inner
  have p (a : ChargeVec × cyl) : Points (H (0, a)) a.2.1 := by
    dsimp [H]
    rw [zero_smul, rayN_zero]
    exact points_L _
  obtain ⟨g,c,z,h⟩ := lift_points hc (fun _ => radius_rayN _ _) continuous_snd.fst p
  refine ⟨fun x => g (1,x), c.comp (continuous_const.prodMk continuous_id'), ?_, ?_⟩
  · intro q
    have eq : (fun t => g (t, 0, q)) = (fun _ => (q.1 : ℝ)) := by
      refine Points.unique (c.comp (continuous_id'.prodMk continuous_const)) continuous_const
        (fun t => ⟨_,h (t,0,q),?_⟩) 0 (z _)
      dsimp only [H]
      rw [smul_zero, rayN_zero]
      exact points_L _
    exact congrFun eq 1
  · intro x q
    simpa only [H, show ((1 : I) : ℝ) = 1 from rfl, one_smul] using h (1,x,q)

private lemma match_angle (f : ChargeVec × cyl → ℝ) (cf : Continuous f)
    (fz : ∀ q, f (0,q) = q.1) (fp : ∀ x q, Points (rayN x q) (f (x,q)))
    (x) (q : cyl) : angle x q.1 q.2.1 = f (x,q) := by
  let P (a : ℝ → ℝ) := a 0 = q.1 ∧ Continuous a ∧ ∀ s, Points (rayN (s • x) q) (a s)
  let a (s : ℝ) := f (s • x,q)
  have ha : P a :=
    ⟨by dsimp only [a]; rw [zero_smul, fz],
      cf.comp ((continuous_id'.smul continuous_const).prodMk continuous_const),
      fun _ => fp _ _⟩
  have e : P (Classical.epsilon P) := Classical.epsilon_spec ⟨_,ha⟩
  have eq := Points.unique e.2.1 ha.2.1 (fun s => ⟨_, e.2.2 s, ha.2.2 s⟩)
    0 (e.1.trans ha.1.symm)
  change Classical.epsilon P 1 = _
  rw [eq]
  simp only [a,one_smul]

def time (p : ChargeVec × cyl) : ℝ := (flow p.1 p.2).1

private lemma time_spec :
    Continuous time ∧ (∀ q, time (0,q) = q.1) ∧ ∀ x q, Points (rayN x q) (time (x,q)) := by
  obtain ⟨f,c,z,h⟩ := lift_time
  rw [show time = f from funext fun p => match_angle _ c z h p.1 p.2]
  exact ⟨c,z,h⟩

lemma points_time (p) : Points (uncurry rayN p) (time p) :=
  time_spec.2.2 p.1 p.2

open _root_.Filter
open scoped Topology

private lemma cd_angle {m : ℕ} {M : Mfd m} {t : M → ℝ} {v : M → V 5}
    (ht : Continuous t) (hv : Cd M (flat 5) ∞ v)
    (h : ∀ p, Points (v p) (t p)) : Cd M line ∞ t := by
  intro p
  let b (w : V 5) := w 1 * Real.cos (t p) - w 0 * Real.sin (t p)
  have eb (x) : b (v x) = Real.sin (t x - t p) := by
    rw [Real.sin_sub, (h x).2, (h x).1]
  have cb : ContDiffAt ℝ ∞ b (v p) :=
    ((contDiffAt_apply ℝ ℝ 1 _).mul contDiffAt_const).sub
      ((contDiffAt_apply ℝ ℝ 0 _).mul contDiffAt_const)
  have ca : CdAt (flat 5) line ∞ (fun w => Real.arcsin (b w) + t p) (v p) := by
    apply (cdAt_iff_contDiffAt (flat 5) line).mpr
    refine ((Real.contDiffAt_arcsin ?_ ?_).comp _ cb).add contDiffAt_const <;> simp [eb]
  apply (ca.comp p (hv p)).congr_of_eventuallyEq
  have e : |t p - t p| < Real.pi / 2 := by
    rw [sub_self, abs_zero]
    exact Real.pi_div_two_pos
  filter_upwards [((ht.sub continuous_const).abs.continuousAt.eventually
    (gt_mem_nhds e))] with x hx
  change |t x - t p| < _ at hx
  have hx' := abs_lt.mp hx
  simp only [Function.comp_apply, eb, Real.arcsin_sin hx'.1.le hx'.2.le, sub_add_cancel]

lemma cd_time : Cd (alg ×ᵐ cyl) line ∞ time :=
  cd_angle time_spec.1 cd_rayN points_time

lemma space_flow (x q) : (flow x q).2.1 = space (rayN x q) := by
  dsimp only [flow]
  rw [show normalize _ = rayN x q by rfl, dite_eq_left (space_rayN x q)]

lemma L_flow (x q) : L (flow x q) = rayN x q := by
  apply ext_sig
  · rw [L₀]; exact (time_spec.2.2 x q).1
  · rw [L₁]; exact (time_spec.2.2 x q).2
  · rw [spaceL, space_flow]

lemma flow_zero (q) : flow 0 q = q := by
  apply Prod.ext (time_spec.2.1 q)
  exact Subtype.ext (by rw [space_flow, rayN_zero, spaceL])

lemma cd_space : Cd (flat 5) (flat 3) ∞ space :=
  (cd_iff_contDiff (flat 5) (flat 3)).mpr contDiff_id.sp.sp

lemma cd_flow : Cd (alg ×ᵐ cyl) cyl ∞ (uncurry flow) := by
  have h : Cd (alg ×ᵐ cyl) (sph 2) ∞ (fun p => (flow p.1 p.2).2) := by
    rw [sph.cd_iff_incl, show sph.incl ∘ (fun p => (flow p.1 p.2).2) =
      space ∘ uncurry rayN from funext fun p => space_flow p.1 p.2]
    exact cd_space.comp cd_rayN
  exact cd_time.prodMk h

end Angle

lemma cd_apply_flow {m} {M : Mfd m} {x : M → ChargeVec} {q : M → cyl}
    (hx : Cd M alg ∞ x) (hq : Cd M cyl ∞ q) :
    Cd M cyl ∞ (fun p => flow (x p) (q p)) := by
  simpa only [uncurry, Function.comp_def] using cd_flow.comp (hx.prodMk hq)

lemma cd_flow_fix (x) : Cd cyl cyl ∞ (flow x) :=
  cd_apply_flow cd_const reg_cyl.id

lemma cd_apply_weight {m} {M : Mfd m} {x : M → ChargeVec} {q : M → cyl}
    (hx : Cd M alg ∞ x) (hq : Cd M cyl ∞ q) :
    Cd M line ∞ (fun p => weight (x p) (q p)) := by
  simpa only [uncurry, Function.comp_def] using cd_weight.comp (hx.prodMk hq)

lemma cd_weight_fix (x) : Cd cyl line ∞ (weight x) :=
  cd_apply_weight cd_const reg_cyl.id

lemma cd_smul (x : ChargeVec) : Cd line alg ∞ (fun s : ℝ => s • x) :=
  reg_line.id.smul cd_const

lemma cd_flow_path (x q) : Cd line cyl ∞ (fun s : ℝ => flow (s • x) q) :=
  cd_apply_flow (cd_smul x) cd_const

lemma cd_weight_path (x q) : Cd line line ∞ (fun s : ℝ => weight (s • x) q) :=
  cd_apply_weight (cd_smul x) cd_const

section Group

private lemma path_eq {f g : ℝ → cyl} (cf : Continuous f) (cg : Continuous g)
    (z : f 0 = g 0) (h : ∀ t, L (f t) = L (g t)) (t) : f t = g t := by
  have tim := Points.unique cf.fst cg.fst
    (fun t => ⟨_, points_L _, by rw [h]; exact points_L _⟩) 0 (congrArg Prod.fst z)
  exact Prod.ext (congrFun tim t) (Subtype.ext (by rw [← spaceL, ← spaceL, h]))

private lemma L_twice (x q) (s t : ℝ) :
    L (flow (s • x) (flow (t • x) q)) =
      (weight (s • x) (flow (t • x) q) * weight (t • x) q) • ray ((s+t) • x) q := by
  simp only [L_flow, rayN, ray, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mat_add, mul_smul]

lemma weight_add (x q) (s t : ℝ) :
    weight ((s+t) • x) q = weight (s • x) (flow (t • x) q) * weight (t • x) q := by
  refine radius_weight_unique (weight_pos ..) (mul_pos (weight_pos ..) (weight_pos ..))
    (radius_rayN ((s+t) • x) q) ?_
  rw [← L_twice, radiusL]

lemma flow_add (x q) (s t : ℝ) :
    flow ((s+t) • x) q = flow (s • x) (flow (t • x) q) := by
  have cf : Continuous (fun s => flow ((s+t) • x) q) :=
    (cd_flow_path x q).continuous.comp (continuous_id'.add continuous_const)
  apply path_eq cf (cd_flow_path x (flow (t • x) q)).continuous
  · rw [zero_add, zero_smul, flow_zero]
  · intro r
    rw [L_twice, L_flow, rayN, weight_add]

lemma flow_neg_flow (x q) : flow (-x) (flow x q) = q := by
  simpa [flow_zero] using (flow_add x q (-1) 1).symm

open Real

lemma L_period (q) : L (cylShift (2*π) q) = L q := by
  simp [L,lift,cylShift]

lemma weight_period (x q) : weight x (cylShift (2*π) q) = weight x q := by
  simp only [weight_def, ray, L_period]

lemma flow_period (x q) :
    flow x (cylShift (2*π) q) = cylShift (2*π) (flow x q) := by
  have cg : Continuous (fun s : ℝ => cylShift (2*π) (flow (s • x) q)) := by
    have c := (cd_flow_path x q).continuous
    exact (c.fst.add continuous_const).prodMk c.snd
  rw [← one_smul ℝ x]
  apply path_eq (cd_flow_path x (cylShift (2*π) q)).continuous cg
  · simp only [zero_smul, flow_zero]
  · intro r
    simp only [L_period, L_flow, rayN, ray, weight_period]

end Group

section Tangent
open Real

def dL (q) (v) := jac cyl (flat 5) L q *ᵥ v

lemma hasDerivAt_L {q : ℝ → cyl} {s v} (h : HasVelAt cyl q v s) :
    HasDerivAt (L ∘ q) (dL (q s) v) s :=
  hasVelAt_flat_iff.mp (((cd_L _).hasJacAt (by decide)).comp_hasVelAt _ h)

lemma dL_eq (p v) :
    dL p v = tx (-sin p.1 * v 0) (tx (cos p.1 * v 0) (sph.frame p.2 *ᵥ sp v)) := by
  obtain ⟨q,rfl,h⟩ := exists_hasVelAt (M := cyl) 0 p v
  have h₀ := hasVelAt_flat_iff.mp (((cd_cylMap _).hasJacAt le_rfl).comp_hasVelAt 0 h)
  rw [jac_cylMap] at h₀
  have ht : HasDerivAt (fun s => (q s).1) (v 0) 0 := hasDerivAt_pi.mp h₀ 0
  have hn := h₀.sp
  simp only [Function.comp_apply, cylMap, sp_tx] at hn
  exact (hasDerivAt_L h).unique (ht.cos.tx (ht.sin.tx hn))

lemma dL₀ (q v) : dL q v 0 = -sin q.1 * v 0 := by rw [dL_eq]; rfl
lemma dL₁ (q v) : dL q v 1 = cos q.1 * v 0 := by rw [dL_eq]; rfl
lemma dL_space (q v) : space (dL q v) = sph.frame q.2 *ᵥ sp v := by
  rw [dL_eq, space, sp_tx, sp_tx]

lemma dL_orth (q v) : bil sig (L q) (dL q v) = 0 := by
  rw [bil_sig, dL_space, spaceL, L₀, L₁, dL₀, dL₁,
    show q.2.val = sph.incl q.2 from rfl, sph.dot_frame]
  ring

lemma bil_sig_comm (v w) : bil sig v w = bil sig w v := by
  rw [bil_sig, bil_sig, dotProduct_comm]; ring

lemma bil_dL (q v w) : bil sig (dL q v) (dL q w) = bil (cylMetric q) v w := by
  rw [bil_sig, dL_space, dL_space, dL₀, dL₀, dL₁, dL₁,
    bil_cylMetric, bil, sph.dot_round]
  linear_combination -(v 0 * w 0) * Real.sin_sq_add_cos_sq q.1

lemma bil_dL_add (q v w) (a b : ℝ) :
    bil sig (dL q v + a • L q) (dL q w + b • L q) = bil (cylMetric q) v w := by
  have h : bil sig (dL q v) (L q) = 0 := by rw [bil_sig_comm, dL_orth]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, dL_orth, h,
    nullL, bil_dL, mul_zero, add_zero]

lemma time_dL (q v) (a : ℝ) :
    -L q 1 * ((dL q v + a • L q) 0) + L q 0 * ((dL q v + a • L q) 1) = v 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L₀, L₁, dL₀, dL₁]
  linear_combination v 0 * Real.sin_sq_add_cos_sq q.1

lemma radial_dL (q v) (a : ℝ) :
    L q 0 * ((dL q v + a • L q) 0) + L q 1 * ((dL q v + a • L q) 1) = a := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L₀, L₁, dL₀, dL₁]
  linear_combination a * Real.sin_sq_add_cos_sq q.1

lemma tangent_unique {q v w} {a b : ℝ}
    (h : dL q v + a • L q = dL q w + b • L q) : v = w ∧ a = b := by
  have ha := radial_dL q v a
  rw [h, radial_dL] at ha
  subst b
  have ht := time_dL q v a
  rw [h, time_dL] at ht
  have hs : sp v = sp w := sph.frame_injective q.2 (by
    rw [← dL_space, ← dL_space, add_right_cancel h])
  exact ⟨by rw [← tx_sp v, ← ht, hs, tx_sp], rfl⟩

lemma inv_round_frame {n} (q : sph n) :
    (sph.round q)⁻¹ * (sph.frame q)ᵀ = sph.coframe q := by
  have d : (sph.round q).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact (sph.round_pos q hv).ne' (by rw [e, dotProduct_zero])
  rw [sph.frame_transpose, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d),
    Matrix.one_mul]

lemma space_ckv (x q) :
    sph.frame q.2 *ᵥ sp (ckv x q) =
    crossProduct x.2.1 q.2.1 + x.coeff q.1 + factor x q • q.2.1 := by
  simp only [ckv, sp_tx, inv_round_frame, sph.frame_coframe, sph.incl, factor]
  rw [dotProduct_add, dot_cross_self, zero_add, dotProduct_comm, neg_smul, sub_eq_add_neg]

lemma space_add (v w) : space (v+w) = space v + space w := by simp only [space, sp_add]
lemma space_smul (v) (s : ℝ) : space (s • v) = s • space v := by simp only [space, sp_smul]

private lemma tx_one (a b : ℝ) (v : V 3) : tx a (tx b v) 1 = b := rfl

lemma dL_ckv (x q) :
    dL q (ckv x q) + (-factor x q) • L q = gen x *ᵥ L q := by
  simp only [gen_mulVec, infAct, spaceL, L₀, L₁]
  apply ext_sig
  · rw [Pi.add_apply, dL₀, Pi.smul_apply, L₀]
    simp only [ckv, factor, coeff', coeff, tx_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (x.2.2.1 ⬝ᵥ q.2.1) * Real.sin_sq_add_cos_sq q.1
  · rw [Pi.add_apply, dL₁, Pi.smul_apply, L₁, tx_one]
    simp only [ckv, factor, coeff', coeff, tx_zero, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (x.2.2.2 ⬝ᵥ q.2.1) * Real.sin_sq_add_cos_sq q.1
  · rw [space_add, dL_space, space_ckv, space_smul, spaceL, space, sp_tx, sp_tx, neg_smul,
      add_neg_cancel_right, coeff, add_assoc]

end Tangent

section Motion

/-- Differentiate the ray identity. -/
private lemma d_ray {x : ℝ → ChargeVec} {q : ℝ → cyl} {t v r z}
    (hv : HasVelAt cyl (fun s => flow (x s) (q s)) v t)
    (hr : HasDerivAt (fun s => weight (x s) (q s)) r t)
    (hz : HasDerivAt (fun s => ray (x s) (q s)) z t) :
    dL (flow (x t) (q t)) v + (-(r / weight (x t) (q t))) • L (flow (x t) (q t)) =
      weight (x t) (q t) • z := by
  have hd := hasDerivAt_L hv
  simp only [Function.comp_def, L_flow, rayN] at hd
  rw [hd.unique (hr.smul hz), L_flow, rayN, neg_smul, smul_smul,
    div_mul_cancel₀ r (weight_pos ..).ne', add_neg_cancel_right]

private lemma d_flow (x q v) :
    ∃ r : ℝ, dL (flow x q) (jac cyl cyl (flow x) q *ᵥ v) + r • L (flow x q) =
      weight x q • (mat x *ᵥ dL q v) := by
  obtain ⟨p,rfl,h⟩ := exists_hasVelAt (M := cyl) 0 q v
  have hv := ((cd_flow_fix x _).hasJacAt (by decide)).comp_hasVelAt 0 h
  have hr := ((cd_weight_fix x _).hasJacAt (by decide)).comp_hasVelAt 0 h
  have hz : HasDerivAt (fun t => ray x (p t)) (mat x *ᵥ dL (p 0) v) 0 :=
    (mulVecB (mat x)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_L h)
  exact ⟨_, d_ray (x := fun _ => x) hv (hasVelAt_line_iff.mp hr) hz⟩

lemma flow_ckv (x y q) :
    jac cyl cyl (flow x) q *ᵥ ckv y q = ckv (drag x y) (flow x q) := by
  obtain ⟨r,h⟩ := d_flow x q (ckv y q)
  refine (tangent_unique (a := r + -factor y q) (b := -factor (drag x y) (flow x q))
    (q := flow x q) ?_).1
  have d : gen (drag x y) * mat x = mat x * gen y := by
    rw [gen_drag, mul_assoc, mat_neg_mul, mul_one]
  rw [dL_ckv, add_smul, ← add_assoc, h, L_flow, rayN, ray]
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, d, ← Matrix.mulVec_mulVec, ← dL_ckv]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_comm (-factor y q)]

private lemma d_path (x q) (t : ℝ) :
    vel cyl (fun s : ℝ => flow (s • x) q) t = ckv x (flow (t • x) q) ∧
    HasDerivAt (fun s : ℝ => weight (s • x) q)
      (factor x (flow (t • x) q) * weight (t • x) q) t := by
  let w := (vel line (fun s : ℝ => weight (s • x) q) t) 0
  have hr : HasDerivAt (fun s : ℝ => weight (s • x) q) w t :=
    hasVelAt_line_iff.mp ((cd_weight_path x q t).hasVelAt (by decide))
  have hv := (cd_flow_path x q t).hasVelAt (by decide)
  have hz : HasDerivAt (fun s : ℝ => ray (s • x) q) (gen x *ᵥ ray (t • x) q) t := by
    unfold ray
    rw [Matrix.mulVec_mulVec]
    exact (mulVecB.flip (L q)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mat x t)
  have d := d_ray (x := fun s => s • x) (q := fun _ => q) hv hr hz
  rw [← Matrix.mulVec_smul, ← rayN, ← L_flow, ← dL_ckv] at d
  obtain ⟨e,f⟩ := tangent_unique d
  exact ⟨e, by rw [← neg_inj.mp f, div_mul_cancel₀ w (weight_pos ..).ne']; exact hr⟩

lemma conformal_bil (x q v w) :
    bil (cylMetric (flow x q)) (jac cyl cyl (flow x) q *ᵥ v) (jac cyl cyl (flow x) q *ᵥ w) =
      weight x q ^ 2 * bil (cylMetric q) v w := by
  obtain ⟨r,h⟩ := d_flow x q v
  obtain ⟨s,i⟩ := d_flow x q w
  rw [← bil_dL_add _ _ _ r s, h, i, bil_smul_left, bil_smul_right, ← bil_pull, pull_sig,
    bil_dL, pow_two, mul_assoc]

lemma conformal_flow (x q) :
    cyl.pullback cyl (flow x) cylMetric q = weight x q ^ 2 • cylMetric q := by
  apply bil_ext
  intro v w
  rw [Mfd.pullback, bil_pull, smul_bil, conformal_bil]

private lemma continuous_time_map (x q v) :
    Continuous fun s : ℝ => (jac cyl cyl (flow (s • x)) q *ᵥ v) 0 := by
  let a (s : ℝ) := L (flow (s • x) q)
  let b (s : ℝ) := weight (s • x) q • (mat (s • x) *ᵥ dL q v)
  have ca : Continuous a := cd_L.continuous.comp (cd_flow_path x q).continuous
  have cb : Continuous b := (cd_weight_path x q).continuous.smul
    (((mulVecB (m := Fin 5) (n := Fin 5)).flip (dL q v)).continuous.comp
      (smooth_mat.continuous.comp (cd_smul x).continuous))
  have eq (s : ℝ) : (jac cyl cyl (flow (s • x)) q *ᵥ v) 0 =
      -a s 1 * b s 0 + a s 0 * b s 1 := by
    obtain ⟨r,h⟩ := d_flow (s • x) q v
    dsimp only [a,b]
    rw [← h, time_dL]
  simp only [eq]
  exact ((continuous_pi_iff.mp ca 1).neg.mul (continuous_pi_iff.mp cb 0)).add
    ((continuous_pi_iff.mp ca 0).mul (continuous_pi_iff.mp cb 1))

lemma warp (x) : IsWarp (flow x) (weight x) where
  cd := cd_flow_fix x
  bij := by
    have h : LeftInverse (flow (-x)) (flow x) := flow_neg_flow x
    exact ⟨h.injective, fun q => ⟨flow (-x) q, by simpa using flow_neg_flow (-x) q⟩⟩
  pos := weight_pos x
  conformal := conformal_flow x
  time q := by
    let v : V 3 := Pi.single 0 1
    let w (s : ℝ) := jac cyl cyl (flow (s • x)) q *ᵥ v
    have c : Continuous (fun s => w s 0) := continuous_time_map x q v
    have d : 0 ≤ w 0 0 := by
      dsimp only [w]
      rw [zero_smul, show flow 0 = id from funext flow_zero, jac_id, Matrix.one_mulVec]
      simp [v]
    suffices 0 < w 1 0 by simpa [w,v,Matrix.mulVec] using this
    by_contra! hn
    obtain ⟨s, -, e⟩ := intermediate_value_Icc' zero_le_one c.continuousOn ⟨hn,d⟩
    have neg : bil (cylMetric (flow (s • x) q)) (w s) (w s) < 0 := by
      dsimp only [w,v]
      rw [conformal_bil, bil_single, cylMetric_zero_zero]
      exact mul_neg_of_pos_of_neg (pow_pos (weight_pos ..) _) (neg_lt_zero.mpr zero_lt_one)
    change w s 0 = 0 at e
    rw [bil_cylMetric, e, zero_mul, neg_zero, zero_add, bil, sph.dot_round] at neg
    exact (not_le.mpr neg) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

end Motion

section Lie

/-! Infinitesimal pullback rule in coordinates. No invertibility of the
map is needed. -/

open _root_.Filter
open scoped Topology

variable {m n : ℕ}

lemma hasDerivAt_bil {g : ℝ → Mat n n} {v w : ℝ → V n} {s v' w' g'}
    (dg : HasDerivAt g g' s) (dv : HasDerivAt v v' s) (dw : HasDerivAt w w' s) :
    HasDerivAt (fun t => bil (g t) (v t) (w t))
      (bil g' (v s) (w s) + bil (g s) v' (w s) + bil (g s) (v s) w') s := by
  have a := (mulVecB.hasFDerivAt.comp_hasDerivAt s dg).clm_apply dw
  have b := (dotProductB.hasFDerivAt.comp_hasDerivAt s dv).clm_apply a
  rw [add_comm (bil g' ..), add_assoc]
  simpa only [Function.comp_apply, dotProductB_apply, mulVecB_apply,
    bil, dotProduct_add] using b

lemma bil_lie (g : V m → Mat m m) (X : V m → V m) (x v w) :
    bil (lie g X x) v w =
      bil (fderiv ℝ g x (X x)) v w + bil (g x) (fderiv ℝ X x v) w +
      bil (g x) v (fderiv ℝ X x w) := by
  rw [lie, add_bil, add_bil]
  simp only [bil, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec v (jacmat X x)ᵀ, Matrix.vecMul_transpose,
    jacmat_mulVec, jacmat_mulVec]

def testLine (x v : V m) (s : ℝ) := x + s • v

lemma test_zero (x v : V m) : testLine x v 0 = x := by simp [testLine]

lemma d_test (x v : V m) : HasDerivAt (testLine x v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

lemma deriv_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V m → E} {x} (h : DifferentiableAt ℝ f x) (v) :
    HasDerivAt (f ∘ testLine x v) (fderiv ℝ f x v) 0 := by
  have d := h.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt _ (by rw [test_zero]; exact d) (d_test x v)

variable {F : V m → V n} {g : V n → Mat n n} {X : V m → V m} {x : V m}

def induced (F : V m → V n) (X : V m → V m) (x : V m) :=
  fderiv ℝ F x (X x)

private lemma test_change (h : ContDiffAt ℝ ∞ F x) (d : DifferentiableAt ℝ X x) (v) :
    HasDerivAt
      (fun s => fderiv ℝ F (testLine x (X x) s) (testLine v (fderiv ℝ X x v) s))
      (fderiv ℝ (induced F X) x v) 0 := by
  have dd := (h.fderiv_right (show 1+1 ≤ (∞ : ℕ∞ω) by decide)).differentiableAt (by decide)
  have i : DifferentiableAt ℝ (induced F X) x := dd.clm_apply d
  have a := (deriv_test dd v).clm_apply (deriv_test d v)
  have b := (deriv_test dd (X x)).clm_apply (d_test v (fderiv ℝ X x v))
  simp only [Function.comp_apply, test_zero] at a b
  rw [(deriv_test i v).unique a, h.isSymmSndFDerivAt (by simp) v]
  exact b

lemma lie_comap (hf : ContDiffAt ℝ ∞ F x)
    (hg : ContDiffAt ℝ ∞ g (F x)) (d : DifferentiableAt ℝ X x) (v w) :
    bil (lie (Coord.pullback F g) X x) v w =
      bil (fderiv ℝ g (F x) (induced F X x)) (fderiv ℝ F x v) (fderiv ℝ F x w) +
      bil (g (F x)) (fderiv ℝ (induced F X) x v) (fderiv ℝ F x w) +
      bil (g (F x)) (fderiv ℝ F x v) (fderiv ℝ (induced F X) x w) := by
  have j := hf.jacmat (show ∞ + 1 ≤ (∞ : ℕ∞ω) by decide)
  have hc : ContDiffAt ℝ ∞ (Coord.pullback F g) x :=
    (j.matrix_transpose.matrix_mul (hg.comp _ hf)).matrix_mul j
  have one : (∞ : ℕ∞ω) ≠ 0 := by decide
  have a := hasDerivAt_bil (deriv_test (hc.differentiableAt one) (X x))
    (d_test v (fderiv ℝ X x v)) (d_test w (fderiv ℝ X x w))
  simp only [Function.comp_apply, test_zero] at a
  rw [bil_lie]
  apply a.unique
  simp only [Coord.pullback, bil_pull, jacmat_mulVec]
  have dg : HasDerivAt (g ∘ (F ∘ testLine x (X x))) (fderiv ℝ g (F x) (induced F X x)) 0 :=
    HasFDerivAt.comp_hasDerivAt _
      (by rw [Function.comp_apply, test_zero]; exact (hg.differentiableAt one).hasFDerivAt)
      (deriv_test (hf.differentiableAt one) (X x))
  simpa only [Function.comp_apply, test_zero] using
    hasDerivAt_bil dg (test_change hf d v) (test_change hf d w)

lemma lie_pullback {Y : V n → V n} (hf : ContDiffAt ℝ ∞ F x)
    (hg : ContDiffAt ℝ ∞ g (F x)) (dx : DifferentiableAt ℝ X x)
    (dy : DifferentiableAt ℝ Y (F x))
    (he : induced F X =ᶠ[𝓝 x] Y ∘ F) :
    lie (Coord.pullback F g) X x = pull (lie g Y (F x)) (jacmat F x) := by
  apply bil_ext
  intro v w
  rw [lie_comap hf hg dx, he.eq_of_nhds, Function.comp_apply, he.fderiv_eq,
    fderiv_comp _ dy (hf.differentiableAt (by decide)), bil_pull, bil_lie,
    jacmat_mulVec, jacmat_mulVec]
  rfl

lemma lie_congr {h k : V m → Mat m m} (e : h =ᶠ[𝓝 x] k) :
    lie h X x = lie k X x := by rw [lie, lie, e.eq_of_nhds, e.fderiv_eq]

private lemma smooth_vec (η : Mat n n) (hf : ContDiffAt ℝ ∞ F x)
    (hd : (pull η (jacmat F x)).det ≠ 0) (hi : ContDiffAt ℝ ∞ (induced F X) x) :
    ContDiffAt ℝ ∞ X x := by
  have j := hf.jacmat (show ∞ + 1 ≤ (∞ : ℕ∞ω) by decide)
  have c : ContDiffAt ℝ ∞ (fun y => pull η (jacmat F y)) x :=
    (j.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul j
  have b := (j.matrix_transpose.matrix_mul (contDiffAt_const (c := η))).matrix_mulVec hi
  apply ((c.matrix_inv hd).matrix_mulVec b).congr_of_eventuallyEq
  filter_upwards [c.continuousAt.matrix_det.eventually_ne hd] with y hy
  rw [induced, ← jacmat_mulVec, Matrix.mulVec_mulVec (X y),
    ← pull, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy),
    Matrix.one_mulVec]

private lemma bil_skew {η A : Mat n n} (hs : η * A = -Aᵀ * η) (v w) :
    bil η v (A *ᵥ w) = -bil η (A *ᵥ v) w := by
  rw [bil, bil, Matrix.mulVec_mulVec, hs, neg_mul, Matrix.neg_mulVec, dotProduct_neg,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- An ambient infinitesimal isometry, acting projectively along an
immersion to the null cone, gives a conformal field on the induced metric. -/
lemma lie_projective (η A : Mat n n) {c : V m → ℝ}
    (hs : η * A = -Aᵀ * η)
    (hf : ContDiffAt ℝ ∞ F x) (hc : ContDiffAt ℝ ∞ c x)
    (hd : (pull η (jacmat F x)).det ≠ 0)
    (hl : ∀ v, bil η (F x) (fderiv ℝ F x v) = 0)
    (hr : ∀ v, bil η (fderiv ℝ F x v) (F x) = 0)
    (he : induced F X =ᶠ[𝓝 x] fun y => A *ᵥ F y + c y • F y) :
    ContDiffAt ℝ ∞ X x ∧
      lie (Coord.pullback F (fun _ => η)) X x = (2 * c x) • pull η (jacmat F x) := by
  have hi : ContDiffAt ℝ ∞ (induced F X) x :=
    ((contDiffAt_const.matrix_mulVec hf).add (hc.smul hf)).congr_of_eventuallyEq he
  have hx := smooth_vec η hf hd hi
  have d (v) : fderiv ℝ (induced F X) x v =
      A *ᵥ fderiv ℝ F x v + (c x • fderiv ℝ F x v + (fderiv ℝ c x v) • F x) := by
    have a := (hf.differentiableAt (by decide)).hasFDerivAt
    have b := (hc.differentiableAt (by decide)).hasFDerivAt
    have r := ((mulVecB A).hasFDerivAt.comp x a).add (b.smul a)
    have r := r.congr_of_eventuallyEq he
    rw [r.fderiv]
    rfl
  refine ⟨hx, bil_ext fun v w => ?_⟩
  rw [lie_comap hf contDiffAt_const (hx.differentiableAt (by decide)), fderiv_const_apply,
    zero_apply, zero_bil, d v, d w]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, hl, hr,
    bil_skew hs, smul_bil, bil_pull, jacmat_mulVec]
  ring

end Lie

section CK

open _root_.Filter
open scoped Topology

lemma smooth_coeff (x : ChargeVec) : ContDiff ℝ ∞ x.coeff :=
  (contDiff_id.cos.smul contDiff_const).add (contDiff_id.sin.smul contDiff_const)

lemma cd_factor (x) : Cd cyl line ∞ (factor x) := by
  have h : Cd (line ×ᵐ flat 3) line ∞ (fun p => -(x.coeff p.1 ⬝ᵥ p.2)) :=
    (cd_iff_contDiff (line ×ᵐ flat 3) line).mpr
      ((((smooth_coeff x).comp contDiff_fst).dotProduct contDiff_snd).neg)
  unfold factor
  simpa only [Function.comp_def, sph.incl] using
    h.comp ((cd_fst reg_line).prodMk ((sph.cd_incl _).comp (cd_snd (sph.reg _ _))))

lemma isCK_ckv (x) : IsCK cyl cylMetric (ckv x) (factor x) := by
  intro e h y hy
  have h1 : IsChart cyl 1 e := h.of_le (by decide)
  let F := L ∘ e.symm
  have hf : ContDiffAt ℝ ∞ F y := cdAt_flat_iff.mp ((cd_L _).comp _ (h.symm_cdAt hy))
  have hc : ContDiffAt ℝ ∞ (factor x ∘ e.symm) y :=
    (cdAt_iff_contDiffAt (flat 3) line).mp ((cd_factor x _).comp _ (h.symm_cdAt hy))
  have d {z} (hz : z ∈ e.target) (v) : fderiv ℝ F z v =
      dL (e.symm z) (jac (flat 3) cyl e.symm z *ᵥ v) := by
    dsimp only [F]
    rw [← jac_flat_mulVec, jac_comp _ ((cd_L _).of_le (by decide)) (h1.symm_cdAt hz),
      dL, Matrix.mulVec_mulVec]
  have eq : cyl.inChart cylMetric e =ᶠ[𝓝 y] Coord.pullback F (fun _ => sig) := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    apply bil_ext; intro v w
    rw [Mfd.inChart, Mfd.pullback, Coord.pullback, bil_pull, bil_pull, jacmat_mulVec,
      jacmat_mulVec, d hz, d hz, bil_dL]
  rw [lie_congr eq, eq.eq_of_nhds]
  have hl (v) : bil sig (F y) (fderiv ℝ F y v) = 0 := by
    rw [d hy]; exact dL_orth ..
  refine lie_projective sig (gen x) (gen_skew x) hf hc ?_ hl
    (fun v => by rw [bil_sig_comm]; exact hl v) ?_
  · change (Coord.pullback F (fun _ => sig) y).det ≠ 0
    rw [← eq.eq_of_nhds, Mfd.inChart, Mfd.pullback, det_pull]
    exact mul_ne_zero (pow_ne_zero _ (h1.det_jac_symm_ne hy)) (sliced_cylMetric _).det_ne
  · filter_upwards [e.open_target.mem_nhds hy] with z hz
    have left := h1.jac_left_inv (e.map_target hz)
    rw [e.right_inv hz] at left
    rw [induced, d hz, vector, Matrix.mulVec_mulVec, left, Matrix.one_mulVec]
    dsimp only [F, Function.comp_apply]
    rw [← dL_ckv, neg_smul, neg_add_cancel_right]

end CK

theorem mkAPI : API where
  gen_mulVec := gen_mulVec
  gen_bracket := gen_bracket
  gen_drag := gen_drag
  contDiff_drag := contDiff_drag
  drag_zero := drag_zero
  drag_add := drag_add
  hasDerivAt_drag := hasDerivAt_drag
  pair_act := pair_act
  linear_act := linear_act
  contDiff_act := contDiff_act
  act_zero := act_zero
  hasDerivAt_act := hasDerivAt_act
  cd_flow := cd_flow
  cd_weight := cd_weight
  flow_zero := flow_zero
  weight_zero := weight_zero
  flow_add := flow_add
  weight_add := weight_add
  flow_neg_flow := flow_neg_flow
  flow_period := flow_period
  weight_period := weight_period
  warp := warp
  flow_ckv := flow_ckv
  vel_flow x q t := (d_path x q t).1
  hasDerivAt_weight x q t := (d_path x q t).2
  isCK_ckv := isCK_ckv

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.KV.mkAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV
