module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Geometry of the kinematics

Real matrix description and quadratic maps. We establish derivative formulas,
submersion for the tangential momentum, and some geometry used in the diamond
comparison. In particular:

* `Qua` helper API lets one obtain analyticity and algebraic derivative formulas at once
  for homogeneous quadratic maps.
* `liftTang`: a vector field varying a leg to lift an arbitrary variation of
  the tangential momentum (away from zero radial momentum).
* `tang_exists`: a future timelike covector is the momentum of some leg.
* `shear_move`: any two legs with nonzero radial momentum are related by
  a horizontal shear (with suitable velocity).
* `openDense_regPair`: regular pairs are generic.

We use the elementwise matrix norm for calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open Matrix Function _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Helpers for linear and quadratic maps

Real (bi)linearity predicates. `Qua` is the diagonal of a bilinear map, with
derivative computable by polarization. These allow mostly algebraic calculation,
while providing analyticity for free.
-/

section

variable {E F G H K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {n : ℕ∞ω}

/-- Unbundled real linearity. -/
structure Lin (f : E → F) : Prop where
  map_add : ∀ x y, f (x + y) = f x + f y
  map_smul : ∀ (t : ℝ) x, f (t • x) = t • f x

structure Bil (B : E → F → G) : Prop where
  left (y : F) : Lin (fun x ↦ B x y)
  right (x : E) : Lin (B x)

def Qua (q : E → F) : Prop :=
  ∃ B : E → E → F, Bil B ∧ ∀ x, q x = B x x

namespace Lin

variable {f : E → F}

def linear (h : Lin f) : E →ₗ[ℝ] F where
  toFun := f
  map_add' := h.map_add
  map_smul' := h.map_smul

protected theorem of_linear (L : E →ₗ[ℝ] F) : Lin L :=
  ⟨L.map_add, L.map_smul⟩

theorem map_zero (h : Lin f) : f 0 = 0 :=
  h.linear.map_zero

theorem map_sub (h : Lin f) (x y : E) : f (x - y) = f x - f y :=
  h.linear.map_sub _ _

theorem map_neg (h : Lin f) (x : E) : f (-x) = -f x :=
  h.linear.map_neg _

theorem add {g : E → F} (hf : Lin f) (hg : Lin g) : Lin (fun x ↦ f x + g x) :=
  Lin.of_linear (hf.linear + hg.linear)

theorem sub {g : E → F} (hf : Lin f) (hg : Lin g) : Lin (fun x ↦ f x - g x) :=
  Lin.of_linear (hf.linear - hg.linear)

theorem prod {g : E → G} (hf : Lin f) (hg : Lin g) : Lin (fun x ↦ (f x, g x)) :=
  Lin.of_linear (hf.linear.prod hg.linear)

theorem comp {g : F → G} (hg : Lin g) (hf : Lin f) : Lin (fun x ↦ g (f x)) :=
  Lin.of_linear (hg.linear.comp hf.linear)

protected theorem id : Lin (fun x : E ↦ x) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem fst : Lin (fun p : E × F ↦ p.1) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem snd : Lin (fun p : E × F ↦ p.2) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem const_smul (t : ℝ) : Lin (fun x : E ↦ t • x) :=
  ⟨smul_add t, smul_comm t⟩

theorem of_inverse {g : F → E} (hf : Lin f)
    (h : LeftInverse g f) (h' : RightInverse g f) : Lin g where
  map_add x y := h.injective (by rw [hf.map_add, h', h', h'])
  map_smul _ x := h.injective (by rw [hf.map_smul, h', h'])

variable [FiniteDimensional ℝ E]

def clm (h : Lin f) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap h.linear

@[simp] theorem clm_apply (h : Lin f) (x : E) : h.clm x = f x := rfl

theorem contDiff (h : Lin f) : ContDiff ℝ n f := h.clm.contDiff

theorem continuous (h : Lin f) : Continuous f := h.clm.continuous

theorem differentiable (h : Lin f) : Differentiable ℝ f := h.clm.differentiable

protected theorem d (h : Lin f) (x y : E) : fderiv ℝ f x y = f y :=
  DFunLike.congr_fun h.clm.fderiv y

end Lin

namespace Bil

variable {B : E → F → G}

theorem add_left (h : Bil B) (x y : E) (z : F) :
    B (x + y) z = B x z + B y z := (h.left _).map_add ..

theorem smul_left (h : Bil B) (t : ℝ) (x : E) (y : F) :
    B (t • x) y = t • B x y := (h.left _).map_smul ..

theorem add_right (h : Bil B) (x : E) (y z : F) :
    B x (y + z) = B x y + B x z := (h.right _).map_add ..

theorem smul_right (h : Bil B) (t : ℝ) (x : E) (y : F) :
    B x (t • y) = t • B x y := (h.right _).map_smul ..

theorem post {f : G → H} (h : Bil B) (hf : Lin f) :
    Bil (fun x y ↦ f (B x y)) :=
  ⟨fun _ ↦ hf.comp (h.left _), fun _ ↦ hf.comp (h.right _)⟩

theorem pre {f : H → E} {g : K → F} (h : Bil B) (hf : Lin f) (hg : Lin g) :
    Bil (fun x y ↦ B (f x) (g y)) :=
  ⟨fun _ ↦ (h.left _).comp hf, fun _ ↦ (h.right _).comp hg⟩

theorem add {C : E → F → G} (h : Bil B) (g : Bil C) :
    Bil (fun x y ↦ B x y + C x y) :=
  ⟨fun _ ↦ (h.left _).add (g.left _), fun _ ↦ (h.right _).add (g.right _)⟩

theorem sub {C : E → F → G} (h : Bil B) (g : Bil C) :
    Bil (fun x y ↦ B x y - C x y) :=
  ⟨fun _ ↦ (h.left _).sub (g.left _), fun _ ↦ (h.right _).sub (g.right _)⟩

theorem prod {C : E → F → H} (h : Bil B) (g : Bil C) :
    Bil (fun x y ↦ (B x y, C x y)) :=
  ⟨fun _ ↦ (h.left _).prod (g.left _), fun _ ↦ (h.right _).prod (g.right _)⟩

theorem flip (h : Bil B) : Bil (fun y x ↦ B x y) :=
  ⟨h.right, h.left⟩

theorem diag {B : E → E → F} (h : Bil B) : Qua (fun x ↦ B x x) :=
  ⟨B, h, fun _ ↦ rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem bounded (h : Bil B) : IsBoundedBilinearMap ℝ (uncurry B) :=
  isBoundedBilinearMap_of_linear
    (LinearMap.mk₂ ℝ B h.add_left h.smul_left h.add_right h.smul_right)

theorem contDiff (h : Bil B) : ContDiff ℝ n (uncurry B) :=
  h.bounded.contDiff

end Bil

namespace Qua

variable {q : E → F}

theorem repr (h : Qua q) : ∃ B, Bil B ∧ q = fun x ↦ B x x :=
  let ⟨_, hB, eq⟩ := h
  ⟨_, hB, funext eq⟩

theorem add {r : E → F} (h : Qua q) (g : Qua r) :
    Qua (fun x ↦ q x + r x) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  obtain ⟨_, hC, rfl⟩ := g.repr
  exact (hB.add hC).diag

theorem sub {r : E → F} (h : Qua q) (g : Qua r) :
    Qua (fun x ↦ q x - r x) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  obtain ⟨_, hC, rfl⟩ := g.repr
  exact (hB.sub hC).diag

theorem prod {r : E → G} (h : Qua q) (g : Qua r) :
    Qua (fun x ↦ (q x, r x)) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  obtain ⟨_, hC, rfl⟩ := g.repr
  exact (hB.prod hC).diag

theorem post {f : F → G} (h : Qua q) (hf : Lin f) : Qua (fun x ↦ f (q x)) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  exact (hB.post hf).diag

theorem pre {f : G → E} (h : Qua q) (hf : Lin f) : Qua (fun x ↦ q (f x)) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  exact (hB.pre hf hf).diag

theorem smul (h : Qua q) (t : ℝ) (x : E) : q (t • x) = t^2 • q x := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  dsimp only
  rw [hB.smul_left, hB.smul_right, smul_smul, sq]

theorem zero (h : Qua q) : q 0 = 0 := by simpa using h.smul 0 0

theorem neg (h : Qua q) (x : E) : q (-x) = q x := by simpa using h.smul (-1) x

variable [FiniteDimensional ℝ E]

theorem contDiff (h : Qua q) : ContDiff ℝ n q := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  exact hB.bounded.contDiff_comp contDiff_id contDiff_id

theorem continuous (h : Qua q) : Continuous q :=
  (h.contDiff (n := 1)).continuous

theorem differentiable (h : Qua q) : Differentiable ℝ q :=
  (h.contDiff (n := 1)).differentiable (by simp)

private theorem ddiag {B : E → E → F} (h : Bil B) (x y : E) :
    fderiv ℝ (fun x ↦ B x x) x y = B y x + B x y := by
  simpa only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] using
    (h.bounded.fderiv_comp_apply (x := x) differentiableAt_id differentiableAt_id y)

theorem d_bil (h : Qua q) : Bil (fun x y ↦ fderiv ℝ q x y) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  simp_rw [ddiag hB]
  exact hB.flip.add hB

protected theorem d (h : Qua q) (x y : E) :
    fderiv ℝ q x y = q (x + y) - (q x + q y) := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  dsimp only
  rw [ddiag hB, hB.add_left, hB.add_right, hB.add_right]
  abel

theorem d_symm (h : Qua q) (x y : E) :
    fderiv ℝ q x y = fderiv ℝ q y x := by
  rw [h.d, h.d, add_comm x y, add_comm (q x)]

theorem d_self (h : Qua q) (x : E) :
    fderiv ℝ q x x = q x + q x := by
  obtain ⟨_, hB, rfl⟩ := h.repr
  exact ddiag hB ..

theorem d_post {f : F → G} (h : Qua q) (hf : Lin f) (x y : E) :
    fderiv ℝ (fun x ↦ f (q x)) x y = f (fderiv ℝ q x y) := by
  rw [(h.post hf).d, h.d, hf.map_sub, hf.map_add]

theorem d_pre [FiniteDimensional ℝ G] {f : G → E} (h : Qua q)
    (hf : Lin f) (x y : G) :
    fderiv ℝ (fun x ↦ q (f x)) x y = fderiv ℝ q (f x) (f y) := by
  rw [(h.pre hf).d, h.d, hf.map_add]

/-- Transport differentiation along a known output identity. -/
theorem through {f : F → G} (h : Qua q) (hf : Lin f)
    (g : E → G) (eq : ∀ x, f (q x) = g x) (x y : E) :
    f (fderiv ℝ q x y) = fderiv ℝ g x y := by
  rw [← h.d_post hf, funext eq]

end Qua

end

/-! ## Common linear and bilinear operations -/

section

variable {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p]
  [NormedField R] [NormedAlgebra ℝ R]

theorem bil_dot : Bil (fun x y : m → R ↦ x ⬝ᵥ y) where
  left _ := ⟨fun _ _ ↦ add_dotProduct .., fun _ _ ↦ smul_dotProduct ..⟩
  right _ := ⟨dotProduct_add _, fun _ _ ↦ dotProduct_smul ..⟩

theorem bil_matmul : Bil (fun (x : Matrix m n R) (y : Matrix n p R) ↦ x * y) where
  left _ := ⟨fun _ _ ↦ Matrix.add_mul .., fun _ _ ↦ Matrix.smul_mul ..⟩
  right _ := ⟨Matrix.mul_add _, Matrix.mul_smul _⟩

theorem bil_mulVec : Bil (fun (x : Matrix m n R) y ↦ x *ᵥ y) where
  left _ := ⟨fun _ _ ↦ add_mulVec .., fun _ _ ↦ smul_mulVec ..⟩
  right _ := ⟨mulVec_add _, fun _ _ ↦ mulVec_smul ..⟩

theorem bil_outer : Bil (fun (x : m → R) (y : n → R) ↦ vecMulVec x y) where
  left _ := ⟨fun _ _ ↦ add_vecMulVec .., fun _ _ ↦ smul_vecMulVec ..⟩
  right _ := ⟨vecMulVec_add _, fun _ _ ↦ vecMulVec_smul ..⟩

theorem lin_transpose : Lin (fun x : Matrix m n R ↦ xᵀ) :=
  ⟨transpose_add, transpose_smul⟩

theorem bil_wedge : Bil (wedge (R := R)) := by
  constructor <;> intro <;> constructor <;> intros
  all_goals
    simp only [wedge, Pi.add_apply, Pi.smul_apply, Algebra.smul_def]
    ring

end

section

variable {R : Type*} [Field R] (x y z : Fin 2 → R) (t : R)

theorem polar_comm : polar x y = polar y x := by
  apply ext3 <;> simp only [polar, arr3_0, arr3_1, arr3_2] <;> ring

theorem polar_add : polar x (y + z) = polar x y + polar x z := by
  apply ext3 <;> simp only [polar, Pi.add_apply, arr3_0, arr3_1, arr3_2] <;> ring

theorem add_polar : polar (x + y) z = polar x z + polar y z := by
  rw [polar_comm, polar_add, polar_comm, polar_comm z y]

theorem polar_smul : polar x (t • y) = t • polar x y := by
  apply ext3 <;> simp only [polar, Pi.smul_apply, smul_eq_mul, arr3_0, arr3_1, arr3_2] <;> ring

theorem smul_polar : polar (t • x) y = t • polar x y := by
  rw [polar_comm, polar_smul, polar_comm]

end

theorem bil_polar {R : Type*} [NormedField R] [NormedAlgebra ℝ R] :
    Bil (polar (R := R)) where
  left y := ⟨fun _ _ ↦ add_polar .., fun t x ↦ by
    simpa only [algebraMap_smul] using smul_polar x y (algebraMap ℝ R t)⟩
  right x := ⟨polar_add _, fun t y ↦ by
    simpa only [algebraMap_smul] using polar_smul x y (algebraMap ℝ R t)⟩

/-! ## Real-leg momentum functions -/

theorem lin_reCol : Lin reCol :=
  ⟨reCol_add, fun _ _ ↦ reCol_smul ..⟩

theorem lin_imCol : Lin imCol :=
  ⟨imCol_add, fun _ _ ↦ imCol_smul ..⟩

theorem lin_cols : Lin cols :=
  ⟨cols_add, fun _ _ ↦ cols_smul ..⟩

theorem lin_symM : Lin symM :=
  ⟨symM_add, fun _ _ ↦ symM_smul ..⟩

theorem lin_ofMat : Lin ofMat :=
  lin_cols.of_inverse ofMat_cols cols_ofMat

theorem lin_ofCols : Lin (uncurry ofCols) :=
  (lin_reCol.prod lin_imCol).of_inverse ofCols_reCol_imCol
    (fun _ ↦ Prod.ext (reCol_ofCols ..) (imCol_ofCols ..))

theorem lin_unsymM : Lin unsymM := by
  constructor <;> intros <;> apply ext3 <;>
    simp only [unsymM, arr3_0, arr3_1, arr3_2, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> rarith

theorem lin_mirror (s : Bool) : Lin (mirror s) :=
  ⟨mirror_add _, fun _ _ ↦ mirror_smul ..⟩

theorem lin_flips (s : Signs) : Lin (flips s) :=
  ⟨flips_add _, fun _ _ ↦ flips_smul ..⟩

theorem lin_quadFlips (s : Branch) : Lin (quadFlips s) :=
  ⟨quadFlips_add _, fun _ _ ↦ quadFlips_smul ..⟩

theorem lin_leg (i : Fin 4) : Lin (leg i) := by
  fin_cases i
  · exact Lin.fst.comp Lin.fst
  · exact Lin.snd.comp Lin.fst
  · exact Lin.fst.comp Lin.snd
  · exact Lin.snd.comp Lin.snd

theorem bil_act : Bil act where
  left _ := ⟨fun _ _ ↦ add_act .., fun _ _ ↦ smul_act ..⟩
  right _ := ⟨act_add _, fun _ _ ↦ act_smul ..⟩

theorem bil_mink : Bil mink :=
  bil_dot.pre Lin.id (bil_mulVec.right _)

theorem bil_cmink : Bil cmink :=
  bil_dot.pre Lin.id (bil_mulVec.right _)

theorem qua_gram : Qua gram :=
  (bil_matmul.pre lin_cols (lin_transpose.comp lin_cols)).diag

theorem qua_rad : Qua rad :=
  (bil_wedge.pre lin_reCol lin_imCol).diag

theorem qua_tang : Qua tang := by
  rw [funext tang_eq_unsymM]
  exact qua_gram.post lin_unsymM

theorem qua_chirpPhase (m : Mat 2 2) : Qua (chirpPhase m) :=
  (bil_dot.pre Lin.id (bil_act.right m)).diag.post
    (show Lin (fun t : ℝ ↦ t / 2) by
      constructor
      · intros; rarith
      · intros; simp only [smul_eq_mul]; rarith)

theorem qua_total : Qua total :=
  (qua_tang.pre Lin.fst).add (qua_tang.pre Lin.snd)

theorem qua_depth : Qua depth :=
  (qua_rad.pre Lin.fst).add (qua_rad.pre Lin.snd)

theorem qua_balance : Qua balance :=
  (qua_total.pre Lin.fst).sub (qua_total.pre Lin.snd)

theorem qua_radial : Qua radial :=
  (qua_depth.pre Lin.fst).sub (qua_depth.pre Lin.snd)

theorem qua_fault : Qua fault :=
  qua_balance.prod qua_radial

/-! ## Single-leg derivatives -/

section

variable (a b : V 4) (m : Mat 2 2) (p : V 3)

theorem d_chirpPhase {m : Mat 2 2} (hm : m.IsSymm) :
    fderiv ℝ (chirpPhase m) a b = act m a ⬝ᵥ b := by
  rw [(qua_chirpPhase m).d]
  simp only [chirpPhase, act_add, add_dotProduct, dotProduct_add]
  rw [dot_act m a b, hm, dotProduct_comm b (act m a)]
  rarith

theorem d_tang_dot : fderiv ℝ tang a b ⬝ᵥ p = act (symM p) a ⬝ᵥ b :=
  (qua_tang.through (bil_dot.left p) _ (fun _ ↦ (chirpPhase_symM ..).symm) a b).trans
    (d_chirpPhase _ _ (symM_isSymm p))

theorem d_gram :
    fderiv ℝ gram a b = cols b * (cols a)ᵀ + cols a * (cols b)ᵀ := by
  rw [qua_gram.d]
  simp only [gram, cols_add, transpose_add, mul_add, add_mul]
  abel

theorem symM_d_tang :
    symM (fderiv ℝ tang a b) = cols b * (cols a)ᵀ + cols a * (cols b)ᵀ := by
  rw [qua_tang.through lin_symM _ symM_tang, d_gram]

theorem symM_d_tang_act :
    symM (fderiv ℝ tang a (act m a)) = m * gram a + gram a * mᵀ := by
  rw [symM_d_tang, cols_act, transpose_mul]
  simp only [gram, mul_assoc]

theorem d_rad :
    fderiv ℝ rad a b =
    wedge (reCol b) (imCol a) + wedge (reCol a) (imCol b) := by
  rw [qua_rad.d]
  simp only [rad, reCol_add, imCol_add, bil_wedge.add_left, bil_wedge.add_right]
  abel

theorem d_rad_act :
    fderiv ℝ rad a (act m a) = m.trace * rad a := by
  simp only [d_rad, reCol_act, imCol_act, mulVec, dotProduct, rad, wedge,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
  rarith

/-- Lift a tangent to momentum space; equivariant for phases and reflections. -/
def liftTang (p : V 3) (a : V 4) : V 4 :=
  (2⁻¹ : ℝ) • act (symM p * (gram a)⁻¹) a

theorem liftTang_mirror (s : Bool) :
    liftTang p (mirror s a) = mirror s (liftTang p a) := by
  simp only [liftTang, gram_mirror, act_mirror, mirror_smul]

theorem det_gram_ne {a : V 4} (h : rad a ≠ 0) : (gram a).det ≠ 0 :=
  (gram_det a).symm ▸ pow_ne_zero _ h

theorem contDiffAt_liftTang {n : ℕ∞ω} {a : V 4} (h : rad a ≠ 0) :
    ContDiffAt ℝ n (liftTang p) a :=
  (contDiffAt_const (c := (2⁻¹ : ℝ))).smul (bil_act.bounded.contDiffAt_comp
    ((contDiffAt_const (c := symM p)).matrix_mul
      (qua_gram.contDiff.contDiffAt.matrix_inv (det_gram_ne h))) contDiffAt_id)

theorem d_liftTang {a : V 4} (h : rad a ≠ 0) :
    fderiv ℝ tang a (liftTang p a) = p := by
  have hu := IsUnit.mk0 _ (det_gram_ne h)
  apply symM_injective
  rw [liftTang, map_smul, symM_smul, symM_d_tang_act, transpose_mul,
    transpose_nonsing_inv, gram_transpose, symM_transpose,
    mul_assoc, nonsing_inv_mul _ hu, mul_one,
    ← mul_assoc, mul_nonsing_inv _ hu, one_mul,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem surj_tang {a : V 4} (h : rad a ≠ 0) : Surjective (fderiv ℝ tang a) :=
  fun _ ↦ ⟨_, d_liftTang _ h⟩

end

section

variable (C D : Pr) (X Y : Quad)

theorem d_total : fderiv ℝ total C D =
    fderiv ℝ tang C.1 D.1 + fderiv ℝ tang C.2 D.2 := by
  rw [qua_total.d]
  simp only [total, qua_tang.d, Prod.fst_add, Prod.snd_add]
  abel

theorem d_depth : fderiv ℝ depth C D =
    fderiv ℝ rad C.1 D.1 + fderiv ℝ rad C.2 D.2 := by
  rw [qua_depth.d]
  simp only [depth, qua_rad.d, Prod.fst_add, Prod.snd_add]
  abel

theorem d_balance : fderiv ℝ balance X Y =
    fderiv ℝ total X.1 Y.1 - fderiv ℝ total X.2 Y.2 := by
  rw [qua_balance.d]
  simp only [balance, qua_total.d, Prod.fst_add, Prod.snd_add]
  abel

theorem d_radial : fderiv ℝ radial X Y =
    fderiv ℝ depth X.1 Y.1 - fderiv ℝ depth X.2 Y.2 := by
  rw [qua_radial.d]
  simp only [radial, qua_depth.d, Prod.fst_add, Prod.snd_add]
  abel

theorem d_fault : fderiv ℝ fault X Y =
    (fderiv ℝ balance X Y, fderiv ℝ radial X Y) :=
  Prod.ext (qua_fault.through Lin.fst balance (fun _ ↦ rfl) _ _)
    (qua_fault.through Lin.snd radial (fun _ ↦ rfl) _ _)

end

/-! ## Real polarization -/

section

variable (p q : V 3) (x y z w : V 2)

@[simp] theorem eta3_transpose : eta3ᵀ = eta3 := by simp [eta3]
@[simp] theorem ceta3_transpose : ceta3ᵀ = ceta3 := by simp [ceta3]

@[simp] theorem eta3_mul_self : eta3 * eta3 = 1 := by
  rw [eta3, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  apply ext3 <;> simp

@[simp] theorem ceta3_mul_self : ceta3 * ceta3 = 1 := by
  rw [ceta3, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  apply ext3 <;> simp

theorem mink_comm : mink p q = mink q p := by
  rw [mink_def, mink_def]; rarith

theorem cmink_def (p q : CV 3) :
    cmink p q = - (p 0 * q 0) + p 1 * q 1 + p 2 * q 2 := by
  simp only [cmink, dotProduct, ceta3, Fin.sum_univ_three, mulVec_diagonal,
    arr3_0, arr3_1, arr3_2]
  ring

theorem cmink_comm (p q : CV 3) : cmink p q = cmink q p := by
  rw [cmink_def, cmink_def]; ring

theorem mink_polar : mink (polar x y) (polar z w) =
    - (wedge x z * wedge y w + wedge x w * wedge y z) / 4 := by
  simp only [mink_def, polar, arr3_0, arr3_1, arr3_2, wedge]; rarith

theorem cmink_polar (x y z w : CV 2) : cmink (polar x y) (polar z w) =
    - (wedge x z * wedge y w + wedge x w * wedge y z) / 4 := by
  simp only [cmink_def, polar, arr3_0, arr3_1, arr3_2, wedge]; ring

theorem symM_polar_self : symM (polar x x) = vecMulVec x x := by
  apply mat2_ext <;>
    simp only [polar, symM, of_apply, arr2_0, arr2_1, arr3_0, arr3_1, arr3_2,
      vecMulVec_apply] <;> rarith

theorem polar_dot : polar x y ⬝ᵥ p = (x ⬝ᵥ symM p *ᵥ y) / 2 := by
  simp only [polar, symM, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    arr2_0, arr2_1, arr3_0, arr3_1, arr3_2, of_apply]; rarith

end

section

variable {R : Type*} [CommRing R] (x y : Fin 2 → R)

theorem wedge_comm : wedge x y = -wedge y x := by
  unfold wedge; ring

@[simp] theorem wedge_self : wedge x x = 0 := by
  unfold wedge; ring

theorem wedge_mulVec (m : Matrix (Fin 2) (Fin 2) R) :
    wedge (m *ᵥ x) (m *ᵥ y) = m.det * wedge x y := by
  simp only [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

end

/-! ## Realizing future timelike covectors -/

theorem tang_exists {p : V 3} (h : minkSq p < 0) (hp : p 0 ≤ 0) :
    ∃ a : V 4, tang a = p ∧ 0 < rad a := by
  let x := Real.sqrt (-p 0 + p 1)
  let d := Real.sqrt (-minkSq p)
  have hd : 0 < d := Real.sqrt_pos.mpr (neg_pos.mpr h)
  have hd2 : d^2 = -minkSq p := Real.sq_sqrt (neg_pos.mpr h).le
  rw [minkSq, mink_def] at h hd2
  have hx0 : 0 < -p 0 + p 1 := by
    by_contra! hn
    have : 0 ≤ -p 0 - p 1 := by rarith [hp, hn]
    rarith [hn * this, h, sq_nonneg (p 2)]
  have hx : x^2 = -p 0 + p 1 := Real.sq_sqrt hx0.le
  have hx' : x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  let y := p 2 / x
  let z := d / x
  have hy : y * x = p 2 := div_mul_cancel₀ _ hx'
  have hz : z * x = d := div_mul_cancel₀ _ hx'
  have hs : y^2 + z^2 = -p 0 - p 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hx')
    rw [add_mul, ← mul_pow, ← mul_pow, hy, hz, hd2, hx]
    rarith
  refine ⟨ofCols (arr2 x y) (arr2 0 z), ?_, ?_⟩
  · apply ext3 <;>
      simp only [tang, reCol_ofCols, imCol_ofCols, Pi.add_apply, polar, arr2_0, arr2_1,
        arr3_0, arr3_1, arr3_2] <;> rarith [hx, hy, hs]
  · simp only [rad, reCol_ofCols, imCol_ofCols, wedge, arr2_0, arr2_1]
    rarith [hz, hd]

/-! ## Symmetric factorization and shears

A momentum-space move used to compare forward symbols.
-/

private theorem symm_equation (a b c d : ℝ) :
    ∃ x y z : ℝ, a * y + b * z = c * x + d * y ∧ x * z - y * y ≠ 0 := by
  by_cases hb : b ≠ 0
  · exact ⟨0, 1, (d - a) / b, by rarith [div_mul_cancel₀ (d - a) hb], by simp⟩
  by_cases hc : c ≠ 0
  · exact ⟨(a - d) / c, 1, 0, by rarith [div_mul_cancel₀ (a - d) hc], by simp⟩
  push Not at hb hc
  exact ⟨1, 0, 1, by simp [hb, hc], by simp⟩

theorem isSymm2 {R : Type*} {m : Matrix (Fin 2) (Fin 2) R}
    (h : m 0 1 = m 1 0) : m.IsSymm :=
  mat2_ext rfl h.symm h rfl

theorem symm_factor (m : Mat 2 2) :
    ∃ H T : Mat 2 2, H.IsSymm ∧ T.IsSymm ∧ T.det ≠ 0 ∧ H * T = m := by
  obtain ⟨x, y, z, he, hd⟩ := symm_equation (m 0 0) (m 0 1) (m 1 0) (m 1 1)
  let n := of (arr2 (arr2 x y) (arr2 y z))
  have hn : n.det ≠ 0 := by rw [det_fin_two]; exact hd
  refine ⟨m * n, n⁻¹, isSymm2 ?_, (isSymm2 rfl).inv, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact he
  · rw [det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hn
  · exact mul_nonsing_inv_cancel_right n m (IsUnit.mk0 _ hn)

theorem inv_act_self {m : Mat 2 2} (h : m.det ≠ 0) (a : V 4) :
    act m⁻¹ (act m a) = a := by
  rw [← mul_act, nonsing_inv_mul _ (IsUnit.mk0 _ h), one_act]

theorem shear_neg {T : Mat 2 2} (hs : T.IsSymm) (h : T.det ≠ 0) (a : V 4) :
    ∃ H : Mat 2 2, H.IsSymm ∧ a + act H (act T a) = -a := by
  refine ⟨-(T⁻¹ + T⁻¹), (hs.inv.add hs.inv).neg, ?_⟩
  have hn : ∀ (m : Mat 2 2) b, act (-m) b = -act m b :=
    fun _ _ ↦ (bil_act.left _).map_neg _
  rw [hn, add_act, inv_act_self h]; abel

theorem shear_move {a b : V 4} (ha : rad a ≠ 0) (hb : rad b ≠ 0) :
    ∃ ξ : V 4, rad ξ ≠ 0 ∧ ∃ H T U : Mat 2 2, H.IsSymm ∧ T.IsSymm ∧ U.IsSymm ∧
      act T a = ξ ∧ act U b = ξ ∧ a + act H ξ = b := by
  obtain ⟨H, T, hs, ht, hd, he⟩ :=
    symm_factor ((cols b - cols a) * (cols a)⁻¹)
  let ξ := act T a
  have hr : rad ξ ≠ 0 := by
    rw [show ξ = act T a from rfl, rad_act]; exact mul_ne_zero hd ha
  have hmove : a + act H ξ = b := by
    have hu : IsUnit (cols a).det := by rw [det_cols]; exact IsUnit.mk0 _ ha
    apply cols_injective
    rw [cols_add, show ξ = act T a from rfl, ← mul_act, he, cols_act,
      mul_assoc, nonsing_inv_mul _ hu, mul_one]
    abel
  have hb' : act (T⁻¹ + H) ξ = b := by
    have h1 : act T⁻¹ ξ = a := inv_act_self hd _
    rw [add_act, h1, hmove]
  rw [← hb', rad_act] at hb
  refine ⟨ξ, hr, H, T, (T⁻¹ + H)⁻¹, hs, ht, (ht.inv.add hs).inv, rfl, ?_, hmove⟩
  rw [← hb', inv_act_self (left_ne_zero_of_mul hb)]

/-! ## Regular pairs: open dense locus -/

structure OpenDense {E : Type*} [TopologicalSpace E] (p : E → Prop) : Prop where
  isOpen : IsOpen {x | p x}
  dense : Dense {x | p x}

section

variable {E : Type*} [TopologicalSpace E] {p q : E → Prop}

theorem OpenDense.and (hp : OpenDense p) (hq : OpenDense q) :
    OpenDense (fun x ↦ p x ∧ q x) :=
  ⟨hp.isOpen.inter hq.isOpen, hp.dense.inter_of_isOpen_left hq.dense hp.isOpen⟩

theorem OpenDense.exists_mem [Nonempty E] (hp : OpenDense p) : ∃ x, p x :=
  hp.dense.nonempty

theorem OpenDense.iff (hp : OpenDense p) (he : ∀ x, p x ↔ q x) : OpenDense q :=
  (funext (fun x ↦ propext (he x))) ▸ hp

end

theorem openDense_ne {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} (hf : ContDiff ℝ ω f) (hg : ContDiff ℝ ω g)
    (h : ∃ x, f x ≠ g x) : OpenDense (fun x ↦ f x ≠ g x) where
  isOpen := isOpen_ne_fun hf.continuous hg.continuous
  dense := by
    obtain ⟨x, hx⟩ := h
    rw [dense_iff_inter_open]
    rintro s hs ⟨z, hz⟩
    by_contra h
    have he : f =ᶠ[𝓝 z] g := by
      filter_upwards [hs.mem_nhds hz] with y hy
      by_contra hy'
      exact h ⟨y, hy, hy'⟩
    exact hx (congrFun (hf.analyticOnNhd.eq_of_eventuallyEq hg.analyticOnNhd he) x)

section

@[simp] theorem rad_zero : rad 0 = 0 := qua_rad.zero
@[simp] theorem tang_zero : tang 0 = 0 := qua_tang.zero

theorem ne_zero_of_rad {a : V 4} (h : rad a ≠ 0) : a ≠ 0 := by
  rintro rfl; exact h rad_zero

theorem tang_energy_neg {a : V 4} (h : a ≠ 0) : tang a 0 < 0 := by
  have hp : 0 < a ⬝ᵥ a :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ ↦ mul_self_nonneg _))
      (Ne.symm (dotProduct_self_eq_zero.not.mpr h))
  rarith [tang_energy a, hp]

@[simp] theorem tang_eq_zero {a : V 4} : tang a = 0 ↔ a = 0 := by
  constructor
  · intro he
    by_contra h
    exact (tang_energy_neg h).ne (congrFun he 0)
  · rintro rfl; exact tang_zero

theorem rad_ofMat : ∀ m, rad (ofMat m) = m.det := by
  intro m; rw [← det_cols, cols_ofMat]

theorem openDense_rad : OpenDense (fun a ↦ rad a ≠ 0) :=
  openDense_ne qua_rad.contDiff contDiff_const
    ⟨ofMat 1, by rw [rad_ofMat, det_one]; exact one_ne_zero⟩

theorem openDense_tang (p : V 3) : OpenDense (fun a ↦ tang a ≠ p) := by
  apply openDense_ne qua_tang.contDiff contDiff_const
  by_cases hp : p = 0
  · obtain ⟨a, ha⟩ := openDense_rad.exists_mem
    exact ⟨a, by rw [hp, Ne, tang_eq_zero]; exact ne_zero_of_rad ha⟩
  · exact ⟨0, by rw [tang_zero]; exact Ne.symm hp⟩

theorem openDense_regPair : OpenDense RegPair := by
  obtain ⟨a, ha⟩ := openDense_rad.exists_mem
  obtain ⟨b, hb⟩ := (openDense_tang (tang a)).exists_mem
  have h₁ : OpenDense (fun C : Pr ↦ rad C.1 ≠ 0) :=
    openDense_ne (qua_rad.pre Lin.fst).contDiff contDiff_const ⟨(a,a), ha⟩
  have h₂ : OpenDense (fun C : Pr ↦ rad C.2 ≠ 0) :=
    openDense_ne (qua_rad.pre Lin.snd).contDiff contDiff_const ⟨(a,a), ha⟩
  have hn : OpenDense (fun C : Pr ↦ tang C.1 ≠ tang C.2) :=
    openDense_ne (qua_tang.pre Lin.fst).contDiff (qua_tang.pre Lin.snd).contDiff ⟨(b,a), hb⟩
  exact (h₁.and (h₂.and hn)).iff (fun _ ↦
    ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.fst, h.snd, h.ne⟩⟩)

theorem reg_pair_bridge {a b : V 4} (ha : rad a ≠ 0) (hb : rad b ≠ 0) :
    ∃ c, RegPair (c,a) ∧ RegPair (c,b) := by
  obtain ⟨c, hc, hc₁, hc₂⟩ :=
    (openDense_rad.and ((openDense_tang (tang a)).and
      (openDense_tang (tang b)))).exists_mem
  exact ⟨c, ⟨hc, ha, hc₁⟩, ⟨hc, hb, hc₂⟩⟩

theorem abs_rad_eq {a b : V 4} (he : tang a = tang b) : |rad a| = |rad b| := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs,
    ← gram_det, ← gram_det, (tang_eq_iff ..).mp he]

end

/-! ## Forward pairs -/

section

variable {C D E : Pr}

@[refl] theorem IsForward.refl (C : Pr) : IsForward C C := .inl ⟨rfl, rfl⟩

@[symm] theorem IsForward.symm : IsForward C D → IsForward D C
  | .inl h => .inl ⟨h.1.symm, h.2.symm⟩
  | .inr h => .inr ⟨h.2.symm, h.1.symm⟩

theorem IsForward.trans : IsForward C D → IsForward D E → IsForward C E
  | .inl h, .inl k => .inl ⟨h.1.trans k.1, h.2.trans k.2⟩
  | .inl h, .inr k => .inr ⟨h.1.trans k.1, h.2.trans k.2⟩
  | .inr h, .inl k => .inr ⟨h.1.trans k.2, h.2.trans k.1⟩
  | .inr h, .inr k => .inl ⟨h.1.trans k.2, h.2.trans k.1⟩

theorem isForward_swap (C : Pr) : IsForward C C.swap := .inr ⟨rfl, rfl⟩

theorem isForward_flips (C : Pr) (s : Signs) : IsForward C (flips s C) :=
  .inl ⟨(tang_mirror ..).symm, (tang_mirror ..).symm⟩

theorem RegPair.of_forward (h : RegPair C) (hf : IsForward C D) : RegPair D := by
  rcases hf with (⟨h1, h2⟩|⟨h1, h2⟩)
  · constructor
    · rw [← abs_ne_zero, ← abs_rad_eq h1, abs_ne_zero]; exact h.fst
    · rw [← abs_ne_zero, ← abs_rad_eq h2, abs_ne_zero]; exact h.snd
    · rw [← h1, ← h2]; exact h.ne
  · constructor
    · rw [← abs_ne_zero, ← abs_rad_eq h2, abs_ne_zero]; exact h.snd
    · rw [← abs_ne_zero, ← abs_rad_eq h1, abs_ne_zero]; exact h.fst
    · rw [← h1, ← h2]; exact h.ne.symm

theorem RegPair.swap (h : RegPair C) : RegPair C.swap := h.of_forward (isForward_swap C)

theorem RegPair.flips (h : RegPair C) (s : Signs) : RegPair (flips s C) :=
  h.of_forward (isForward_flips C s)

theorem isClosed_forward : IsClosed forward := by
  have hij (i j : Fin 4) : IsClosed {X | tang (leg i X) = tang (leg j X)} :=
    isClosed_eq (qua_tang.pre (lin_leg i)).continuous (qua_tang.pre (lin_leg j)).continuous
  exact ((hij 0 2).inter (hij 1 3)).union ((hij 0 3).inter (hij 1 2))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree
