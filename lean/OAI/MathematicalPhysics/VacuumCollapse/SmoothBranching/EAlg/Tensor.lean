module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.WaveJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Einstein operator: fiber algebra

Packed symmetric-tensor notation (`Ten ℝ`), dot product and duality. Raising and lowering,
divergence on densities, the diffeomorphism generator, the DeWitt form. Also definitions
of the Einstein Euler-Lagrange expression and its symbol as needed in Ma2.1 and elsewhere.
In particular we prove here the fiberwise linear algebra behind extension of `p l⁻¹`:
we give explicit formulas adapted to the pure gauge subspace, rather than working with
local Schur complements. The geometric interpretation, etc., will come separately.

All tensors here are in a single spacetime chart. The formulas are analytic on their natural
domains (we give `ContDiffAt` composition lemmas for any order). Assume nondegeneracy
`(mat g).det ≠ 0` as needed. We don't assume time slicing or even signature in this file.

See also: `WJ` for jets; the manifold files for geometric operators on open sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix SmoothAt TensorRing.Gen

open Matrix WJ
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {x : E}

/-! ## Matrix conventions -/

section
variable {ι κ : Type*} {K : Type*} [CommSemiring K]

/-- Matrix formed by sampling on basis vectors. -/
def samples [DecidableEq κ] (f : (κ → K) → (ι → K)) : Matrix ι κ K :=
  of fun i j => f (Pi.single j 1) i

theorem samples_mulVec [DecidableEq κ] [Fintype κ] (f : (κ → K) → (ι → K))
    (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (r : K) a, f (r • a) = r • f a) (x : κ → K) :
    samples f *ᵥ x = f x := by
  let l : (κ → K) →ₗ[K] ι → K := ⟨⟨f, ha⟩, hs⟩
  have : l.toMatrix' = samples f := Matrix.ext (l.toMatrix'_apply)
  rw [← this, LinearMap.toMatrix'_mulVec]
  rfl

theorem ext_mulVec [Fintype κ] {A B : Matrix ι κ K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  exact Matrix.ext_of_mulVec_single fun _ => h _

theorem ext_dot [Fintype κ] {v w : κ → K} (h : ∀ z, v ⬝ᵥ z = w ⬝ᵥ z) : v = w := by
  classical
  funext i
  rw [← dotProduct_single_one v i, h, dotProduct_single_one]

variable [Fintype ι] [Fintype κ]

theorem dot_mv (v : ι → K) (A : Matrix ι κ K) (w : κ → K) :
    v ⬝ᵥ (A *ᵥ w) = (Aᵀ *ᵥ v) ⬝ᵥ w := by
  rw [dotProduct_mulVec, mulVec_transpose]

theorem mv_dot (A : Matrix ι κ K) (v : κ → K) (w : ι → K) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dot_mv, transpose_transpose]

theorem sym_of_dot {A : Matrix ι ι K}
    (h : ∀ v w, (A *ᵥ v) ⬝ᵥ w = (A *ᵥ w) ⬝ᵥ v) : A.IsSymm :=
  ext_mulVec fun v => ext_dot fun w => by rw [← dot_mv, dotProduct_comm, h]

theorem reassemble {A : Type*} [AddCommMonoid A] [Module K A] [DecidableEq κ]
    (f : (κ → K) → A)
    (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (r : K) a, f (r • a) = r • f a) (x : κ → K) :
    ∑ i, x i • f (Pi.single i 1) = f x := by
  let l : (κ → K) →ₗ[K] A := ⟨⟨f, ha⟩, hs⟩
  change ∑ i, x i • l (Pi.single i 1) = l x
  simp_rw [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

theorem samples_cd [DecidableEq κ] {f : E → (κ → ℝ) → (ι → ℝ)}
    (hf : ∀ v, ContDiffAt ℝ n (fun y => f y v) x) :
    ContDiffAt ℝ n (fun y => samples (f y)) x :=
  contDiffAt_matrix.mpr fun _ _ => contDiffAt_pi.mp (hf _) _

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K] {A : Matrix ι ι K}

theorem det_ne (h : ∀ x, A *ᵥ x = 0 → x = 0) : A.det ≠ 0 := by
  rintro hd
  obtain ⟨x, hx, e⟩ := exists_mulVec_eq_zero_iff.mpr hd
  exact hx (h _ e)

theorem mul_inv_mat (h : A.det ≠ 0) : A * A⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

theorem inv_mul_mat (h : A.det ≠ 0) : A⁻¹ * A = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)

theorem mv_inv (h : A.det ≠ 0) (v) : A *ᵥ A⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_inv_mat h, one_mulVec]

theorem inv_mv (h : A.det ≠ 0) (v) : A⁻¹ *ᵥ A *ᵥ v = v := by
  rw [mulVec_mulVec, inv_mul_mat h, one_mulVec]

theorem mv_inj (h : A.det ≠ 0) : Function.Injective A.mulVec :=
  Function.LeftInverse.injective (inv_mv h)

end

theorem gram_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} (h : Function.Injective A.mulVec) :
    (Aᵀ * A).det ≠ 0 := by
  refine det_ne fun v e => h ?_
  rw [mulVec_zero]
  apply dotProduct_self_eq_zero.mp
  rw [mv_dot, mulVec_mulVec, e, dotProduct_zero]

/-! ## Algebraic metric operations -/

def sharp (g : G) : G := ten (mat g)⁻¹

def dvol (g : G) : ℝ := Real.sqrt |(mat g).det|

def dens (g : G) : G := dvol g • dualTen (mat g)⁻¹

def tr (g h : G) : ℝ := dualTen (mat g)⁻¹ ⬝ᵥ h

def rev (g h : G) : G := h - (tr g h / 2) • g

/-- Raise both indices, multiply by volume, express in dual coordinates. -/
def raise (g : G) : N :=
  samples fun h => dvol g • dualTen ((mat g)⁻¹ * mat h * (mat g)⁻¹)

/-- Four-dimensional DeWitt form, including a factor of 1/2. -/
def dewitt (g : G) : N :=
  samples fun h => (2⁻¹ : ℝ) • (raise g *ᵥ rev g h)

/-- Matrix of linear pullback (both slots). -/
def pullMat (S : M) : N :=
  samples fun h => ten (Sᵀ * mat h * S)

theorem mat_sharp (g : G) : mat (sharp g) = (mat g)⁻¹ :=
  mat_ten_of_isSymm (isSymm_mat g).inv

theorem tr_eq (g h : G) : tr g h = ∑ i, ∑ j, (mat g)⁻¹ i j * h (ix i j) :=
  dualTen_dot _ _

theorem tr_trace (g h : G) : tr g h = trace ((mat g)⁻¹ * mat h) := by
  simp only [tr_eq, trace, diag_apply, mul_apply, mat_apply]
  tensor_ring [apply_ix_swap h]

variable {g : G}

theorem dvol_pos (hg : (mat g).det ≠ 0) : 0 < dvol g :=
  Real.sqrt_pos_of_pos (abs_pos.mpr hg)

theorem dens_dot (g h : G) : dens g ⬝ᵥ h = dvol g * tr g h :=
  smul_dotProduct ..

theorem tr_self (hg : (mat g).det ≠ 0) : tr g g = 4 := by
  rw [tr_trace, inv_mul_mat hg, trace_one, Fintype.card_fin]
  norm_num

theorem tr_rev (hg : (mat g).det ≠ 0) (h) : tr g (rev g h) = -tr g h := by
  rw [tr, rev, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← tr, ← tr, tr_self hg]
  ring

theorem rev_rev (hg : (mat g).det ≠ 0) (h) : rev g (rev g h) = h := by
  rw [rev, tr_rev hg, rev, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem rev_add (g h k : G) : rev g (h + k) = rev g h + rev g k := by
  rw [rev, rev, rev, tr, dotProduct_add, add_div, add_smul, add_sub_add_comm]
  rfl

theorem rev_smul (g : G) (r : ℝ) (h : G) : rev g (r • h) = r • rev g h := by
  rw [rev, rev, smul_sub, tr, dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_smul]
  rfl

theorem raise_mulVec (g h : G) :
    raise g *ᵥ h = dvol g • dualTen ((mat g)⁻¹ * mat h * (mat g)⁻¹) := by
  apply samples_mulVec
  · intro a b
    rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add, smul_add]
  · intro r a
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_comm]

theorem raise_self (hg : (mat g).det ≠ 0) : raise g *ᵥ g = dens g := by
  rw [raise_mulVec, inv_mul_mat hg, one_mul]
  rfl

theorem dewitt_mulVec (g h : G) :
    dewitt g *ᵥ h = (2⁻¹ : ℝ) • (raise g *ᵥ rev g h) := by
  apply samples_mulVec
  · intro a b
    rw [rev_add, mulVec_add, smul_add]
  · intro r a
    rw [rev_smul, mulVec_smul, smul_comm]

theorem pullMat_mulVec (S : M) (h : G) :
    pullMat S *ᵥ h = ten (Sᵀ * mat h * S) := by
  apply samples_mulVec
  · intro a b
    rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
  · intro r a
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul]

theorem mat_pullMat (S : M) (h : G) :
    mat (pullMat S *ᵥ h) = Sᵀ * mat h * S := by
  rw [pullMat_mulVec]
  apply mat_ten_of_isSymm
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, (isSymm_mat h).eq,
    transpose_transpose, mul_assoc]

theorem pullMat_mul (S T : M) : pullMat (S * T) = pullMat T * pullMat S := by
  refine ext_mulVec fun h => mat_injective ?_
  rw [← mulVec_mulVec, mat_pullMat, mat_pullMat, mat_pullMat, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem pullMat_one : pullMat 1 = 1 := by
  refine ext_mulVec fun h => mat_injective ?_
  rw [mat_pullMat, transpose_one, one_mul, mul_one, one_mulVec]

theorem pullMat_det {S : M} (hS : S.det ≠ 0) : (pullMat S).det ≠ 0 :=
  det_ne_zero_of_left_inverse <| show pullMat S⁻¹ * pullMat S = 1 by
    rw [← pullMat_mul, mul_inv_mat hS, pullMat_one]

theorem dualMat_raise (g h : G) :
    dualMat (raise g *ᵥ h) = dvol g • ((mat g)⁻¹ * mat h * (mat g)⁻¹) := by
  rw [raise_mulVec, map_smul, dualMat_dualTen_of_isSymm]
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, (isSymm_mat g).inv.eq,
    (isSymm_mat h).eq, mul_assoc]

theorem raise_sym (g : G) : (raise g).IsSymm := by
  refine sym_of_dot fun h k => ?_
  rw [dot_eq_sum, dot_eq_sum, dualMat_raise, dualMat_raise]
  simp only [Matrix.smul_apply, mul_apply, mat_apply]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem dewitt_dot (hg : (mat g).det ≠ 0) (h k : G) :
    (dewitt g *ᵥ h) ⬝ᵥ k =
      ((raise g *ᵥ h) ⬝ᵥ k - dvol g * (tr g h * tr g k / 2)) / 2 := by
  rw [dewitt_mulVec, rev, mulVec_sub, mulVec_smul, raise_self hg, smul_dotProduct,
    sub_dotProduct, smul_dotProduct, dens_dot, smul_eq_mul, smul_eq_mul]
  ring

theorem dewitt_sym (hg : (mat g).det ≠ 0) : (dewitt g).IsSymm := by
  refine sym_of_dot fun h k => ?_
  rw [dewitt_dot hg, dewitt_dot hg, mul_comm (tr g h), mv_dot, (raise_sym g).eq,
    dotProduct_comm h]

theorem raise_det (hg : (mat g).det ≠ 0) : (raise g).det ≠ 0 := by
  apply det_ne
  intro h he
  have e := dualMat_raise g h
  rw [he, map_zero] at e
  have e' := (smul_eq_zero.mp e.symm).resolve_left (dvol_pos hg).ne'
  have m := congrArg (fun z => mat g * (z * mat g)) e'
  rw [Matrix.mul_assoc _ (mat g)⁻¹ (mat g), inv_mul_mat hg, mul_one, ← Matrix.mul_assoc,
    mul_inv_mat hg, one_mul, zero_mul, mul_zero] at m
  exact mat_injective (m.trans (map_zero mat).symm)

theorem dewitt_det (hg : (mat g).det ≠ 0) : (dewitt g).det ≠ 0 := by
  apply det_ne
  intro h he
  rw [dewitt_mulVec] at he
  have z : rev g h = 0 := mv_inj (raise_det hg) <| by
    rw [mulVec_zero]
    exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero two_ne_zero)
  rw [← rev_rev hg h, z]
  rw [rev, tr, dotProduct_zero, zero_div, zero_smul, sub_zero]

theorem sharp_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => sharp (g y)) x := by
  unfold sharp
  smooth_at
  exact h

theorem sqrt_abs_cd {f : E → ℝ} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) :
    ContDiffAt ℝ n (fun y => Real.sqrt |f y|) x := by
  apply ContDiffAt.sqrt
  · simp only [← Real.sqrt_sq_eq_abs]
    exact (hf.pow 2).sqrt (pow_ne_zero _ h)
  · exact (abs_pos.mpr h).ne'

theorem dvol_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => dvol (g y)) x := by
  unfold dvol
  smooth_at [sqrt_abs_cd]
  exact h

theorem dens_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => dens (g y)) x := by
  unfold dens
  smooth_at [dvol_cd]
  exact h

theorem tr_cd {g : E → G} {k : E → G}
    (hg : ContDiffAt ℝ n g x) (hk : ContDiffAt ℝ n k x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => tr (g y) (k y)) x := by
  unfold tr
  smooth_at
  exact h

theorem rev_cd {g : E → G} {k : E → G}
    (hg : ContDiffAt ℝ n g x) (hk : ContDiffAt ℝ n k x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => rev (g y) (k y)) x := by
  unfold rev
  smooth_at [tr_cd]
  exact h

theorem raise_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => raise (g y)) x := by
  unfold raise
  smooth_at [samples_cd, dvol_cd]
  exact h

theorem dewitt_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => dewitt (g y)) x := by
  unfold dewitt
  smooth_at [samples_cd, raise_cd, rev_cd]
  exact h

theorem pullMat_cd {S : E → M}
    (hS : ContDiffAt ℝ n S x) :
    ContDiffAt ℝ n (fun y => pullMat (S y)) x := by
  unfold pullMat
  smooth_at [samples_cd]

theorem dvol_diff (hg : (mat g).det ≠ 0) : DifferentiableAt ℝ dvol g :=
  (dvol_cd (n := 1) contDiffAt_id hg).differentiableAt (by decide)

theorem fderiv_dvol (hg : (mat g).det ≠ 0) (h) :
    fderiv ℝ dvol g h = (dens g ⬝ᵥ h) / 2 := by
  rw [dens_dot, tr_trace]
  have fourth (k) : dvol k ^ 4 = (mat k).det ^ 2 := by
    change dvol k ^ (2 * 2) = _
    rw [dvol, pow_mul, Real.sq_sqrt (abs_nonneg _), sq_abs]
  have hd := (differentiable_det (mat g)).hasFDerivAt.comp g mat.hasFDerivAt
  have e : fderiv ℝ (fun k => dvol k ^ 4) g h =
      fderiv ℝ (fun k => (det ∘ mat) k ^ 2) g h := by
    simp only [fourth, Function.comp_apply]
  rw [fderiv_fun_pow _ (dvol_diff hg), fderiv_fun_pow _ hd.differentiableAt,
    hd.fderiv, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, fderiv_det_apply_of_ne_zero hg] at e
  apply alg (dvol_pos hg) (fourth g)
  simpa only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, show 2 - 1 = 1 from rfl,
    show 4 - 1 = 3 from rfl, pow_one, Function.comp_apply] using e
where
  alg {v d t z : ℝ} (hv : 0 < v) (h : v ^ 4 = d ^ 2) (e : 4 * v ^ 3 * z = 2 * d * (d * t)) :
      z = v * t / 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hv.ne')
    linear_combination e / 4 - t * h / 2

theorem fderiv_dens (hg : (mat g).det ≠ 0) (h) :
    fderiv ℝ dens g h = (-2 : ℝ) • (dewitt g *ᵥ h) := by
  have hi := (differentiableAt_matrix_inv hg).hasFDerivAt.comp g mat.hasFDerivAt
  have hd := (dvol_diff hg).hasFDerivAt.smul (dualTen.hasFDerivAt.comp g hi)
  calc
    _ = dvol g • dualTen (fderiv ℝ (·⁻¹) (mat g) (mat h)) +
        fderiv ℝ dvol g h • dualTen (mat g)⁻¹ := DFunLike.congr_fun hd.fderiv h
    _ = _ := by
      rw [fderiv_matrix_inv hg, fderiv_dvol hg, dens_dot, dewitt_mulVec, rev, mulVec_sub,
        mulVec_smul, raise_self hg, raise_mulVec, dens, map_neg]
      module

/-! ## Gauge symbol and Lorenz contraction -/

/-- Symbol of the diffeomorphism generator on covectors. -/
def symGauge (ζ : X) : Mat 10 4 :=
  samples fun v => ten (of fun i j => 2 * ζ i * v j)

/-- Contract trace reversal with raised momentum. -/
def lorenz (g : G) (ζ : X) : Mat 4 10 :=
  samples fun h => mat (rev g h) *ᵥ (mat g)⁻¹ *ᵥ ζ

def quadChar (g : G) (ζ : X) : ℝ :=
  ζ ⬝ᵥ ((mat g)⁻¹ *ᵥ ζ)

/-- Principal part of divergence; selects an index of the dual matrix. -/
def q (i : Ix) : Mat 4 10 :=
  (2⁻¹ : ℝ) • (symGauge (Pi.single i 1))ᵀ

theorem symGauge_mulVec (ζ v : X) :
    symGauge ζ *ᵥ v = ten (of fun i j => 2 * ζ i * v j) := by
  apply samples_mulVec
  · intro a b
    rw [← map_add]
    exact congrArg ten (Matrix.ext fun i j => mul_add _ (a j) (b j))
  · intro r a
    rw [← map_smul]
    exact congrArg ten (Matrix.ext fun i j => mul_left_comm _ r (a j))

theorem symGauge_ix (ζ v : X) (i j : Ix) :
    (symGauge ζ *ᵥ v) (ix i j) = ζ i * v j + ζ j * v i := by
  rw [symGauge_mulVec, ten_ix, of_apply, of_apply]
  ring

theorem symGauge_comm (ζ v : X) :
    symGauge ζ *ᵥ v = symGauge v *ᵥ ζ := by
  refine ten_ext fun i j => ?_
  rw [symGauge_ix, symGauge_ix]
  ring

theorem symGauge_add (ζ η : X) : symGauge (ζ + η) = symGauge ζ + symGauge η := by
  refine ext_mulVec fun v => ?_
  rw [symGauge_comm, mulVec_add, symGauge_comm v, symGauge_comm v, add_mulVec]

theorem symGauge_smul (r : ℝ) (ζ : X) : symGauge (r • ζ) = r • symGauge ζ := by
  refine ext_mulVec fun v => ?_
  rw [symGauge_comm, mulVec_smul, symGauge_comm v, smul_mulVec]

theorem symGauge_inj {ζ : X} (h : ζ ≠ 0) : Function.Injective (symGauge ζ).mulVec := by
  obtain ⟨i, hi⟩ : ∃ i, ζ i ≠ 0 := by
    by_contra! he
    exact h (funext he)
  intro v w e
  have e' (j) := congrFun e (ix i j)
  simp only [symGauge_ix] at e'
  have ei : v i = w i := by
    apply mul_left_cancel₀ hi
    linear_combination e' i / 2
  funext j
  apply mul_left_cancel₀ hi
  rw [← add_left_inj (ζ j * w i), ← e', ei]

theorem transpose_symGauge_mulVec (ζ : X) (t : G) :
    (symGauge ζ)ᵀ *ᵥ t = (2 : ℝ) • (dualMat t *ᵥ ζ) := by
  refine ext_dot fun v => ?_
  rw [← dot_mv, dot_eq_sum, smul_dotProduct]
  simp only [symGauge_ix]
  simp only [mulVec, dotProduct]
  tensor_ring! [(isSymm_dualMat t).apply]

theorem q_mulVec (i : Ix) (t : G) (j : Ix) :
    (q i *ᵥ t) j = dualMat t i j := by
  rw [q, smul_mulVec, transpose_symGauge_mulVec, inv_smul_smul₀ two_ne_zero]
  exact (dotProduct_single_one _ i).trans ((isSymm_dualMat t).apply i j)

theorem lorenz_mulVec (g : G) (ζ : X) (h : G) :
    lorenz g ζ *ᵥ h = mat (rev g h) *ᵥ (mat g)⁻¹ *ᵥ ζ := by
  apply samples_mulVec
  · intro a b
    rw [rev_add, map_add, add_mulVec]
  · intro r a
    rw [rev_smul, map_smul, smul_mulVec]

theorem lorenz_add (g : G) (ζ η : X) : lorenz g (ζ + η) = lorenz g ζ + lorenz g η := by
  refine ext_mulVec fun v => ?_
  rw [lorenz_mulVec, add_mulVec, lorenz_mulVec, lorenz_mulVec, mulVec_add, mulVec_add]

theorem lorenz_smul (g : G) (r : ℝ) (ζ : X) : lorenz g (r • ζ) = r • lorenz g ζ := by
  refine ext_mulVec fun v => ?_
  rw [lorenz_mulVec, smul_mulVec, lorenz_mulVec, mulVec_smul, mulVec_smul]

theorem lorenz_formula (hg : (mat g).det ≠ 0) (ζ : X) (h : G) :
    lorenz g ζ *ᵥ h = (mat h *ᵥ (mat g)⁻¹ *ᵥ ζ) - (tr g h / 2) • ζ := by
  rw [lorenz_mulVec, rev, map_sub, map_smul, sub_mulVec, smul_mulVec, mv_inv hg]

theorem tr_symGauge (g : G) (ζ v : X) :
    tr g (symGauge ζ *ᵥ v) = 2 * (v ⬝ᵥ ((mat g)⁻¹ *ᵥ ζ)) := by
  simp only [tr_eq, symGauge_ix]
  simp only [mulVec, dotProduct]
  tensor_ring! [(isSymm_mat g).inv.apply]

theorem lorenz_symGauge (hg : (mat g).det ≠ 0) (ζ : X) :
    lorenz g ζ * symGauge ζ = quadChar g ζ • (1 : M) := by
  refine ext_mulVec fun v => ?_
  rw [← mulVec_mulVec, lorenz_formula hg, tr_symGauge, smul_mulVec, one_mulVec, quadChar]
  generalize (mat g)⁻¹ *ᵥ ζ = l
  funext i
  change (∑ j, (symGauge ζ *ᵥ v) (ix i j) * l j) -
    (2 * (v ⬝ᵥ l) / 2) * ζ i = (ζ ⬝ᵥ l) * v i
  simp only [symGauge_ix, dotProduct]
  tensor_ring!

theorem transpose_symGauge_dewitt (g : G) (ζ : X) :
    (symGauge ζ)ᵀ * dewitt g = dvol g • ((mat g)⁻¹ * lorenz g ζ) := by
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec, dewitt_mulVec, mulVec_smul, transpose_symGauge_mulVec,
    inv_smul_smul₀ two_ne_zero, dualMat_raise, smul_mulVec, smul_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, lorenz_mulVec]

theorem dewitt_symGauge (hg : (mat g).det ≠ 0) (ζ : X) :
    dewitt g * symGauge ζ = dvol g • ((lorenz g ζ)ᵀ * (mat g)⁻¹) := by
  have e := congrArg transpose (transpose_symGauge_dewitt g ζ)
  rwa [transpose_mul, (dewitt_sym hg).eq, transpose_transpose, transpose_smul, transpose_mul,
    (isSymm_mat g).inv.eq] at e

theorem symGauge_cd {ζ : E → X}
    (hζ : ContDiffAt ℝ n ζ x) :
    ContDiffAt ℝ n (fun y => symGauge (ζ y)) x := by
  unfold symGauge
  smooth_at [samples_cd]

theorem lorenz_cd {g : E → G} {ζ : E → X}
    (hg : ContDiffAt ℝ n g x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => lorenz (g y) (ζ y)) x := by
  unfold lorenz
  smooth_at [samples_cd, rev_cd]
  exact h

theorem quadChar_cd {g : E → G} {ζ : E → X}
    (hg : ContDiffAt ℝ n g x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => quadChar (g y) (ζ y)) x := by
  unfold quadChar
  smooth_at
  exact h

/-! ## Christoffel, divergence and Killing -/

def scaleJet1 {F : Type*} [SMul ℝ F] (r : ℝ) (z : Jet1 F) : Jet1 F :=
  (z.1, r • z.2)

def scaleJet2 {F : Type*} [SMul ℝ F] (r : ℝ) (z : Jet2 F) : Jet2 F :=
  (scaleJet1 r z.1, (r ^ 2) • z.2)

/-- Christoffel symbols in packed form. -/
def chr (g : Jet1 G) : Mat 4 10 :=
  of fun i => ten (PDE.Ein.gamma (mat g.1) (fun j => mat (g.2 j)) i)

/-- Divergence, applied to a contravariant tensor density of weight one. -/
def dvg (g t : Jet1 G) : X :=
  chr g *ᵥ t.1 + ∑ i, q i *ᵥ t.2 i

/-- Formal adjoint of divergence: minus the symmetrized covariant gradient. -/
def killing (g : Jet1 G) (v : Jet1 X) : G :=
  (chr g)ᵀ *ᵥ v.1 - ∑ i, (q i)ᵀ *ᵥ v.2 i

/-- Lie derivative in the direction of a vector. -/
def lie (g : Jet1 G) (v : Jet1 X) : G :=
  ∑ i, (v.1 i • g.2 i + symGauge (Pi.single i 1) *ᵥ mat g.1 *ᵥ v.2 i)

theorem chr_ix (g : Jet1 G) (i a b : Ix) :
    chr g i (ix a b) =
      ∑ c, (mat g.1)⁻¹ i c * (g.2 a (ix b c) + g.2 b (ix a c) - g.2 c (ix a b)) / 2 := by
  simp only [chr, of_apply, ten_ix, PDE.Ein.gamma, mat_apply]
  rw [ix_swap b a]
  tensor_ring!

theorem chr_lower {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (i a b : Ix) :
    ∑ j, g.1 (ix i j) * chr g j (ix a b) =
      (g.2 a (ix b i) + g.2 b (ix a i) - g.2 i (ix a b)) / 2 := by
  have e (i k : Ix) :
      ∑ j, g.1 (ix i j) * (mat g.1)⁻¹ j k = (if i = k then 1 else 0) :=
    (Matrix.ext_iff.mpr (mul_inv_mat hg) i k).trans (one_apply ..)
  simp only [chr_ix]
  tensor_ring! [e]

theorem chr_add (g d e) : chr (g, d + e) = chr (g, d) + chr (g, e) := by
  refine Matrix.ext fun i p => ?_
  induction p using ix_induction with
  | _ a b =>
    simp only [Matrix.add_apply, chr_ix, Pi.add_apply]
    tensor_ring!

theorem chr_smul (g) (r : ℝ) (d) : chr (g, r • d) = r • chr (g, d) := by
  refine Matrix.ext fun i p => ?_
  induction p using ix_induction with
  | _ a b =>
    simp only [Matrix.smul_apply, chr_ix, Pi.smul_apply]
    tensor_ring!

theorem chr_scale (r : ℝ) (g) : chr (scaleJet1 r g) = r • chr g :=
  chr_smul ..

theorem dvg_apply (g t : Jet1 G) (i : Ix) :
    dvg g t i =
      (∑ a, ∑ b, dualMat t.1 a b * chr g i (ix a b)) +
        ∑ a, dualMat (t.2 a) a i := by
  simp only [dvg, Pi.add_apply, Finset.sum_apply, q_mulVec]
  rw [← dot_eq_sum, dotProduct_comm]
  rfl

theorem lower_dvg {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (t : Jet1 G) (i : Ix) :
    (mat g.1 *ᵥ dvg g t) i =
      (∑ a, ∑ b, (dualMat (t.2 a) a b * g.1 (ix i b) + dualMat t.1 a b * g.2 a (ix i b))) -
        (t.1 ⬝ᵥ g.2 i) / 2 := by
  rw [dot_eq_sum]
  simp only [mulVec, dotProduct, mat_apply, dvg_apply]
  have e (a i j : Ix) := apply_ix_swap (g.2 a) i j
  tensor_ring! [chr_lower hg, e, (isSymm_dualMat t.1).apply]

theorem killing_ix (g : Jet1 G) (v : Jet1 X) (a b : Ix) :
    killing g v (ix a b) =
      (∑ i, chr g i (ix a b) * v.1 i) - (v.2 a b + v.2 b a) / 2 := by
  simp only [killing, Pi.sub_apply, Finset.sum_apply, q, transpose_smul, transpose_transpose,
    smul_mulVec, Pi.smul_apply, symGauge_ix, Pi.single_apply]
  simp only [mulVec, dotProduct, transpose_apply]
  tensor_ring!

theorem lie_ix (g : Jet1 G) (v : Jet1 X) (a b : Ix) :
    lie g v (ix a b) =
      ∑ i, (v.1 i * g.2 i (ix a b) + v.2 a i * g.1 (ix b i) + v.2 b i * g.1 (ix a i)) := by
  simp only [lie, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, symGauge_ix, Pi.single_apply]
  simp only [mulVec, dotProduct, mat_apply]
  tensor_ring!

theorem lie_killing {g : Jet1 G} (hg : (mat g.1).det ≠ 0) (v : Jet1 X) :
    lie g v = (-2 : ℝ) • killing g
      (mat g.1 *ᵥ v.1, fun i => mat (g.2 i) *ᵥ v.1 + mat g.1 *ᵥ v.2 i) := by
  refine ten_ext fun a b => ?_
  simp only [lie_ix, Pi.smul_apply, killing_ix, Pi.add_apply, mulVec, dotProduct, mat_apply]
  tensor_ring! [chr_lower hg, apply_ix_swap g.1]

theorem dvg_add (g s t : Jet1 G) : dvg g (s + t) = dvg g s + dvg g t := by
  simp only [dvg, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem dvg_smul (g : Jet1 G) (r : ℝ) (t) : dvg g (r • t) = r • dvg g t := by
  simp only [dvg, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, mulVec_smul, smul_add,
    Finset.smul_sum]

theorem lie_add (g : Jet1 G) (v w : Jet1 X) : lie g (v + w) = lie g v + lie g w := by
  refine ten_ext fun a b => ?_
  simp only [lie_ix, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  tensor_ring!

theorem lie_smul (g : Jet1 G) (r : ℝ) (v : Jet1 X) : lie g (r • v) = r • lie g v := by
  refine ten_ext fun a b => ?_
  simp only [lie_ix, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
  tensor_ring!

theorem chr_cd {g : E → Jet1 G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => chr (g y)) x := by
  unfold chr PDE.Ein.gamma
  smooth_at
  exact h

theorem dvg_cd {g : E → Jet1 G} {t : E → Jet1 G}
    (hg : ContDiffAt ℝ n g x) (ht : ContDiffAt ℝ n t x)
    (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => dvg (g y) (t y)) x := by
  unfold dvg
  smooth_at [chr_cd]
  exact h

theorem killing_cd {g : E → Jet1 G} {v : E → Jet1 X}
    (hg : ContDiffAt ℝ n g x) (hv : ContDiffAt ℝ n v x)
    (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => killing (g y) (v y)) x := by
  unfold killing
  smooth_at [chr_cd]
  exact h

theorem lie_cd {g : E → Jet1 G} {v : E → Jet1 X}
    (hg : ContDiffAt ℝ n g x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => lie (g y) (v y)) x := by
  unfold lie
  smooth_at

/-- Pull back local equation settings: a covector, a vector-density of weight 1/2, and
connection coefficients (not necessarily symmetrized here). `J` is Jacobian, `H` Hessian. -/
def pullS (J : M) (H : Hess X) (s : PDE.Ein.Settings) : PDE.Ein.Settings :=
  (Jᵀ *ᵥ s.1,
   Real.sqrt |J.det| • (J⁻¹ *ᵥ s.2.1),
   fun i => ∑ k, J⁻¹ i k •
     (Jᵀ * s.2.2 k * J + of (fun a b => H a b k)))

theorem pullS_cd {J : E → M} {H : E → Hess X} {s : E → PDE.Ein.Settings}
    (hJ : ContDiffAt ℝ n J x) (hH : ContDiffAt ℝ n H x) (hs : ContDiffAt ℝ n s x)
    (h : (J x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => pullS (J y) (H y) (s y)) x := by
  unfold pullS
  smooth_at [sqrt_abs_cd]
  all_goals exact h

/-! ## Euler expression

The principal matrices use a particular representative of the action (Palatini,
eliminating the connection). The momenta are the gradient of that action. We use the
sign such that `ein` represents **plus** the Einstein tensor (as a contravariant density
in dual coordinates) with cosmological term.

We define `ein` as the formal jet divergence of the momenta. This also specifies an extension
to jets without Hessian symmetry. The principal matrices themselves are *not* symmetrized
in derivative indices.
-/

/-- Principal matrices, to be used with a minus on second derivatives. -/
def einA (g : G) (i j : Ix) : N :=
  (mat g)⁻¹ i j • dewitt g -
    dewitt g * symGauge (Pi.single j 1) * lorenz g (Pi.single i 1)

def dA (g : G) (i j : Ix) : G →L[ℝ] N :=
  fderiv ℝ (fun h => einA h i j) g

def lag (lam : ℝ) (z : Jet1 G) : ℝ :=
  (∑ i, ∑ j, z.2 i ⬝ᵥ (einA z.1 i j *ᵥ z.2 j)) / 2 + 2 * lam * dvol z.1

def moms (lam : ℝ) (z : Jet1 G) : Jet1 G :=
  (fun a => (∑ i, ∑ j, z.2 i ⬝ᵥ (dA z.1 i j (Pi.single a 1) *ᵥ z.2 j)) / 2 +
    lam * dens z.1 a,
   fun i => ∑ j, einA z.1 i j *ᵥ z.2 j)

def ein (lam : ℝ) (z : Jet2 G) : G :=
  (moms lam z.1).1 -
    (∑ i, ∑ j, dA z.1.1 i j (z.1.2 i) *ᵥ z.1.2 j) -
    (∑ i, ∑ j, einA z.1.1 i j *ᵥ z.2 i j)

def dotJ {ι : Type*} [Fintype ι] (v w : Jet1 (ι → ℝ)) : ℝ :=
  (v.1 ⬝ᵥ w.1) + ∑ i, v.2 i ⬝ᵥ w.2 i

/-- Formal adjoint of the jet. -/
def divJ (v : X → Jet1 E) (p : X) : E :=
  (v p).1 - ∑ i, pd i (fun q => (v q).2 i) p

theorem transpose_einA (hg : (mat g).det ≠ 0) (i j : Ix) :
    (einA g i j)ᵀ = einA g j i := by
  rw [einA, einA, transpose_sub, transpose_smul, transpose_mul, transpose_mul,
    (dewitt_sym hg).eq, transpose_symGauge_dewitt, dewitt_symGauge hg,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, (isSymm_mat g).inv.apply i j]

theorem einA_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) (i j : Ix) :
    ContDiffAt ℝ n (fun y => einA (g y) i j) x := by
  unfold einA
  smooth_at [dewitt_cd, lorenz_cd]
  all_goals exact h

theorem dA_cd {g : E → G}
    (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) (i j : Ix) :
    ContDiffAt ℝ n (fun y => dA (g y) i j) x :=
  ((einA_cd (n := n + 1) contDiffAt_id h i j).fderiv_right le_rfl).comp x hg

theorem lag_cd {lam : E → ℝ} {g : E → Jet1 G}
    (hlam : ContDiffAt ℝ n lam x) (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => lag (lam y) (g y)) x := by
  unfold lag
  smooth_at [einA_cd, dvol_cd]
  all_goals exact h

theorem moms_cd {lam : E → ℝ} {g : E → Jet1 G}
    (hlam : ContDiffAt ℝ n lam x) (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x).1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => moms (lam y) (g y)) x := by
  unfold moms
  smooth_at [dA_cd, dens_cd, einA_cd]
  all_goals exact h

theorem ein_cd {lam : E → ℝ} {g : E → Jet2 G}
    (hlam : ContDiffAt ℝ n lam x) (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x).1.1).det ≠ 0) :
    ContDiffAt ℝ n (fun y => ein (lam y) (g y)) x := by
  unfold ein
  smooth_at [moms_cd, dA_cd, einA_cd]
  all_goals exact h

theorem moms_fst_dot (lam : ℝ) (z : Jet1 G) (v : G) :
    (moms lam z).1 ⬝ᵥ v =
      (∑ i, ∑ j, z.2 i ⬝ᵥ (dA z.1 i j v *ᵥ z.2 j)) / 2 + lam * (dens z.1 ⬝ᵥ v) := by
  -- Expand on the RHS then reorder sums.
  have hv (i j : Ix) := reassemble (dA z.1 i j) (map_add _) (map_smul _) v
  simp only [← hv]
  simp only [moms, dotProduct, mulVec, Matrix.sum_apply, Matrix.smul_apply]
  tensor_ring!

theorem moms_snd (lam : ℝ) (z : Jet1 G) (i : Ix) :
    (moms lam z).2 i = ∑ j, einA z.1 i j *ᵥ z.2 j := rfl

theorem moms_fst_scale (lam r : ℝ) (z : Jet1 G) :
    (moms (r ^ 2 * lam) (scaleJet1 r z)).1 = r ^ 2 • (moms lam z).1 := by
  funext a
  simp only [moms, scaleJet1, Pi.smul_apply, mulVec_smul, smul_dotProduct, dotProduct_smul]
  tensor_ring!

theorem ein_scale (lam r : ℝ) (z : Jet2 G) :
    ein (r ^ 2 * lam) (scaleJet2 r z) = r ^ 2 • ein lam z := by
  simp only [ein, scaleJet2, moms_fst_scale]
  simp only [scaleJet1, Pi.smul_apply, map_smul, smul_mulVec, mulVec_smul, pow_two,
    smul_sub, ← Finset.smul_sum, mul_smul]

theorem ein_scale_zero (r : ℝ) (z : Jet2 G) :
    ein 0 (scaleJet2 r z) = r ^ 2 • ein 0 z := by
  simpa only [mul_zero] using ein_scale 0 r z

theorem ein_hess (lam : ℝ) (z : Jet1 G) (w : Hess G) :
    ein lam (z, w) =
      ein lam (z, 0) - ∑ i, ∑ j, einA z.1 i j *ᵥ w i j := by
  simp only [ein, Pi.zero_apply, mulVec_zero, Finset.sum_const_zero, sub_zero]

theorem ein_eq (lam : ℝ) (z : Jet2 G) :
    ein lam z = ein 0 z + lam • dens z.1.1 := by
  funext a
  simp only [ein, moms, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    zero_mul, add_zero]
  abel

theorem fderiv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : DifferentiableAt ℝ f x)
    {v : E} {s : F} (he : ∀ t : ℝ, f (x + t • v) = f x + t • s) :
    fderiv ℝ f x v = s := by
  have hd : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.hasLineDerivAt v
  simp_rw [he] at hd
  exact hd.unique (by simpa only [one_smul] using
    ((hasDerivAt_id' (0 : ℝ)).smul_const s).const_add (f x))

theorem fderiv_ein_hess (lam : ℝ) (z : Jet2 G) (hg : (mat z.1.1).det ≠ 0)
    (w : Hess G) :
    fderiv ℝ (ein lam) z (0, w) = -(∑ i, ∑ j, einA z.1.1 i j *ᵥ w i j) := by
  have he : DifferentiableAt ℝ (ein lam) z :=
    (ein_cd (n := 1) contDiffAt_const contDiffAt_id hg).differentiableAt (by decide)
  refine fderiv_affine he fun t => ?_
  simp only [ein, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, Pi.smul_apply, Pi.add_apply, mulVec_add, mulVec_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg, sub_add_eq_sub_sub]
  rfl

/-! ## Principal symbol -/

/-- Ungauged Fourier symbol, so the two derivative signs cancel the divergence sign. -/
def einSymbol (g : G) (ζ : X) : N :=
  quadChar g ζ • dewitt g - dewitt g * symGauge ζ * lorenz g ζ

theorem sum_symGauge (ζ : X) :
    ∑ i, ζ i • symGauge (Pi.single i 1) = symGauge ζ :=
  reassemble symGauge symGauge_add symGauge_smul ζ

theorem sum_lorenz (g : G) (ζ : X) :
    ∑ i, ζ i • lorenz g (Pi.single i 1) = lorenz g ζ :=
  reassemble (lorenz g) (lorenz_add g) (lorenz_smul g) ζ

theorem sum_q (ζ : X) :
    ∑ i, ζ i • q i = (2⁻¹ : ℝ) • (symGauge ζ)ᵀ := by
  rw [← sum_symGauge ζ]
  refine Matrix.ext fun a b => ?_
  simp only [q, Matrix.sum_apply, Matrix.smul_apply, transpose_apply]
  tensor_ring!

theorem sum_einA (g : G) (ζ η : X) :
    ∑ i, ∑ j, (ζ i * η j) • einA g i j =
      (ζ ⬝ᵥ ((mat g)⁻¹ *ᵥ η)) • dewitt g - dewitt g * symGauge η * lorenz g ζ := by
  rw [← sum_symGauge η, ← sum_lorenz g ζ]
  refine Matrix.ext fun a b => ?_
  simp only [einA, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
    mulVec, dotProduct]
  tensor_ring!

theorem einSymbol_eq (g : G) (ζ : X) :
    einSymbol g ζ = ∑ i, ∑ j, (ζ i * ζ j) • einA g i j :=
  (sum_einA g ζ ζ).symm

theorem einSymbol_sym (hg : (mat g).det ≠ 0) (ζ : X) :
    (einSymbol g ζ).IsSymm := by
  rw [Matrix.IsSymm, einSymbol, transpose_sub, transpose_smul, transpose_mul, transpose_mul,
    (dewitt_sym hg).eq, transpose_symGauge_dewitt, dewitt_symGauge hg,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem einSymbol_symGauge (hg : (mat g).det ≠ 0) (ζ : X) :
    einSymbol g ζ * symGauge ζ = 0 := by
  rw [einSymbol, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc _ (lorenz g ζ),
    lorenz_symGauge hg, Matrix.mul_smul, Matrix.mul_one, sub_self]

theorem inv_dewitt_einSymbol (hg : (mat g).det ≠ 0) (ζ : X) :
    (dewitt g)⁻¹ * einSymbol g ζ = quadChar g ζ • (1 : N) - symGauge ζ * lorenz g ζ := by
  rw [einSymbol, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    inv_mul_mat (dewitt_det hg), Matrix.one_mul]

theorem einSymbol_cd {g : E → G} {ζ : E → X}
    (hg : ContDiffAt ℝ n g x) (hζ : ContDiffAt ℝ n ζ x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => einSymbol (g y) (ζ y)) x := by
  unfold einSymbol
  smooth_at [quadChar_cd, dewitt_cd, symGauge_cd, lorenz_cd]
  exact h

namespace TT

/-!
Add an admissible gauge term, i.e. assume invertibility of `c * symGauge ζ` and
of `b`, together with metric nondegeneracy, in discussing properties of the gauged symbol.
We allow nonsymmetric `b`.
-/

/-- Gauge-stabilized principal symbol. -/
def symbol (g : G) (ζ : X) (c : Mat 4 10) (b : M) : N :=
  einSymbol g ζ + cᵀ * b * c

/-- Right inverse to `c`, with image pure gauge. -/
def gaugeFix (ζ : X) (c : Mat 4 10) : Mat 10 4 :=
  symGauge ζ * (c * symGauge ζ)⁻¹

def proj (ζ : X) (c : Mat 4 10) : N :=
  1 - gaugeFix ζ c * c

/-- Regular numerator of the inverse across the characteristic cone.

The construction is to invert separately on gauge (using `gaugeFix`) and on
the complementary slice (using the DeWitt form). -/
def residue (g : G) (ζ : X) (c : Mat 4 10) (b : M) : N :=
  proj ζ c * (dewitt g)⁻¹ * (proj ζ c)ᵀ +
    quadChar g ζ • (gaugeFix ζ c * b⁻¹ * (gaugeFix ζ c)ᵀ)

variable {ζ : X} {c : Mat 4 10} {b : M}

theorem right_inv (hc : (c * symGauge ζ).det ≠ 0) :
    c * gaugeFix ζ c = 1 := by
  rw [gaugeFix, ← Matrix.mul_assoc, mul_inv_mat hc]

theorem c_proj (hc : (c * symGauge ζ).det ≠ 0) :
    c * proj ζ c = 0 := by
  rw [proj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, right_inv hc, Matrix.one_mul,
    sub_self]

theorem proj_symGauge (hc : (c * symGauge ζ).det ≠ 0) :
    proj ζ c * symGauge ζ = 0 := by
  rw [proj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, gaugeFix,
    Matrix.mul_assoc, inv_mul_mat hc, Matrix.mul_one, sub_self]

theorem gaugeFix_symbol (hg : (mat g).det ≠ 0) (hc : (c * symGauge ζ).det ≠ 0) (b : M) :
    (gaugeFix ζ c)ᵀ * symbol g ζ c b = b * c := by
  have e : einSymbol g ζ * gaugeFix ζ c = 0 := by
    rw [gaugeFix, ← Matrix.mul_assoc, einSymbol_symGauge hg, Matrix.zero_mul]
  have e' := congrArg transpose e
  rw [transpose_mul, (einSymbol_sym hg ζ).eq, transpose_zero] at e'
  rw [symbol, Matrix.mul_add, e', zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, right_inv hc, transpose_one, Matrix.one_mul]

theorem proj_symbol (hg : (mat g).det ≠ 0) (hc : (c * symGauge ζ).det ≠ 0) (b : M) :
    (proj ζ c)ᵀ * symbol g ζ c b = einSymbol g ζ := by
  rw [proj, transpose_sub, transpose_one, transpose_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, gaugeFix_symbol hg hc, symbol, ← Matrix.mul_assoc, add_sub_cancel_right]

theorem transpose_symbol (hg : (mat g).det ≠ 0) (ζ c b) :
    (symbol g ζ c b)ᵀ = symbol g ζ c bᵀ := by
  rw [symbol, transpose_add, (einSymbol_sym hg ζ).eq, transpose_mul, transpose_mul,
    transpose_transpose, ← Matrix.mul_assoc, symbol]

theorem transpose_residue (hg : (mat g).det ≠ 0) (ζ c b) :
    (residue g ζ c b)ᵀ = residue g ζ c bᵀ := by
  simp only [residue, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    transpose_nonsing_inv, (dewitt_sym hg).eq, Matrix.mul_assoc]

theorem residue_symbol (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) :
    residue g ζ c b * symbol g ζ c b = quadChar g ζ • (1 : N) := by
  rw [residue, Matrix.add_mul, Matrix.mul_assoc, proj_symbol hg hc, Matrix.mul_assoc,
    inv_dewitt_einSymbol hg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    ← Matrix.mul_assoc, proj_symGauge hc, Matrix.zero_mul, sub_zero]
  rw [Matrix.smul_mul, Matrix.mul_assoc, gaugeFix_symbol hg hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc b⁻¹, inv_mul_mat hb, Matrix.one_mul,
    ← smul_add, proj, sub_add_cancel]

theorem symbol_residue (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) :
    symbol g ζ c b * residue g ζ c b = quadChar g ζ • (1 : N) := by
  have hb' : bᵀ.det ≠ 0 := by rwa [det_transpose]
  have e := congrArg transpose (residue_symbol hg hc hb')
  rwa [transpose_mul, transpose_symbol hg, transpose_residue hg, transpose_transpose,
    transpose_smul, transpose_one] at e

theorem residue_null (hp : quadChar g ζ = 0) (c b) :
    residue g ζ c b = proj ζ c * (dewitt g)⁻¹ * (proj ζ c)ᵀ := by
  rw [residue, hp, zero_smul, add_zero]

theorem residue_sym (hg : (mat g).det ≠ 0) (hp : quadChar g ζ = 0) (c b) :
    (residue g ζ c b).IsSymm := by
  rw [Matrix.IsSymm, transpose_residue hg, residue_null hp, residue_null hp]

theorem kernel (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0) (h : G) :
    symbol g ζ c b *ᵥ h = 0 ↔ c *ᵥ h = 0 ∧ lorenz g ζ *ᵥ h = 0 := by
  constructor
  · intro e
    constructor
    · apply mv_inj hb
      rw [mulVec_mulVec, ← gaugeFix_symbol hg hc, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
    · have d : ((dewitt g)⁻¹ * einSymbol g ζ) *ᵥ h = 0 := by
        rw [← proj_symbol hg hc b, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
      rw [inv_dewitt_einSymbol hg, hp, zero_smul, zero_sub, neg_mulVec, neg_eq_zero,
        ← mulVec_mulVec] at d
      apply mv_inj hc
      rw [← mulVec_mulVec, d, mulVec_zero, mulVec_zero]
  · rintro ⟨e, d⟩
    rw [symbol, einSymbol, hp, zero_smul, zero_sub, add_mulVec, neg_mulVec, ← mulVec_mulVec,
      d, mulVec_zero, neg_zero, zero_add, ← mulVec_mulVec, e, mulVec_zero]

theorem gaugeFix_dewitt (g : G) (ζ : X) (c : Mat 4 10) :
    (gaugeFix ζ c)ᵀ * dewitt g =
      (dvol g • ((c * symGauge ζ)⁻¹ᵀ * (mat g)⁻¹)) * lorenz g ζ := by
  rw [gaugeFix, transpose_mul, Matrix.mul_assoc, transpose_symGauge_dewitt,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem residue_dewitt (hg : (mat g).det ≠ 0) (hp : quadChar g ζ = 0)
    (c b) {h} (hh : lorenz g ζ *ᵥ h = 0) :
    residue g ζ c b *ᵥ dewitt g *ᵥ h = proj ζ c *ᵥ h := by
  have e : (proj ζ c)ᵀ *ᵥ dewitt g *ᵥ h = dewitt g *ᵥ h := by
    rw [proj, transpose_sub, transpose_one, transpose_mul, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, mulVec_mulVec h, gaugeFix_dewitt]
    rw [← mulVec_mulVec, hh, mulVec_zero, mulVec_zero, sub_zero]
  rw [residue_null hp, ← mulVec_mulVec, e, ← mulVec_mulVec, inv_mv (dewitt_det hg)]

theorem residue_dewitt_kernel (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0)
    {h : G} (hh : symbol g ζ c b *ᵥ h = 0) :
    residue g ζ c b *ᵥ dewitt g *ᵥ h = h := by
  obtain ⟨e, d⟩ := (kernel hg hc hb hp h).mp hh
  rw [residue_dewitt hg hp _ _ d, proj, sub_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, one_mulVec, sub_zero]

theorem residue_mem_kernel (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0)
    (h : G) :
    symbol g ζ c b *ᵥ residue g ζ c b *ᵥ h = 0 := by
  rw [mulVec_mulVec, symbol_residue hg hc hb, hp, zero_smul, zero_mulVec]

theorem residue_project (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hb : b.det ≠ 0) (hp : quadChar g ζ = 0) :
    residue g ζ c b * dewitt g * residue g ζ c b = residue g ζ c b := by
  refine ext_mulVec fun h => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact residue_dewitt_kernel hg hc hb hp (residue_mem_kernel hg hc hb hp h)

theorem residue_trace (hg : (mat g).det ≠ 0)
    (hc : (c * symGauge ζ).det ≠ 0) (hp : quadChar g ζ = 0) (b) :
    (residue g ζ c b * dewitt g).trace = 2 := by
  have gk : lorenz g ζ * gaugeFix ζ c = 0 := by
    rw [gaugeFix, ← Matrix.mul_assoc, lorenz_symGauge hg, hp, zero_smul, Matrix.zero_mul]
  have orth : ((proj ζ c)ᵀ * dewitt g) * gaugeFix ζ c = dewitt g * gaugeFix ζ c := by
    rw [proj, transpose_sub, transpose_one, transpose_mul, Matrix.sub_mul, Matrix.one_mul,
      Matrix.sub_mul, Matrix.mul_assoc cᵀ, gaugeFix_dewitt, Matrix.mul_assoc, Matrix.mul_assoc,
      gk, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  let Q := (dewitt g)⁻¹ * ((proj ζ c)ᵀ * dewitt g)
  have qk : Q * gaugeFix ζ c = gaugeFix ζ c := by
    unfold Q
    rw [Matrix.mul_assoc, orth, ← Matrix.mul_assoc,
      inv_mul_mat (dewitt_det hg), Matrix.one_mul]
  have tq : Q.trace = 6 := by
    unfold Q
    rw [trace_mul_comm, Matrix.mul_assoc, mul_inv_mat (dewitt_det hg), Matrix.mul_one,
      trace_transpose, proj, trace_sub, trace_mul_comm, right_inv hc]
    norm_num [trace_one]
  rw [residue_null hp, Matrix.mul_assoc, Matrix.mul_assoc]
  change (proj ζ c * Q).trace = 2
  rw [proj, Matrix.sub_mul, Matrix.one_mul, trace_sub, tq,
    Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, qk, right_inv hc]
  norm_num [trace_one]

theorem symbol_cd {g : E → G} {ζ : E → X} {c : E → Mat 4 10} {b : E → M}
    (hg : ContDiffAt ℝ n g x)
    (hζ : ContDiffAt ℝ n ζ x)
    (hc : ContDiffAt ℝ n c x)
    (hb : ContDiffAt ℝ n b x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => symbol (g y) (ζ y) (c y) (b y)) x := by
  unfold symbol
  smooth_at [einSymbol_cd]
  exact h

theorem gaugeFix_cd {ζ : E → X} {c : E → Mat 4 10}
    (hζ : ContDiffAt ℝ n ζ x) (hc : ContDiffAt ℝ n c x)
    (h : (c x * symGauge (ζ x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => gaugeFix (ζ y) (c y)) x := by
  unfold gaugeFix
  smooth_at [symGauge_cd]
  exact h

theorem proj_cd {ζ : E → X} {c : E → Mat 4 10}
    (hζ : ContDiffAt ℝ n ζ x) (hc : ContDiffAt ℝ n c x)
    (h : (c x * symGauge (ζ x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => proj (ζ y) (c y)) x := by
  unfold proj
  smooth_at [gaugeFix_cd]
  exact h

theorem residue_cd {g : E → G} {ζ : E → X} {c : E → Mat 4 10} {b : E → M}
    (hg : ContDiffAt ℝ n g x)
    (hζ : ContDiffAt ℝ n ζ x)
    (hc : ContDiffAt ℝ n c x)
    (hb : ContDiffAt ℝ n b x)
    (h : (mat (g x)).det ≠ 0)
    (k : (c x * symGauge (ζ x)).det ≠ 0) (l : (b x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => residue (g y) (ζ y) (c y) (b y)) x := by
  unfold residue
  smooth_at [quadChar_cd, dewitt_cd, proj_cd, gaugeFix_cd]
  all_goals first | assumption | exact dewitt_det h

end TT

/-! ## Screen polarization

For nonzero null ζ, the quotient

    kernel(lorenz) / range(symGauge)

is identified by orthonormal screen vectors (when given) with an ordinary Euclidean two-plane.
We prove it by the explicit polarization lift (also the adjoint for DeWitt divided by volume)
and a dimension count.
-/

section Screen

local notation "Pair" => (Fin 2 → X)

def screen (e : Pair) : Mat 2 10 :=
  samples fun h i => if i = 0 then
    ((e 0 ⬝ᵥ (mat h *ᵥ e 0)) - (e 1 ⬝ᵥ (mat h *ᵥ e 1))) / 2
  else e 0 ⬝ᵥ (mat h *ᵥ e 1)

/-- Polarization lift: diagonal difference and cross term in the lowered screen vectors. -/
def polar (g : G) (e : Pair) : Mat 10 2 :=
  let r := mat g *ᵥ e 0
  let s := mat g *ᵥ e 1
  samples fun t =>
    (t 0 / 2) • ((symGauge r *ᵥ r) - (symGauge s *ᵥ s)) + t 1 • (symGauge s *ᵥ r)

structure IsScreen (g : G) (ζ : X) (e : Pair) : Prop where
  trans : ∀ i, ζ ⬝ᵥ e i = 0
  gram : ∀ i j, e i ⬝ᵥ (mat g *ᵥ e j) = if i = j then 1 else 0

theorem screen_mulVec (e : Pair) (h : G) :
    screen e *ᵥ h = fun i => if i = 0 then
      ((e 0 ⬝ᵥ (mat h *ᵥ e 0)) - (e 1 ⬝ᵥ (mat h *ᵥ e 1))) / 2
      else e 0 ⬝ᵥ (mat h *ᵥ e 1) := by
  apply samples_mulVec
  · intro a b
    funext i
    simp only [Pi.add_apply, map_add, add_mulVec, dotProduct_add]
    split
    · ring
    · rfl
  · intro r a
    funext i
    simp only [Pi.smul_apply, map_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
    split
    · ring
    · rfl

theorem polar_mulVec (g : G) (e : Pair) (t : V 2) :
    polar g e *ᵥ t =
      let r := mat g *ᵥ e 0
      let s := mat g *ᵥ e 1
      (t 0 / 2) • ((symGauge r *ᵥ r) - (symGauge s *ᵥ s)) + t 1 • (symGauge s *ᵥ r) := by
  unfold polar
  apply samples_mulVec
  · intro a b
    simp only [Pi.add_apply, add_div, add_smul]
    rw [add_add_add_comm]
  · intro r a
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_smul, smul_add]

theorem screen_cd {e : E → Pair}
    (he : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun y => screen (e y)) x := by
  unfold screen
  smooth_at [samples_cd]

theorem polar_cd {g : E → G} {e : E → Pair}
    (hg : ContDiffAt ℝ n g x) (he : ContDiffAt ℝ n e x) :
    ContDiffAt ℝ n (fun y => polar (g y) (e y)) x := by
  unfold polar
  smooth_at [samples_cd, symGauge_cd]

theorem eval_symGauge (ζ v x y : X) :
    x ⬝ᵥ (mat (symGauge ζ *ᵥ v) *ᵥ y) =
      (x ⬝ᵥ ζ) * (y ⬝ᵥ v) + (x ⬝ᵥ v) * (y ⬝ᵥ ζ) := by
  change (∑ i, x i * ∑ j, (symGauge ζ *ᵥ v) (ix i j) * y j) = _
  simp only [symGauge_ix, dotProduct]
  tensor_ring!

theorem screen_symGauge {ζ : X} {e : Pair} (h : ∀ i, ζ ⬝ᵥ e i = 0) :
    screen e * symGauge ζ = 0 := by
  refine ext_mulVec fun v => ?_
  rw [zero_mulVec, ← mulVec_mulVec, screen_mulVec]
  have z (i) : e i ⬝ᵥ ζ = 0 := (dotProduct_comm ..).trans (h i)
  funext i
  simp [eval_symGauge, z]

/-- DeWitt pairing against a lowered simple tensor. -/
theorem simple_dot (hg : (mat g).det ≠ 0) (u v : X) (h : G) :
    (symGauge (mat g *ᵥ u) *ᵥ mat g *ᵥ v) ⬝ᵥ (dewitt g *ᵥ h) =
    dvol g * (v ⬝ᵥ (mat (rev g h) *ᵥ u)) := by
  rw [mv_dot, mulVec_mulVec _ _ (dewitt g), transpose_symGauge_dewitt, smul_mulVec,
    dotProduct_smul, ← mulVec_mulVec, mv_dot, (isSymm_mat g).eq, mv_inv hg,
    lorenz_mulVec, inv_mv hg, smul_eq_mul]

namespace IsScreen

variable {ζ : X} {e : Pair}

theorem screen_polar (he : IsScreen g ζ e) :
    screen e * polar g e = 1 := by
  refine ext_mulVec fun t => ?_
  rw [one_mulVec, ← mulVec_mulVec, polar_mulVec, screen_mulVec]
  funext i
  simp only [map_add, map_smul, map_sub, add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_sub, eval_symGauge, he.gram, smul_eq_mul]
  fin_cases i <;> norm_num

theorem screen_rev (he : IsScreen g ζ e) (h : G) :
    screen e *ᵥ rev g h = screen e *ᵥ h := by
  have z : screen e *ᵥ g = 0 := by
    rw [screen_mulVec]
    funext i
    norm_num [he.gram]
  rw [rev, mulVec_sub, mulVec_smul, z, smul_zero, sub_zero]

theorem polar_dot (he : IsScreen g ζ e) (hg : (mat g).det ≠ 0) (t : V 2) (h : G) :
    (polar g e *ᵥ t) ⬝ᵥ (dewitt g *ᵥ h) = dvol g * (t ⬝ᵥ (screen e *ᵥ h)) := by
  rw [← he.screen_rev h, polar_mulVec]
  simp only [add_dotProduct, smul_dotProduct, sub_dotProduct, simple_dot hg, smul_eq_mul]
  conv_rhs => rw [dotProduct, screen_mulVec, Fin.sum_univ_two]
  norm_num
  ring

theorem dewitt_polar (he : IsScreen g ζ e) (hg : (mat g).det ≠ 0) :
    dewitt g * polar g e = dvol g • (screen e)ᵀ := by
  refine ext_mulVec fun t => ext_dot fun h => ?_
  rw [← mulVec_mulVec, mv_dot, (dewitt_sym hg).eq, he.polar_dot hg, smul_mulVec,
    smul_dotProduct, ← dot_mv, smul_eq_mul]

theorem lorenz_polar (he : IsScreen g ζ e) (hg : (mat g).det ≠ 0) :
    lorenz g ζ * polar g e = 0 := by
  have z : (symGauge ζ)ᵀ * dewitt g * polar g e = 0 := by
    rw [Matrix.mul_assoc, he.dewitt_polar hg, Matrix.mul_smul,
      ← transpose_mul, screen_symGauge he.trans, transpose_zero, smul_zero]
  rw [transpose_symGauge_dewitt, Matrix.smul_mul, Matrix.mul_assoc] at z
  have z' := (smul_eq_zero.mp z).resolve_left (dvol_pos hg).ne'
  rw [← Matrix.one_mul (lorenz g ζ * polar g e), ← mul_inv_mat hg, Matrix.mul_assoc,
    z', Matrix.mul_zero]

end IsScreen

theorem lorenz_transpose_inj (hg : (mat g).det ≠ 0) {ζ : X} (hζ : ζ ≠ 0) :
    Function.Injective ((lorenz g ζ)ᵀ).mulVec := by
  have e (v : X) :
      dewitt g *ᵥ symGauge ζ *ᵥ mat g *ᵥ v = dvol g • ((lorenz g ζ)ᵀ *ᵥ v) := by
    rw [mulVec_mulVec, dewitt_symGauge hg, smul_mulVec, ← mulVec_mulVec, inv_mv hg]
  intro u v h
  apply mv_inj hg
  apply symGauge_inj hζ
  apply mv_inj (dewitt_det hg)
  rw [e, e, h]

theorem IsScreen.decompose {ζ : X} {e : Pair}
    (he : IsScreen g ζ e) (hg : (mat g).det ≠ 0)
    (hζ : ζ ≠ 0) (hp : quadChar g ζ = 0)
    {h : G} (hh : lorenz g ζ *ᵥ h = 0) :
    ∃ v, h = (symGauge ζ *ᵥ v) + polar g e *ᵥ screen e *ᵥ h := by
  -- Columns: pure gauge, TT, and complementary directions.
  let f : (X × V 2 × X) →ₗ[ℝ] G :=
    (symGauge ζ).mulVecLin.coprod
      ((polar g e).mulVecLin.coprod ((lorenz g ζ)ᵀ).mulVecLin)
  have proj (v t c) (k) (e' : f (v, t, c) = k) (hk : lorenz g ζ *ᵥ k = 0) :
      c = 0 ∧ t = screen e *ᵥ k ∧ k = (symGauge ζ *ᵥ v) + polar g e *ᵥ t := by
    change (symGauge ζ *ᵥ v) + ((polar g e *ᵥ t) + (lorenz g ζ)ᵀ *ᵥ c) = k at e'
    rw [← e', mulVec_add, mulVec_add, mulVec_mulVec, lorenz_symGauge hg, hp,
      zero_smul, zero_mulVec, zero_add, mulVec_mulVec, he.lorenz_polar hg, zero_mulVec,
      zero_add, mulVec_mulVec] at hk
    have hdet := gram_det (lorenz_transpose_inj hg hζ)
    rw [transpose_transpose] at hdet
    have hc : c = 0 := mv_inj hdet (by rw [hk, mulVec_zero])
    rw [hc, mulVec_zero, add_zero] at e'
    refine ⟨hc, ?_, e'.symm⟩
    rw [← e', mulVec_add, mulVec_mulVec, screen_symGauge he.trans, zero_mulVec,
      mulVec_mulVec, he.screen_polar, one_mulVec, zero_add]
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v, t, c⟩ ez
    obtain ⟨hc, ht, hv⟩ := proj v t c 0 ez (mulVec_zero _)
    rw [mulVec_zero] at ht
    rw [ht, mulVec_zero, add_zero] at hv
    have : v = 0 := symGauge_inj hζ (by rw [mulVec_zero, ← hv])
    rw [this, ht, hc]
    rfl
  have surj : Function.Surjective f := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi, Module.finrank_pi]
    rfl
  obtain ⟨⟨v, t, c⟩, e'⟩ := surj h
  obtain ⟨_, ht, hv⟩ := proj v t c h e' hh
  exact ⟨v, by rw [← ht]; exact hv⟩

theorem IsScreen.dewitt_dot {ζ : X} {e : Pair}
    (he : IsScreen g ζ e) (hg : (mat g).det ≠ 0)
    (hζ : ζ ≠ 0) (hp : quadChar g ζ = 0)
    {h k : G} (hh : lorenz g ζ *ᵥ h = 0) (hk : lorenz g ζ *ᵥ k = 0) :
    h ⬝ᵥ (dewitt g *ᵥ k) = dvol g * ((screen e *ᵥ h) ⬝ᵥ (screen e *ᵥ k)) := by
  obtain ⟨v, hv⟩ := he.decompose hg hζ hp hh
  conv_lhs => rw [hv]
  rw [add_dotProduct, he.polar_dot hg, mv_dot, mulVec_mulVec,
    transpose_symGauge_dewitt, smul_mulVec, ← mulVec_mulVec, hk,
    mulVec_zero, smul_zero, dotProduct_zero, zero_add]

end Screen

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg
