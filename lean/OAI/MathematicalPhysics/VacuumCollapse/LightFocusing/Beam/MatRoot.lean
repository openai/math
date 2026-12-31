module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# A smooth orthogonally equivariant matrix square root near the positive cone

We invert squaring even in full matrix space. Uniqueness and
invertibility of the linearization are both the strict positivity
of the Frobenius pairing against the Sylvester equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Filter _root_.Matrix
open scoped Topology Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix

variable {n : ℕ} {A X Y : Mat n n}

private def Strong (X : Mat n n) : Prop :=
  ∀ ⦃v⦄, v ≠ 0 → 0 < bil X v v

private lemma strong_of (h : X.PosDef) : Strong X := fun _ => h.bil_pos

private lemma eventually_strong (h : X.PosDef) : ∀ᶠ Y in 𝓝 X, Strong Y := by
  obtain ⟨_, ht, h⟩ := h.eventually_coercive
  exact h.mono fun _ h' v hv =>
    lt_of_lt_of_le (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hv))) (h' v)

private lemma trace_pos (h : Strong X) {U : Mat n n} (hu : U ≠ 0) :
    0 < trace (Uᵀ * X * U) := by
  have hne : ∃ i, U.col i ≠ 0 := by
    by_contra! hall
    exact hu (ext fun i j => congrFun (hall j) i)
  change 0 < ∑ i, pull X U i i
  simp only [pull_apply]
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · by_cases hi : U.col i = 0
    · rw [hi, bil_zero_left]
    · exact (h hi).le
  · obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_univ i, h hi⟩

private lemma sylvester (hx : Strong X) (hy : Strong Y) {U : Mat n n}
    (e : X * U + U * Y = 0) : U = 0 := by
  by_contra hn
  have ht := trace_pos hy (U := Uᵀ) (by simpa using hn)
  rw [transpose_transpose, trace_mul_comm] at ht
  have hp := add_pos (trace_pos hx hn) ht
  rw [← trace_add, mul_assoc, ← mul_add, e, Matrix.mul_zero, trace_zero] at hp
  exact lt_irrefl _ hp

private lemma unique (hx : Strong X) (hy : Strong Y)
    (e : X * X = Y * Y) : X = Y :=
  sub_eq_zero.mp (sylvester hx hy (by rw [mul_sub, sub_mul, e]; abel))

open Classical in
/-- Square root with strictly positive symmetric part, if available; else zero. -/
public def matRoot (A : Mat n n) : Mat n n :=
  if h : ∃ X, Strong X ∧ X * X = A then h.choose else 0

private lemma root_of (h : Strong X) (e : X * X = A) : matRoot A = X := by
  have H : ∃ X, Strong X ∧ X * X = A := ⟨_, h, e⟩
  rw [matRoot, dite_eq_left H]
  exact unique H.choose_spec.1 h (H.choose_spec.2.trans e.symm)

open scoped MatrixOrder in
private lemma root_spec (h : A.PosDef) :
    (matRoot A).PosDef ∧ matRoot A * matRoot A = A := by
  have e := CFC.sqrt_mul_sqrt_self A h.posSemidef.nonneg
  have hp := (CFC.sqrt_nonneg A).posSemidef.posDef_iff_isUnit.mpr
    (isUnit_of_mul_isUnit_left (e.symm ▸ h.isUnit))
  rw [root_of (strong_of hp) e]
  exact ⟨hp, e⟩

public lemma matRoot_one : matRoot (1 : Mat n n) = 1 :=
  root_of (strong_of PosDef.one) (one_mul _)

public lemma matRoot_pos (h : A.PosDef) : (matRoot A).PosDef :=
  (root_spec h).1

private lemma matRoot_sq (h : A.PosDef) : matRoot A * matRoot A = A :=
  (root_spec h).2

private lemma strong_pull {R : Mat n n} (r : Rᵀ * R = 1) (h : Strong X) :
    Strong (pull X R) := by
  intro v hv
  rw [bil_pull]
  apply h
  intro he
  apply hv
  rw [← one_mulVec v, ← r, ← mulVec_mulVec, he, mulVec_zero]

private lemma square_pull {R : Mat n n} (r : Rᵀ * R = 1) (X : Mat n n) :
    pull X R * pull X R = pull (X * X) R := by
  simp only [pull, mul_assoc]
  rw [← mul_assoc R Rᵀ, mul_eq_one_comm.mp r, one_mul]

private lemma matRoot_pull {R : Mat n n} (r : Rᵀ * R = 1) (A : Mat n n) :
    matRoot (pull A R) = pull (matRoot A) R := by
  by_cases he : ∃ X, Strong X ∧ X * X = A
  · obtain ⟨X, h, rfl⟩ := he
    rw [root_of h rfl]
    exact root_of (strong_pull r h) (square_pull r _)
  · have he' : ¬ ∃ X, Strong X ∧ X * X = pull A R := by
      rintro ⟨X, h, e⟩
      have r' : Rᵀᵀ * Rᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp r
      exact he ⟨_, strong_pull r' h, by
        rw [square_pull r', e, ← pull_mul, mul_eq_one_comm.mp r, pull_one]⟩
    rw [matRoot, dite_eq_right he', matRoot, dite_eq_right he]
    simp [pull]

private def squareMat (X : Mat n n) := X * X

private lemma sq_cd (X : Mat n n) : ContDiffAt ℝ ∞ squareMat X :=
  (contDiff_id.matrix_mul contDiff_id).contDiffAt

private lemma sq_deriv (X U : Mat n n) :
    fderiv ℝ squareMat X U = X * U + U * X := by
  unfold squareMat
  simpa [add_comm] using
    (isBoundedBilinearMap_matrix_mul.fderiv_comp_apply
      (x := X) differentiableAt_id differentiableAt_id U)

private lemma sq_iso (h : Strong X) :
    ∃ L : Mat n n ≃L[ℝ] Mat n n, HasFDerivAt squareMat (L : _ →L[ℝ] _) X := by
  let T := fderiv ℝ squareMat X
  have hi : Function.Injective T.toLinearMap := by
    intro U V he
    apply sub_eq_zero.mp
    apply sylvester h h
    rw [← sq_deriv, map_sub]
    exact sub_eq_zero.mpr he
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨hi, LinearMap.surjective_of_injective hi⟩
  exact ⟨e.toContinuousLinearEquiv, ((sq_cd X).differentiableAt (by decide)).hasFDerivAt⟩

public lemma matRoot_cd (h : A.PosDef) :
    ContDiffAt ℝ ∞ matRoot A := by
  suffices ∀ X : Mat n n, X.PosDef → ContDiffAt ℝ ∞ matRoot (squareMat X) by
    rw [← matRoot_sq h]
    exact this _ (matRoot_pos h)
  intro X hx
  obtain ⟨L, hL⟩ := sq_iso (strong_of hx)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  let F := (sq_cd X).localInverse hL hn
  have hF : ContDiffAt ℝ ∞ F (squareMat X) := (sq_cd X).to_localInverse hL hn
  have ht : Tendsto F (𝓝 (squareMat X)) (𝓝 X) := by
    simpa only [ContinuousAt, show F (squareMat X) = X from
      (sq_cd X).localInverse_apply_image hL hn] using hF.continuousAt
  have he : ∀ᶠ Y in 𝓝 (squareMat X), squareMat (F Y) = Y :=
    ((sq_cd X).hasStrictFDerivAt' hL hn).eventually_right_inverse
  exact hF.congr_of_eventuallyEq
    (((ht.eventually (eventually_strong hx)).and he).mono (fun _ hy => root_of hy.1 hy.2))

public lemma matRoot_deriv_one (H : Mat n n) :
    fderiv ℝ matRoot 1 H = (2 : ℝ)⁻¹ • H := by
  have e : matRoot ∘ squareMat =ᶠ[𝓝 (1 : Mat n n)] id :=
    (eventually_strong PosDef.one).mono fun _ h => root_of h rfl
  have h := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) ((2 : ℝ)⁻¹ • H)
  have hs : squareMat (1 : Mat n n) = 1 := one_mul _
  have hm := (matRoot_cd (A := squareMat (1 : Mat n n))
    (hs.symm ▸ PosDef.one)).differentiableAt (by decide)
  rw [fderiv_comp _ hm ((sq_cd _).differentiableAt (by decide)), fderiv_id,
    ContinuousLinearMap.comp_apply, sq_deriv, Matrix.one_mul, Matrix.mul_one,
    ← add_smul, show (2 : ℝ)⁻¹ + _ = 1 by norm_num, one_smul, hs] at h
  exact h

/-! ### Choosing a spatial coframe

In a given reference coframe X, we can take the positive-definite
square root to realize a spatial metric G. So in original coordinates use
the coframe `matRoot (pull G X⁻¹) * X`. This prescription is equivariant
under rotations of the reference coframe.
-/

variable {G H J R : Mat n n}

public lemma root_gram (hx : X.det ≠ 0) (h : G.PosDef) :
    let L := matRoot (pull G X⁻¹) * X
    Lᵀ * L = G := by
  dsimp only
  have p := h.pull_of_det_ne (mat_inv_det_ne hx)
  rw [transpose_mul, (matRoot_pos p).isSymm.eq, mul_assoc,
    ← mul_assoc (matRoot _), matRoot_sq p, ← mul_assoc]
  exact pull_inv_pull G hx

public lemma inverse_basis (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (r : Rᵀ * R = 1) (e : R * Y * J = X) :
    Y⁻¹ * Rᵀ = J * X⁻¹ := by
  conv_lhs => rw [← mul_one (Y⁻¹ * Rᵀ), ← mat_mul_inv hx]
  rw [← e]
  simp only [mul_assoc]
  rw [← mul_assoc Rᵀ, r, one_mul, ← mul_assoc, mat_inv_mul hy, one_mul]

public lemma root_change (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (r : Rᵀ * R = 1) (e : R * Y * J = X) (h : pull H J = G) :
    R * matRoot (pull H Y⁻¹) * Rᵀ = matRoot (pull G X⁻¹) := by
  have r' : Rᵀᵀ * Rᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp r
  rw [← h, ← pull_mul, ← inverse_basis hx hy r e, pull_mul, matRoot_pull r']
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
