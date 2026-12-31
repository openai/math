module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABand

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LAFast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.LABoxes
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Schur axes with price bounds

For a standard-dimensional matrix over KC, use unitary triangularization
(by trial under representatives). Weight the Schur vectors by successive
powers of a small quantity: the new frame intertwines the operator with
a diagonal (the eigenvalues) plus a strictly small operator. If no strong
decay is present, this already gives the desired dual metric on the centre.

In the exceptional case, find a standard-width gap between strongly
decaying and other eigenvalues; by the Sylvester equation a second change
of frame close to identity kills the off-block error exactly.

This method just needs real-part separation and uniform Price(-4);
it works even for nilpotent blocks and very close eigenvalues.
The gap across which we normalize separates two *ranges*: we don't
try to diagonalize inside them. We make their energy estimates directly.

This proves the centre part of the linear algebra (cf. hstable in
the AdS reference) and assembles TrackTheory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

noncomputable section

section
namespace Capsule
open scoped ZoomCalc.ZPrice
open Ultra ZoomCalc Pins
open scoped ComplexConjugate Matrix InnerProductSpace

variable {ι κ α : Type} [Fintype ι] [Fintype κ] [Fintype α]

/-! ## Spectral preliminaries
Ordinary Schur by induction (on an inner-product space to use orthogonal
compression to recurse); real spectral theorem from mathlib.
Transfer both by reading back *only* the frame (clearly moderate).
-/

theorem raw_axis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (A : E →ₗ[ℂ] E) :
    ∃ x : E, ∃ l : ℂ, ‖x‖ = 1 ∧ A x = l • x := by
  obtain ⟨l, hl⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (A : Module.End ℂ E)
  have h := Module.End.hasEigenvalue_iff_mem_spectrum.mpr hl
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  refine ⟨(‖x‖ : ℂ)⁻¹ • x, l, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx.2)
  rw [map_smul, hx.apply_eq_smul, smul_comm]

theorem raw_schur {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (A : E →ₗ[ℂ] E) {n} (h : Module.finrank ℂ E = n) :
    ∃ v : Fin n → E, (∀ i j, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) ∧
      ∀ i j, j < i → ⟪v i, A (v j)⟫_ℂ = 0 := by
  induction n generalizing E with
  | zero => exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have : Nontrivial E := Module.finrank_pos_iff (R := ℂ) |>.mp (by omega)
    have : Fact (Module.finrank ℂ E = n + 1) := ⟨h⟩
    obtain ⟨x, l, hx, e⟩ := raw_axis A
    let F := (ℂ ∙ x)ᗮ
    have ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    obtain ⟨v, hv, ht⟩ := ih
      (F.orthogonalProjectionOnto.toLinearMap ∘ₗ A ∘ₗ F.subtype)
      (Submodule.finrank_orthogonal_span_singleton ne)
    have orth i := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v i).property
    have orth' i := inner_eq_zero_symm.mp (orth i)
    refine ⟨Fin.cases x (fun i => (v i : E)), ?_, ?_⟩
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [orth, orth', inner_self_eq_norm_sq_to_K, hx]
      · exact (Fin.succ_ne_zero _).symm
      exact hv _ _
    intro i j lt
    cases i using Fin.cases
    · exact False.elim (Fin.not_lt_zero _ lt)
    rename_i i
    cases j using Fin.cases
    · simp [e, inner_smul_right, orth']
    rename_i j
    change ⟪(v i : E), A (v j)⟫_ℂ = 0
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact ht _ _ (Fin.succ_lt_succ_iff.mp lt)

abbrev pos (i : ι) := Fintype.equivFin ι i

section
variable [DecidableEq ι]
theorem raw (B : Matrix ι ι ℂ) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ ∀ i j, pos j < pos i → (Uᴴ * (B * U)) i j = 0 := by
  obtain ⟨v, hv, h⟩ := raw_schur (Matrix.toLpLin 2 2 B) (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι))
  refine ⟨Matrix.of fun i j => v (pos j) i, ?_, ?_⟩
  · ext i j
    have e := hv (pos i) (pos j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, pos, pos] at e
    simp only [Equiv.apply_eq_iff_eq] at e
    rw [Matrix.one_apply]; exact e
  intro i j lt
  have e := h _ _ lt
  rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at e
  exact e

variable [Zoom]
omit [Zoom] in
theorem entry {R : Type} [RCLike R] {U : Matrix ι ι R} (h : Uᴴ * U = 1) (i j) :
    ‖U i j‖ ≤ 1 := by
  have e : (∑ k, (‖U k j‖ : ℝ) ^ 2) = (1 : ℝ) := by
    have d := congrArg (fun M : Matrix ι ι R => M j j) h
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at d
    simp only [Matrix.conjTranspose_apply, ← starRingEnd_apply, RCLike.conj_mul] at d
    exact RCLike.ofReal_injective (K := R) (by simpa)
  have he : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← e]
    exact Finset.single_le_sum (f := fun k => ‖U k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  nlinarith

theorem value {x : Hy ℝ} (h : ∀ [UIdx], |x| ≤ 1) : ∃ a : K, Reads a x :=
  (moderate_iff.mpr ⟨0, .of_forall (by simpa)⟩).exists_value

theorem schur (B : Matrix ι ι KC) :
    ∃ U : Matrix ι ι KC, Uᴴ * U = 1 ∧ ∀ i j, pos j < pos i → (Uᴴ * (B * U)) i j = 0 := by
  obtain ⟨b, hb⟩ := exists_reads B
  let u : Hy (Matrix ι ι ℂ) := (raw b).choose
  have bound i j [UIdx] : ‖u i j‖ ≤ 1 := entry (raw b).choose_spec.1 i j
  have val i j : ∃ a : KC, Reads a (u i j) := by

    obtain ⟨x, hx⟩ := value (x := (u i j).re) ((Complex.abs_re_le_norm _).trans (bound i j))
    obtain ⟨y, hy⟩ := value (x := (u i j).im) ((Complex.abs_im_le_norm _).trans (bound i j))
    exact ⟨KC.mk x y, by rwa [KC.mk_re], by rwa [KC.mk_im]⟩
  choose A hA using val
  let U := Matrix.of A
  have hr : Reads U u := reads_matrix_iff.mpr hA
  have hc : Reads Uᴴ uᴴ := reads_matrix_iff.mpr (fun i j => (hA j i).conj)
  refine ⟨U, (hc.matMul hr).eq .one (.of_forall (raw b).choose_spec.1), fun i j lt => ?_⟩
  exact (reads_matrix_iff.mp (hc.matMul (hb.matMul hr)) i j).eq .zero
    (.of_forall ((raw b).choose_spec.2 _ _ lt))

omit [Zoom] in
theorem raw_diag (B : Matrix ι ι ℝ) (s : Bᵀ = B) :
    ∃ U : Matrix ι ι ℝ, Uᴴ * U = 1 ∧ ∀ i j, i ≠ j → (Uᵀ * B * U) i j = 0 := by
  have h : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact s
  refine ⟨_, h.eigenvectorUnitary.prop.1, fun i j ne => ?_⟩
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at e
  rw [e, Matrix.diagonal_apply_ne _ ne]

theorem axes (B : Matrix ι ι K) (s : Bᵀ = B) :
    ∃ (U : Matrix ι ι K) (d : ι → K), Uᵀ * U = 1 ∧ Uᵀ * B * U = Matrix.diagonal d := by
  obtain ⟨a, ha⟩ := exists_reads B
  let b : Hy (Matrix ι ι ℝ) := Matrix.of fun i j => if pos i ≤ pos j then a i j else a j i
  have hb : Reads B b := by
    refine reads_matrix_iff.mpr fun i j => ?_
    by_cases h : pos i ≤ pos j
    · simpa [b, h] using reads_matrix_iff.mp ha i j
    rw [← s]
    simpa [b, h] using reads_matrix_iff.mp ha j i
  have sym [UIdx] : bᵀ = b := by
    ext i j
    rcases lt_trichotomy (pos i) (pos j) with lt|eq|gt
    · simp [b, lt.le, lt.not_ge]
    · rw [(Fintype.equivFin ι).injective eq]; rfl
    · simp [b, gt.le, gt.not_ge]
  let u : Hy (Matrix ι ι ℝ) := (raw_diag b sym).choose
  have v i j : ∃ x : K, Reads x (u i j) := value (entry (raw_diag b sym).choose_spec.1 i j)
  choose A hA using v
  let U := Matrix.of A
  have hr : Reads U u := reads_matrix_iff.mpr hA
  have hc : Reads Uᵀ uᵀ := reads_matrix_iff.mpr (fun i j => hA j i)
  refine ⟨U, Matrix.diag (Uᵀ * B * U), (hc.matMul hr).eq .one (.of_forall ?_), ?_⟩
  · intro
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (raw_diag b sym).choose_spec.1
  ext i j
  by_cases ne : i = j
  · simp [ne]
  rw [Matrix.diagonal_apply_ne _ ne]
  exact (reads_matrix_iff.mp ((hc.matMul hb).matMul hr) i j).eq .zero
    (.of_forall ((raw_diag b sym).choose_spec.2 _ _ ne))

theorem det_tri (B : Matrix ι ι KC) (h : ∀ i j, pos j < pos i → B i j = 0) :
    B.det = ∏ i, B i i := by
  let : LinearOrder ι := LinearOrder.lift' pos (Fintype.equivFin ι).injective
  exact Matrix.det_of_isUpperTriangular (fun _ _ => h _ _)

omit [DecidableEq ι] in
def Root (B : Matrix ι ι KC) (z : KC) := ∃ x, x ≠ 0 ∧ B *ᵥ x = z • x

theorem det_rotate (B : Matrix ι ι KC) {U : Matrix ι ι KC} (u : Uᴴ * U = 1) :
    (Uᴴ * (B * U)).det = B.det := by
  rw [Matrix.det_mul_comm, Matrix.mul_assoc, mul_eq_one_comm.mp u, Matrix.mul_one]

theorem root {B U : Matrix ι ι KC} (u : Uᴴ * U = 1)
    (tri : ∀ i j, pos j < pos i → (Uᴴ * (B * U)) i j = 0) (i) :
    Root B ((Uᴴ * (B * U)) i i) := by
  generalize hz : (Uᴴ * (B * U)) i i = z
  have d : (B - z • 1).det = 0 := by
    rw [← det_rotate _ u, sub_mul, mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, u, det_tri]
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz])
    intro j k lt
    have ne : j ≠ k := by rintro rfl; exact lt.false
    simp [tri j k lt, ne]
  simpa [Root, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
    using Matrix.exists_mulVec_eq_zero_iff.mpr d

end

variable [Zoom]

omit [Fintype ι] [Fintype κ] in
@[local zprice_rule Matrix.conjTranspose]
theorem price_star (U : Matrix ι κ KC) : valZ U ≤ valZ Uᴴ := by
  refine valZ_le_valZ.mpr fun p hp => price_matrix_iff.mpr fun i j => ?_
  change Price _ (conj (U j i)); zprice [hp]

omit [Fintype κ] in
theorem iso_price [DecidableEq κ] {U : Matrix ι κ KC} (h : Uᴴ * U = 1) : Price 0 U := by
  refine price_matrix_iff.mpr fun i j => ?_
  have e : qₗ (U.col j) = 1 := by
    change ((Uᴴ * U) j j).re = 1
    simp [h]
  have p : Price 0 (U.col j) := (qₗ_price _).mp (by rw [e]; zprice [])
  exact price_pi_iff.mp p i

variable [DecidableEq ι]

/-! ## Tuning
F is the primal frame: F† reads dual coordinates. G is the inverse.
First `tune` F using Schur and diagonal weights mon(6j), with j running
through the column positions: this damps upper triangular entries but
keeps G affordable. Then (in the exceptional case) `align` the frame
to get exactly disjoint decay sectors. -/

structure Tunes (B F G : Matrix ι ι KC) (l : ι → KC) (E : Matrix ι ι KC) : Prop where
  pair : G * F = 1
  price : Price 0 F
  cost : Price (-6 * Fintype.card ι) G
  small : High 0 E
  intertwine : B * F = F * (Matrix.diagonal l + E)

theorem tune {B : Matrix ι ι KC} (p : Price (-4) B) :
    ∃ F G l E, Tunes B F G l E ∧ ∀ i, Root B (l i) := by
  obtain ⟨U, u, t⟩ := schur B
  let d (i : ι) : KC := mon (6 * (pos i : ℕ))
  have nd i : d i ≠ 0 := by simp [d, (mon_pos _).ne']
  let D := Matrix.diagonal d
  let D' := Matrix.diagonal fun i => (d i)⁻¹
  have e : D' * D = 1 := by simp [D, D', Matrix.diagonal_mul_diagonal, nd]
  let A := Uᴴ * (B * U)
  have pu := iso_price u
  have pa : Price (-4) A := by unfold A; zprice [pu, p]
  have pd : Price 0 D := by
    refine price_matrix_iff.mpr fun i j => ?_
    unfold D; rw [Matrix.diagonal_apply]; split
    · unfold d; zprice [Nat.cast_nonneg (α := ℝ) (pos i).val]
    · zprice []
  have pd' : Price (-6 * Fintype.card ι) D' := by
    refine price_matrix_iff.mpr fun i j => ?_
    unfold D'; rw [Matrix.diagonal_apply]; split
    · unfold d; zprice [Nat.cast_le (α := ℝ) |>.mpr (pos i).isLt.le]
    · zprice []
  refine ⟨U * D, D' * Uᴴ, A.diag, D' * A * D - Matrix.diagonal A.diag, ?_, root u t⟩
  refine ⟨?_, by zprice [pu, pd], by zprice [pu, pd'], ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc Uᴴ, u, one_mul, e]
  · refine high_matrix_iff.mpr fun i j => ?_
    unfold D D'; rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply]
    split
    · subst j
      rw [mul_comm _ (d i), ← mul_assoc, mul_inv_cancel₀ (nd i), one_mul, Matrix.diag_apply,
        sub_self]; zprice []
    rename_i ne
    rw [sub_zero]
    rcases lt_or_gt_of_ne (show pos i ≠ pos j from (Fintype.equivFin ι).injective.ne ne) with lt|gt
    · have step : (pos i : ℕ) + (1 : ℝ) ≤ (pos j : ℕ) := by
        exact_mod_cast (show (pos i).val + 1 ≤ (pos j).val from lt)
      unfold d; zprice [pa, step]
    unfold A
    rw [t i j gt, mul_zero, zero_mul]; zprice []
  · unfold A
    rw [add_sub_cancel, ← mul_assoc, ← mul_assoc, mul_assoc U D, ← mul_assoc D, mul_eq_one_comm.mp e,
      one_mul, ← mul_assoc U, mul_eq_one_comm.mp u, one_mul]

section
omit [DecidableEq ι] [Fintype ι]
local notation "r" => K.real

theorem gap (v : ι → K) {a b : ℝ} (lt : a < b) (s : Finset ι) :
    ∃ x y, a < x ∧ x < y ∧ y < b ∧ ∀ i ∈ s, v i ≤ r x ∨ r y ≤ v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y, ay, yb⟩ := exists_between lt
    obtain ⟨x, ax, xy⟩ := exists_between ay
    exact ⟨x, y, ax, xy, yb, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, y, ax, xy, yb, h⟩ := ih
    obtain ⟨z, xz, zy⟩ := exists_between xy
    rcases le_total (v i) (r z) with lo|hi
    · refine ⟨z, y, ax.trans xz, zy, yb, (Finset.forall_mem_insert _ _ _).mpr ⟨.inl lo, fun j hj => ?_⟩⟩
      exact (h j hj).imp_left (·.trans (K.real_strictMono xz).le)
    · refine ⟨x, z, ax, xz, zy.trans yb, (Finset.forall_mem_insert _ _ _).mpr ⟨.inr hi, fun j hj => ?_⟩⟩
      exact (h j hj).imp_right ((K.real_strictMono zy).le.trans ·)

structure Gap (l : ι → KC) (p : ι → Bool) (a b : ℝ) : Prop where
  lt : a < b
  low i : p i = false → -(l i).re ≤ r a
  up i : p i = true → r b ≤ -(l i).re

theorem diff_good {a b : ℝ} (h : a < b) :
    0 < r b - r a ∧ Low 0 (r b - r a) := by
  refine ⟨sub_pos.mpr (K.real_strictMono h), ?_⟩
  rw [← map_sub]
  zprice [sub_pos.mpr h]

variable {l : ι → KC} {p : ι → Bool} {a b : ℝ}

theorem Gap.separate (g : Gap l p a b) {i j} (ne : p i ≠ p j)
    {z : KC} (hz : z.re = (l i).re - (l j).re) : Low 0 z := by
  have big : r b - r a ≤ |z.re| := by
    rw [hz]
    cases hi : p i <;> cases hj : p j
    · exact (ne (hi.trans hj.symm)).elim
    · apply le_trans _ (le_abs_self _)
      linarith only [g.low i hi, g.up j hj]
    · apply le_trans _ (neg_le_abs _)
      linarith only [g.up i hi, g.low j hj]
    exact (ne (hi.trans hj.symm)).elim
  obtain ⟨hp, hl⟩ := diff_good g.lt
  rw [← abs_of_pos hp] at big
  zprice [hl.of_abs_le big]

def block (p : ι → Bool) (Y : Matrix ι ι KC) : Matrix ι ι KC :=
  .of fun i j => if p i = p j then Y i j else 0

def divOff (p : ι → Bool) (l : ι → KC) (Y : Matrix ι ι KC) : Matrix ι ι KC :=
  .of fun i j => if p i = p j then 0 else Y i j / (l j - l i)

theorem block_price (p : ι → Bool) (Y : Matrix ι ι KC) : valZ Y ≤ valZ (block p Y) := by
  refine valZ_le_valZ.mpr fun d hd => price_matrix_iff.mpr fun i j => ?_
  simp only [block, Matrix.of_apply]; split <;> zprice [hd]

theorem block_sub (p : ι → Bool) (Y Z : Matrix ι ι KC) :
    block p Y - block p Z = block p (Y - Z) := by
  ext i j : 1; simp only [block, Matrix.sub_apply, Matrix.of_apply]; split <;> simp

theorem Gap.div_price (g : Gap l p a b) (Y : Matrix ι ι KC) :
    valZ Y ≤ valZ (divOff p l Y) := by
  refine valZ_le_valZ.mpr fun d hd => price_matrix_iff.mpr fun i j => ?_
  simp only [divOff, Matrix.of_apply]; split
  · zprice []
  rename_i ne
  have h : Low 0 (l j - l i) := g.separate (Ne.symm ne) (by simp)
  zprice [hd, h]

theorem div_sub (Y Z : Matrix ι ι KC) :
    divOff p l Y - divOff p l Z = divOff p l (Y - Z) := by
  ext i j : 1; simp only [divOff, Matrix.sub_apply, Matrix.of_apply]
  split
  · exact sub_zero _
  exact (sub_div ..).symm

end
attribute [local zprice_rule block] block_price

variable {l : ι → KC} {p : ι → Bool} {a b : ℝ}

theorem Gap.sylvester (g : Gap l p a b) (Y : Matrix ι ι KC) :
    divOff p l Y * Matrix.diagonal l - Matrix.diagonal l * divOff p l Y = Y - block p Y := by
  ext i j : 1
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, divOff, block,
    Matrix.of_apply]; split
  · simp
  rename_i ne
  have h : Low 0 (l j - l i) := g.separate (Ne.symm ne) (by simp)
  rw [mul_comm (l i), ← mul_sub, div_mul_cancel₀ _ h.ne_zero, sub_zero]

def Blocks (p : ι → Bool) (E : Matrix ι ι KC) : Prop := ∀ i j, p i ≠ p j → E i j = 0

variable {B F G E : Matrix ι ι KC}

/-- Kill off-block entries. In the desired identity with D diagonal,
put X off-block and H block; then
X D - D X + H = E + E X - X H. Calling this common value Y,
recover X (`divOff`) and H (`block`) without loss by spectral separation.
Solve on Y by price contraction (price completeness). -/
theorem improve (g : Gap l p a b) (small : High 0 E) :
    ∃ X H : Matrix ι ι KC, High 0 X ∧ High 0 H ∧ Blocks p H ∧
      (Matrix.diagonal l + E) * (1 + X) = (1 + X) * (Matrix.diagonal l + H) := by
  obtain ⟨d, posD, pe⟩ := small
  let f (Y : Matrix ι ι KC) := E + E * divOff p l Y - divOff p l Y * block p Y
  have basin : BasinZ f {Y | Price d Y} := by
    refine ⟨⟨0, show Price d (0 : Matrix ι ι KC) from Price.zero⟩, .price _,
      fun Y hy Z hz => ⟨d, Price.sub hy hz⟩, ?_, d, posD, ?_⟩
    · intro Y (h : Price d Y)
      change Price d (E + _ - _)
      zprice [h, posD, pe, g.div_price Y]
    intro Y (hy : Price d Y) Z (hz : Price d Z) q h
    have diff : f Y - f Z =
        E * (divOff p l Y - divOff p l Z) - (divOff p l Y - divOff p l Z) * block p Y -
        divOff p l Z * (block p Y - block p Z) := by
      simp only [f, mul_sub, sub_mul]; abel
    rw [diff, div_sub, block_sub]
    zprice [h, hy, hz, pe, g.div_price Z, g.div_price (Y - Z)]
  obtain ⟨Y, (hy : Price d Y), ey⟩ := basin.existsUnique.exists
  refine ⟨divOff p l Y, block p Y, by zprice [hy, posD, g.div_price Y], by zprice [hy, posD],
    fun i j ne => by simp [block, ne], ?_⟩
  have e := g.sylvester Y
  unfold f at ey
  have s := e.trans (congrArg (· - block p Y) ey.symm)
  simp only [add_mul, mul_add, mul_one, one_mul]
  rw [sub_eq_iff_eq_add.mp s]
  abel

theorem Tunes.align (t : Tunes B F G l E) (g : Gap l p a b) :
    ∃ F' G' H, Tunes B F' G' l H ∧ Blocks p H := by
  obtain ⟨X, H, s, h, c, e⟩ := improve g t.small
  obtain ⟨det, cost⟩ := TrackBand.inverse_price_stable (G := 1)
    (by simp) (by rw [inv_one]; zprice [])
    (show High 0 (1 + X - 1) by simpa using s)
  refine ⟨F * (1 + X), (1 + X)⁻¹ * G, H, ⟨?_, by zprice [t.price, s], by zprice [t.cost, cost], h, ?_⟩, c⟩
  · rw [mul_assoc, ← mul_assoc G, t.pair, one_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det)]
  rw [← mul_assoc, t.intertwine, mul_assoc, e, mul_assoc]

def mask (p : ι → Bool) (b : Bool) : Matrix ι ι KC :=
  Matrix.diagonal fun i => if p i = b then 1 else 0

omit [Fintype ι] in
theorem mask_price (p : ι → Bool) (b) : Price 0 (mask p b) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [mask, Matrix.diagonal_apply]; split_ifs <;> zprice []

omit [Fintype ι] in
@[local simp] theorem mask_star (p : ι → Bool) (b) : (mask p b)ᴴ = mask p b := by
  simp [mask]

omit [Fintype ι] in
theorem mask_pair (p : ι → Bool) : mask p true + mask p false = 1 := by
  ext i j : 1; cases h : p i <;> simp [mask, Matrix.diagonal_apply, h, Matrix.one_apply]

theorem Blocks.mask_comm (c : Blocks p E) (b) : mask p b * E = E * mask p b := by
  ext i j : 1
  rw [mask, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ne : p i = p j
  · rw [ne, mul_comm]
  simp [c _ _ ne]

omit [Fintype ι] in
theorem Blocks.diag_add (c : Blocks p E) (l : ι → KC) : Blocks p (Matrix.diagonal l + E) := by
  intro i j ne
  have neq : i ≠ j := by rintro rfl; contradiction
  simp [c _ _ ne, neq]

theorem Gap.kill (g : Gap l p a b) {m : ι → KC} (real : ∀ i, (m i).re = (l i).re)
    {X H : Matrix ι ι KC} (s : High 0 E) (u : High 0 H)
    (off : ∀ i j, p i = p j → X i j = 0)
    (e : (Matrix.diagonal l + E) * X = X * (Matrix.diagonal m + H)) : X = 0 := by
  have d : valZ (X * H - E * X) ≤ valZ X := by
    have comm : X * H - E * X = Matrix.diagonal l * X - X * Matrix.diagonal m := by
      rw [add_mul, mul_add] at e
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [e, add_comm])
    refine valZ_le_valZ.mpr fun q h => price_matrix_iff.mpr fun i j => ?_
    by_cases ne : p i = p j
    · rw [off i j ne]; zprice []
    rw [comm] at h
    have t := price_matrix_iff.mp h i j
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (X _ _), ← sub_mul] at t
    have k : Low 0 (l i - m j) := g.separate ne (by simp [real])
    zprice [t, k]
  zprice [d, s, u]

def mirror (M : Matrix ι κ KC) := Mᴴᵀ

section
omit [DecidableEq ι] [Fintype ι]
omit [Fintype κ] in
@[local simp] theorem mirror_apply (M : Matrix ι κ KC) (i j) : mirror M i j = conj (M i j) := rfl

omit [Fintype α] in
theorem mirror_mul (M : Matrix ι κ KC) (N : Matrix κ α KC) :
    mirror (M * N) = mirror M * mirror N := by
  simp [mirror, Matrix.transpose_mul]

theorem Blocks.mirror (c : Blocks p E) : Blocks p (mirror E) := by
  intro i j ne; simp [c i j ne]
end
attribute [local simp] mirror_apply

theorem Tunes.invert (t : Tunes B F G l E) : F * G = 1 := mul_eq_one_comm.mp t.pair

/-- In the real case each sector is conjugation-stable. Indeed
the overlap G · bar(F) intertwines the two reduced matrices.
The intertwiner must be block: `Gap.kill` applied to its commutator
with the sector projection. -/
theorem Tunes.overlap (t : Tunes B F G l E) (g : Gap l p a b) (c : Blocks p E)
    (r : mirror B = B) (w) :
    mask p w * (G * mirror F) = (G * mirror F) * mask p w := by
  let A := Matrix.diagonal l + E
  have em : mirror A = Matrix.diagonal (star l) + mirror E := by
    ext i j : 1; simp [A, Matrix.diagonal_apply, apply_ite (conj : KC → KC)]
  have right := congrArg mirror t.intertwine
  rw [mirror_mul, r, mirror_mul] at right
  have left : A * G = G * B := by
    calc _ = G * (F * A) * G := by rw [← mul_assoc G, t.pair, one_mul]
         _ = _ := by unfold A; rw [← t.intertwine, mul_assoc, mul_assoc, t.invert, mul_one]
  let P := mask p w
  let Y := G * mirror F
  have eq : A * Y = Y * mirror A := by
    unfold Y
    rw [← mul_assoc, left, mul_assoc, right, mul_assoc]

  have hh : High 0 (mirror E) := by unfold mirror; zprice [t.small]
  change P * Y = Y * P
  refine sub_eq_zero.mp (g.kill (m := star l) (by simp) t.small hh ?_ ?_)
  · intro i j same
    unfold P
    rw [mask, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, same, mul_comm, sub_self]
  rw [← em]
  change A * _ = _
  have com : P * A = A * P := (c.diag_add l).mask_comm _
  have co : P * mirror A = mirror A * P := (c.diag_add l).mirror.mask_comm _
  rw [mul_sub, sub_mul, ← mul_assoc, ← com, mul_assoc, ← mul_assoc A Y, eq, mul_assoc Y,
    ← co]
  simp only [mul_assoc]

theorem mask_id (p : ι → Bool) (w) : mask p w * mask p w = mask p w := by
  simp [mask, Matrix.diagonal_mul_diagonal]

omit [Fintype ι] in
theorem mirror_mask (p : ι → Bool) (w) : mirror (mask p w) = mask p w := by
  simp [mirror, mask]

theorem Tunes.fixed (t : Tunes B F G l E) (g : Gap l p a b) (c : Blocks p E)
    (r : mirror B = B) (w) :
    (F * mask p w * G) * mirror (F * mask p w) = mirror (F * mask p w) := by
  rw [mirror_mul, mirror_mask, mul_assoc, ← mul_assoc G, mul_assoc F, ← mul_assoc (mask p w),
    t.overlap g c r, mul_assoc (G * _), mask_id, mul_assoc G, ← mul_assoc, t.invert, one_mul]

section
omit [DecidableEq ι]

/-! ## Dual charges
In Schur coordinates tuned as above, dual evolution is y' = -(D+E)† y.
Test squared length; half its derivative is the real inner product
of y with -(D+E)y. Error term relative to squared length has strictly
positive valuation, so costs less than any strictly positive standard
slack (`tip`). Sector readings and squared length metrics inherit. -/

def gram (U : Matrix ι κ KC) := U * Uᴴ

omit [Fintype ι] in
@[local simp] theorem gram_star (U : Matrix ι κ KC) : (gram U)ᴴ = gram U := by simp [gram]

theorem test_mul (U : Matrix ι κ KC) (x y) :
    test (U *ᵥ x) y = test x (Uᴴ *ᵥ y) := by
  simp only [test, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem test_gram (U : Matrix ι κ KC) (x) :
    test (gram U *ᵥ x) x = qₗ (Uᴴ *ᵥ x) := by
  rw [gram, ← Matrix.mulVec_mulVec, test_mul]; rfl

theorem test_flux {U : Matrix ι κ KC} {A : Matrix κ κ KC} (e : B * U = U * A) (x) :
    test (gram U *ᵥ x) (-Bᴴ *ᵥ x) = test (-A *ᵥ (Uᴴ *ᵥ x)) (Uᴴ *ᵥ x) := by
  rw [← Matrix.conjTranspose_neg, ← test_mul, gram, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.neg_mul, e, ← Matrix.mul_neg, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, test_mul, ← Matrix.mulVec_mulVec]

theorem test_add (x y z : ι → KC) : test (x + y) z = test x z + test y z := by
  simp [test, add_dotProduct]

end
attribute [local simp] gram_star

theorem test_charge (l : ι → KC) (E : Matrix ι ι KC) (x) :
    test (-(Matrix.diagonal l + E) *ᵥ x) x =
      (∑ i, (-(l i).re * (x i).abs ^ 2)) +
      test (-E *ᵥ x) x := by
  rw [neg_add, Matrix.add_mulVec, test_add]
  congr 1
  rw [test, dotProduct, Matrix.neg_mulVec, KC.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.mulVec_diagonal, KC.sq_abs, KC.normSq_apply]; ring

omit [DecidableEq ι] in
theorem tip (s : High 0 E) (lt : a < b) (x) :
    |test (-E *ᵥ x) x| ≤ (K.real b - K.real a) * qₗ x := by
  obtain ⟨pos, low⟩ := diff_good lt
  by_cases z : qₗ x = 0
  · simp [(qₗ_eq_zero x).mp z, test, qₗ]
  obtain ⟨q, h⟩ := exists_exact z
  have px : Price (q / 2) x := (qₗ_price x).mp (by zprice [h])
  have nn := mul_nonneg pos.le (qₗ_nonneg x)
  have st : High q (test (-E *ᵥ x) x) := by unfold test; zprice [s, px]
  exact ((st.abs_lt (show Low q ((K.real b - K.real a) * qₗ x) by zprice [low, h])).le.trans_eq
    (abs_of_nonneg nn))

theorem charge_upper (s : High 0 E) (lt : a < b) {x}
    (h : ∀ i, x i ≠ 0 → -(l i).re ≤ K.real a) :
    test (-(Matrix.diagonal l + E) *ᵥ x) x ≤ K.real b * qₗ x := by
  rw [test_charge]
  apply le_trans (add_le_add (b := K.real a * qₗ x) ?_ ((le_abs_self _).trans (tip s lt x)))
  · rw [sub_mul]; exact le_of_eq (by abel)
  rw [qₗ_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases z : x i = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right (h i z) (sq_nonneg _)

theorem charge_lower (s : High 0 E) (lt : a < b) {x}
    (h : ∀ i, x i ≠ 0 → K.real b ≤ -(l i).re) :
    K.real a * qₗ x ≤ test (-(Matrix.diagonal l + E) *ᵥ x) x := by
  rw [test_charge]
  apply le_trans _ (add_le_add (a := K.real b * qₗ x) ?_ (abs_le.mp (tip s lt x)).1)
  · rw [sub_mul]; exact le_of_eq (by abel)
  rw [qₗ_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases z : x i = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_right (h i z) (sq_nonneg _)

theorem Tunes.recover (t : Tunes B F G l E) {x} (h : Price a (Fᴴ *ᵥ x)) :
    Price (a - 6 * Fintype.card ι) x := by
  have h' : Price (a - 6 * Fintype.card ι) (Gᴴ *ᵥ Fᴴ *ᵥ x) := by zprice [h, t.cost]
  rwa [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, t.invert,
    Matrix.conjTranspose_one, Matrix.one_mulVec] at h'

theorem stable (s : Price (-4) B) (safe : ∀ z : KC, Root B z → |z.re| ≤ 0.898) :
    ∃ N, Rest B 0.8985 N ∧ Recover N (0 : Matrix ι ι KC) := by
  obtain ⟨F, G, l, E, t, h⟩ := tune s
  refine ⟨gram F, ⟨gram_star _, by unfold gram; zprice [t.price],
    fun x => by rw [test_gram]; exact qₗ_nonneg _, fun x => ?_⟩,
    fun q x hx _ => t.recover ((qₗ_price _).mp (by rwa [test_gram] at hx))⟩
  rw [test_flux t.intertwine, test_gram, ← show K.real 0.8985 = 0.8985 by norm_num [map_ofNat]]
  apply charge_upper t.small (show 0.898 < _ by norm_num)
  intro i _
  rw [show K.real 0.898 = 0.898 by norm_num [map_ofNat]]
  exact (neg_le_abs _).trans (safe _ (h i))

theorem Tunes.slice (t : Tunes B F G l E) (c : Blocks p E) (w) :
    B * (F * mask p w) = F * mask p w * (Matrix.diagonal l + E) := by
  rw [← mul_assoc, t.intertwine, mul_assoc, ← (c.diag_add l).mask_comm, mul_assoc]

theorem mask_supp (p : ι → Bool) (w x i)
    (h : ((F * mask p w)ᴴ *ᵥ x) i ≠ 0) : p i = w := by
  by_contra ne
  rw [Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, mask_star] at h
  simp [mask, Matrix.mulVec_diagonal, ne] at h

/-- After complex Schur analysis. Metric N on the rest; S columns
giving readings with strong growth (`gram S` is their energy matrix).
S G projects to this fast-decaying primal subspace, also containing
the conjugate columns. -/
structure Seed (B : Matrix ι ι KC) (u v : ℝ) (N S G : Matrix ι ι KC) : Prop where
  lo : 0.901 < u
  mid : u < v
  hi : v < 0.939
  price : Price 0 S
  cost : Price (-6 * Fintype.card ι) G
  fixed : S * G * S = S
  conjugate : S * G * mirror S = mirror S
  invariant : ∃ A : Matrix ι ι KC, B * S = S * A
  growth (x) : K.real v * test (gram S *ᵥ x) x ≤ test (gram S *ᵥ x) (-Bᴴ *ᵥ x)
  rest : Rest B (K.real u) N
  recover : Recover N S

omit [DecidableEq ι] in
theorem pick (l : ι → KC) : ∃ p a b, Gap l p a b ∧ 0.901 < a ∧ b < 0.939 := by
  obtain ⟨a, b, h, lt, k, d⟩ := gap (fun i => -(l i).re) (show 0.901 < 0.939 by norm_num) Finset.univ
  refine ⟨fun i => decide (K.real b ≤ -(l i).re), a, b, ⟨lt, fun i ne =>
    (d i (Finset.mem_univ i)).resolve_right (of_decide_eq_false ne), fun i => of_decide_eq_true⟩, h, k⟩

theorem seed (s : Price (-4) B) (r : mirror B = B) :
    ∃ u v N S G, Seed B u v N S G := by
  obtain ⟨_, _, l, _, t₀, -⟩ := tune s
  obtain ⟨p, a, b, g, lo, hi⟩ := pick l
  obtain ⟨u, au, ub⟩ := exists_between g.lt
  obtain ⟨v, uv, vb⟩ := exists_between ub
  obtain ⟨F, G, E, t, c⟩ := t₀.align g
  refine ⟨u, v, gram (F * mask p false), F * mask p true, G, ⟨lo.trans au, uv, vb.trans hi,
    by zprice [t.price, mask_price p true], t.cost, ?_, t.fixed g c r _, ⟨_, t.slice c true⟩,
    ?_, ⟨gram_star _, by unfold gram; zprice [t.price, mask_price p false],
    fun x => by rw [test_gram]; exact qₗ_nonneg _, ?_⟩, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc G, t.pair, one_mul, mul_assoc, mask_id]
  · intro x
    rw [test_flux (t.slice c true), test_gram]
    exact charge_lower t.small vb (fun i ne => g.up i (mask_supp _ _ _ _ ne))
  · intro x
    rw [test_flux (t.slice c false), test_gram]
    exact charge_upper t.small au (fun i ne => g.low i (mask_supp _ _ _ _ ne))
  intro q x h₁ h₂
  rw [test_gram, qₗ_price] at h₁
  have d := h₂.add h₁
  rw [← Matrix.add_mulVec, ← Matrix.conjTranspose_add, ← mul_add, mask_pair, mul_one] at d
  exact t.recover d

/-! ## Realification
Instead of choosing pairs of conjugate roots for a real Schur basis,
just add the conjugate energy matrix on the expanding sector. This sum
`paper S` is real PSD and has the same range (`Seed.conjugate`). It has
the required growth bound by adding the estimate on conjugate input.
Spectral theorem writes it as Gram of T = W d (W isometry,
d invertible diagonal). Readings through T dominate the old ones by
construction. We need:
* W spans exactly our sector. Indeed, it's fixed by S G (`fixed`) by
  factoring, and its range contains S by PSD (`filled`). Hence invariant.
* Inverse diagonal has good cost (`price`). Indeed for Z dual frame
  W(d⁻¹)†, T† Z = 1 gives S† Z cheap by domination. Insert S G
  right before W in d⁻¹ = Z† W.

Thus restricting B to W gives the Report after diagonal scaling.
-/

section
omit [DecidableEq ι] [Fintype ι] [Fintype κ]
theorem cast_inj : Function.Injective (cast (ι := ι) (κ := κ)) := by
  intro M N e
  ext i j
  have h := congrArg (fun A : Matrix ι κ KC => (A i j).re) e
  simpa using h

@[local simp] theorem mirror_cast (M : Matrix ι κ K) : mirror (cast M) = cast M := by
  ext <;> simp

theorem cast_price_iff (M : Matrix ι κ K) : Price a (cast M) ↔ Price a M := by
  simp [price_matrix_iff, price_ofK_iff]

theorem is_cast {M : Matrix ι κ KC} (h : mirror M = M) : ∃ A, cast A = M := by
  refine ⟨M.map KC.re, ?_⟩
  ext i j
  · simp
  have q := congrArg (fun X : Matrix ι κ KC => (X i j).im) h
  simp at q ⊢
  linarith only [q]

@[local simp] theorem mirror_adj (M : Matrix ι κ KC) : mirror Mᴴ = (mirror M)ᴴ := by ext <;> simp

def cv (x : ι → K) : ι → KC := fun i => x i
@[local simp] theorem cv_app (x : ι → K) (i) : cv x i = x i := rfl

end
attribute [local simp] mirror_cast mirror_adj cv_app

omit [DecidableEq ι] in
theorem test_cv (x y : ι → K) : test (cv x) (cv y) = x ⬝ᵥ y := by
  simp [test, dotProduct]

section
omit [DecidableEq ι]

omit [Fintype ι] in
theorem cast_vec (M : Matrix ι κ K) (x) : cast M *ᵥ cv x = cv (M *ᵥ x) := by
  ext i : 1
  simp [Matrix.mulVec, dotProduct, KC.ofK_sum]

theorem test_comm (x y : ι → KC) : test x y = test y x := by
  simp [test, dotProduct, mul_comm]

theorem test_star (x y : ι → KC) : test (star x) (star y) = test x y := by
  simp [test, dotProduct]

omit [Fintype ι] in
theorem mirror_vec (M : Matrix ι κ KC) (x) :
    star (M *ᵥ x) = mirror M *ᵥ star x := by
  ext i : 1
  simp [Matrix.mulVec, dotProduct]

def paper (S : Matrix ι ι KC) := gram S + gram (mirror S)

variable {N S : Matrix ι ι KC}

theorem paper_real (S : Matrix ι ι KC) : mirror (paper S) = paper S := by
  have h : mirror (gram S) = gram (mirror S) := by rw [gram, mirror_mul, mirror_adj]; rfl
  rw [paper, ← h]; ext i j : 1; simp [add_comm]

theorem test_paper (S : Matrix ι ι KC) (x) :
    test (paper S *ᵥ x) x = qₗ (Sᴴ *ᵥ x) + qₗ ((mirror S)ᴴ *ᵥ x) := by
  rw [paper, Matrix.add_mulVec, test_add, test_gram, test_gram]

theorem paper_fixed (h : Seed B a b N S G) : S * G * paper S = paper S := by
  rw [paper, mul_add, gram, gram, ← mul_assoc, h.fixed, ← mul_assoc _ (mirror S), h.conjugate]

theorem paper_growth (h : Seed B a b N S G) (r : mirror B = B) (x) :
    K.real b * test (paper S *ᵥ x) x ≤ test (paper S *ᵥ x) (-Bᴴ *ᵥ x) := by
  rw [paper, Matrix.add_mulVec, test_add, test_add, mul_add]
  apply add_le_add (h.growth _)
  have second := h.growth (star x)
  have adj : mirror (-Bᴴ) = -Bᴴ := by
    have t : mirror (-Bᴴ) = -mirror Bᴴ := by ext; all_goals simp
    rw [t, mirror_adj, r]
  rw [← test_star _ (star x), ← test_star _ (-Bᴴ *ᵥ star x), mirror_vec, mirror_vec, star_star, adj,
    gram, mirror_mul, mirror_adj] at second
  exact second

end

structure Frame (S : Matrix ι ι KC) where
  m : ℕ
  bound : m ≤ Fintype.card ι
  w : Matrix ι (Fin m) K
  d : Matrix (Fin m) (Fin m) K
  o : Matrix (Fin m) (Fin m) K
  iso : wᵀ * w = 1
  dp : Price 0 d
  pair : d * o = 1
  dia i j : i ≠ j → o i j = 0
  factor : paper S = gram (cast (w * d))

variable {N S : Matrix ι ι KC}

omit [Fintype κ] [DecidableEq ι] in
theorem cast_iso [DecidableEq κ] {U : Matrix ι κ K} (u : Uᵀ * U = 1) :
    (cast U)ᴴ * cast U = 1 := by
  rw [← cast_transpose, ← cast_mul, u, cast_one]

theorem frame (s : Price 0 S) : Nonempty (Frame S) := by
  classical
  obtain ⟨H, e⟩ := is_cast (paper_real S)
  have sym : Hᵀ = H := cast_inj (by simp [cast_transpose, e, paper])
  obtain ⟨U, l, u, h⟩ := axes H sym
  have pH : Price 0 H := (cast_price_iff H).mp (by rw [e]; unfold paper gram mirror; zprice [s])
  have pl (i) : Price 0 (l i) := by
    have pu := (cast_price_iff U).mp (iso_price (cast_iso u))
    have q : Price 0 (Uᵀ * H * U) := by zprice [pu, pH]
    rw [h] at q
    simpa using price_matrix_iff.mp q i i
  have pos (i) : 0 ≤ l i := by
    have nn : 0 ≤ test (cv (U.col i)) (cast H *ᵥ cv (U.col i)) := by
      rw [test_comm, e, test_paper]
      exact add_nonneg (qₗ_nonneg _) (qₗ_nonneg _)
    rw [cast_vec, test_cv] at nn
    change 0 ≤ (Uᵀ * (H * U)) i i at nn
    simpa [← mul_assoc, h] using nn
  let t := (Fintype.equivFin {i // l i ≠ 0}).symm
  let k := Subtype.val ∘ t
  have inj := Subtype.val_injective.comp t.injective
  let d i := K.sqrt (l (k i))
  have sq i : d i ^ 2 = l (k i) := K.sq_sqrt (pos _)
  have ne i : d i ≠ 0 := fun z => (t i).prop (show l (k i) = 0 by rw [← sq, z]; simp)
  refine ⟨⟨_, Fintype.card_subtype_le _, Matrix.of (fun i j => U i (k j)),
    Matrix.diagonal d, Matrix.diagonal (fun i => (d i)⁻¹), ?_, ?_, ?_,
    fun i j g => Matrix.diagonal_apply_ne _ g, ?_⟩⟩
  · ext i j
    change (Uᵀ * U) (k i) (k j) = _
    have hi : Function.Injective k := inj
    simp [u, Matrix.one_apply, hi.eq_iff]
  · refine price_matrix_iff.mpr fun i j => ?_
    rw [Matrix.diagonal_apply]; split
    · zprice [sq i, pl (k i)]
    · zprice []
  · simp [Matrix.diagonal_mul_diagonal, ne]
  have hh : H = U * Matrix.diagonal l * Uᵀ := by
    rw [← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.mp u, one_mul, mul_assoc, mul_eq_one_comm.mp u, mul_one]
  rw [gram, ← cast_transpose, ← cast_mul, ← e, hh]
  congr 1
  symm
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Fintype.sum_of_injective k inj _ _ (fun x out => ?_) (fun x => ?_)
  · have z : l x = 0 := by
      by_contra nz
      exact out ⟨t.symm ⟨x, nz⟩, by simp [k]⟩
    simp [Matrix.mul_diagonal, z]
  · simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Matrix.of_apply]
    rw [← sq]; ring

namespace Frame
omit [DecidableEq ι]
variable (f : Frame S)

def W := cast f.w
def T := cast (f.w * f.d)
def Z := f.W * (cast f.o)ᴴ

theorem w_iso : f.Wᴴ * f.W = 1 := cast_iso f.iso

theorem right : f.o * f.d = 1 := mul_eq_one_comm.mp f.pair

theorem dual : f.Tᴴ * f.Z = 1 := by
  rw [T, Z, W, cast_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (cast f.w),
    cast_iso f.iso, Matrix.one_mul, ← Matrix.conjTranspose_mul, ← cast_mul, f.right, cast_one,
    Matrix.conjTranspose_one]

theorem expand : f.T * cast f.o = f.W := by
  rw [T, ← cast_mul, Matrix.mul_assoc, f.pair, Matrix.mul_one, W]

theorem cheap (x) (h : Price a (f.Tᴴ *ᵥ x)) : Price a (Sᴴ *ᵥ x) := by
  rw [← qₗ_price]
  refine Price.of_le ?_ (qₗ_nonneg _) (le_add_of_nonneg_right (qₗ_nonneg ((mirror S)ᴴ *ᵥ x)))
  rw [← test_paper, f.factor, test_gram, qₗ_price]
  exact h

omit [Fintype κ] in
theorem cheap_mat (M : Matrix ι κ KC) (h : Price a (f.Tᴴ * M)) : Price a (Sᴴ * M) := by
  refine price_matrix_iff.mpr fun i j => ?_
  exact price_pi_iff.mp (f.cheap (M.col j)
    (price_pi_iff.mpr fun k => price_matrix_iff.mp h k j)) i

theorem fixed (h : Seed B a b N S G) : S * G * f.W = f.W := by
  have link : paper S * f.Z = f.T := by
    rw [f.factor, gram, Matrix.mul_assoc]
    change f.T * (f.Tᴴ * f.Z) = _
    rw [f.dual, Matrix.mul_one]
  rw [← f.expand, ← link, ← Matrix.mul_assoc, ← Matrix.mul_assoc, paper_fixed h]

theorem price (h : Seed B a b N S G) : Price (-6 * Fintype.card ι) f.o := by
  have eq : cast f.o = (Sᴴ * f.Z)ᴴ * G * f.W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc f.Zᴴ,
      Matrix.mul_assoc, f.fixed h, Z, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, f.w_iso, Matrix.mul_one]
  have low := f.cheap_mat f.Z (a := 0) (by rw [f.dual]; zprice [])
  rw [← cast_price_iff, eq]
  zprice [low, h.cost, iso_price f.w_iso]

theorem filled : f.W * (f.Wᴴ * S) = S := by
  classical
  have elim : f.Tᴴ * (1 - f.W * f.Wᴴ) = 0 := by
    rw [T, cast_mul, Matrix.conjTranspose_mul]
    change _ * f.Wᴴ * _ = _

    rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc f.Wᴴ,
      f.w_iso, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have eq : Sᴴ * (1 - f.W * f.Wᴴ) = 0 :=
    zero_of_price (fun q => f.cheap_mat _ (by rw [elim]; exact Price.zero))
  replace eq := congrArg Matrix.conjTranspose eq
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.sub_mul, Matrix.one_mul,
    sub_eq_zero, Matrix.mul_assoc] at eq
  exact eq.symm

theorem reduce (h : Seed B a b N S G) :
    B * f.W = f.W * (f.Wᴴ * (B * f.W)) := by
  obtain ⟨A, e⟩ := h.invariant
  have d : B * f.W = S * (A * (G * f.W)) := by
    rw [← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc S, f.fixed h]
  rw [d, ← Matrix.mul_assoc f.Wᴴ, ← Matrix.mul_assoc f.W, f.filled]

theorem expanding (h : Seed B a b N S G) (r : mirror B = B) {A : Matrix (Fin f.m) (Fin f.m) K}
    (e : B * f.T = f.T * cast (-Aᵀ)) (x) :
    K.real b * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have t := paper_growth h r (f.Z *ᵥ cv x)
  rw [f.factor] at t
  change _ * test (gram f.T *ᵥ _) _ ≤ test (gram f.T *ᵥ _) _ at t
  rw [test_gram, test_flux e, Matrix.mulVec_mulVec, f.dual, Matrix.one_mulVec,
    cast_neg, neg_neg, cast_transpose, test_mul, Matrix.conjTranspose_conjTranspose,
    cast_vec, test_cv] at t
  change _ * test (cv x) (cv x) ≤ _ at t
  rwa [test_cv] at t

end Frame

theorem report (s : Price (-4) B) (r : mirror B = B) : Nonempty (Report B) := by
  obtain ⟨u, v, N, S, G, h⟩ := seed s r
  obtain ⟨f⟩ := frame h.price
  have mw : mirror f.W = f.W := mirror_cast _
  obtain ⟨C, e⟩ := is_cast (M := f.Wᴴ * (B * f.W)) (by simp [mirror_mul, mw, r])
  have pc : Price (-4) C := by
    rw [← cast_price_iff, e]; zprice [iso_price f.w_iso, s]
  let A := -(f.o * C * f.d)ᵀ
  have a : -Aᵀ = f.o * C * f.d := by simp [A]
  have c : B * f.W = f.W * cast C := by rw [e]; exact f.reduce h
  have eq : B * f.T = f.T * cast (-Aᵀ) := by
    rw [a, cast_mul, cast_mul, ← Matrix.mul_assoc f.T, ← Matrix.mul_assoc f.T, f.expand,
      ← c, Frame.T, cast_mul, Matrix.mul_assoc, Frame.W]
  refine ⟨⟨f.m, f.bound, u, v, h.lo, h.mid, h.hi, N, f.w, f.d, f.o, A, C, f.iso, f.pair, f.dia,
    by rw [cast_mul]; exact c,
    by rw [a, mul_assoc (f.o * C), f.pair, mul_one],
    (cast_price_iff _).mp (iso_price f.w_iso), f.dp, f.price h,
    by unfold A; zprice [f.price h, pc, f.dp], pc,
    h.rest, f.expanding h r eq,
    fun q x hx hi => h.recover _ _ hx (f.cheap _ hi)⟩⟩

/-! ## Standard scored limit
Schur again for nonsingularity: read shadows of unitary columns to
triangularize also in the limit; nonzero eigenvalue shadows give
nonsingularity. Apply after restricting to scored columns (in isometric
coordinates); their modes necessarily decay strongly by change of basis
and the expansion inequality.
-/

section
omit [DecidableEq ι]

def re (x : ι → KC) := fun i => (x i).re
def im (x : ι → KC) := fun i => (x i).im

theorem test_parts (x y : ι → KC) :
    test x y = re x ⬝ᵥ re y + im x ⬝ᵥ im y := by
  simp [test, dotProduct, re, im, Finset.sum_add_distrib]

theorem test_left (z : KC) (x : ι → KC) :
    test (z • x) x = z.re * test x x := by
  simp only [test, dotProduct, KC.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp; ring

theorem cast_parts (A : Matrix ι ι K) (x) :
    re (cast A *ᵥ x) = A *ᵥ re x ∧ im (cast A *ᵥ x) = A *ᵥ im x := by
  constructor <;> ext <;> simp [Matrix.mulVec, dotProduct, re, im]

theorem detect {A : Matrix ι ι K} {d : K}
    (h : ∀ x, d * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x)
    {z : KC} (v : Root (cast (-Aᵀ)) z) : d ≤ -z.re := by
  obtain ⟨x, n, e⟩ := v
  rw [cast_neg, cast_transpose, Matrix.neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at e
  have t : 0 < qₗ x := (qₗ_nonneg x).lt_of_ne' (mt (qₗ_eq_zero _).mp n)
  apply le_of_mul_le_mul_right _ t

  change d * test x x ≤ -z.re * test x x
  rw [← KC.neg_re, ← test_left, ← e, test_mul, Matrix.conjTranspose_conjTranspose, test_parts, test_parts,
    (cast_parts _ _).1, (cast_parts _ _).2, mul_add]
  exact add_le_add (h _) (h _)

theorem carry [DecidableEq κ] {W : Matrix ι κ KC} {L : Matrix κ ι KC}
    {A : Matrix κ κ KC} (left : L * W = 1)
    (e : B * W = W * A) {z} (v : Root A z) : Root B z := by
  obtain ⟨x, n, h⟩ := v
  refine ⟨W *ᵥ x, fun q => n ?_, ?_⟩
  · rw [← Matrix.one_mulVec x, ← left, ← Matrix.mulVec_mulVec, q, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]

variable {M : Matrix ι κ KC} {M₀ : Matrix ι κ ℂ}

omit [Fintype ι] [Fintype κ] in
theorem sh_star (h : Shadows M M₀) : Shadows Mᴴ M₀ᴴ :=
  shadows_matrix_iff.mpr fun i j => (h.entry j i).conj

omit [Fintype ι] [Fintype α] in
theorem sh_mul (h : Shadows M M₀) {V : Matrix κ α KC} {V₀ : Matrix κ α ℂ}
    (g : Shadows V V₀) : Shadows (M * V) (M₀ * V₀) :=
  shadows_matrix_iff.mpr fun i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Shadows.sum fun k _ => (h.entry i k).mul (g.entry k j)

omit [Fintype κ] in
theorem sh_iso [DecidableEq κ] (u : Mᴴ * M = 1) : Limited M := by
  refine limited_matrix_iff.mpr fun i j => limited_norm_iff.mp ?_
  have q : qₗ (M.col j) = 1 := by
    change ((Mᴴ * M) j j).re = 1; simp [u]
  have l : (M i j).abs ^ 2 ≤ 1 := (qₗ_le (M.col j) i).trans_eq q
  exact Limited.one.of_le (KC.abs_nonneg _) (by nlinarith only [l])

omit [Fintype ι] [Fintype κ] in
theorem sh_cast {A : Matrix ι κ K} {A₀ : Matrix ι κ ℝ} (h : Shadows A A₀) :
    Shadows (cast A) (A₀.map Complex.ofReal) :=
  shadows_matrix_iff.mpr fun i j => (h.entry i j).ofK

omit [Fintype ι] [Fintype κ] in
theorem limited_cast {A : Matrix ι κ K} (h : Limited (cast A)) : Limited A := by
  refine limited_matrix_iff.mpr fun i j => ?_
  simpa using (limited_complex_iff.mp (limited_matrix_iff.mp h i j)).1

theorem reduce_shadow [DecidableEq κ] {W : Matrix ι κ K} {C : Matrix κ κ K}
    (iso : Wᵀ * W = 1) (step : B * cast W = cast W * cast C)
    {B₀ : Matrix ι ι ℂ} (h : Shadows B B₀) :
    ∃ W₀ C₀, Shadows W W₀ ∧ Shadows C C₀ ∧ W₀ᵀ * W₀ = 1 ∧
      B₀ * (W₀.map Complex.ofReal) = (W₀ * C₀).map Complex.ofReal := by
  obtain ⟨W₀, w⟩ := limited_cast (sh_iso (cast_iso iso))
  have sw := sh_cast w
  have lim := sh_mul (sh_star sw) (sh_mul h sw)
  rw [step, ← Matrix.mul_assoc, cast_iso iso, Matrix.one_mul] at lim
  obtain ⟨C₀, c⟩ := limited_cast lim.limited
  refine ⟨W₀, C₀, w, c, ?_, ?_⟩
  · have z : Shadows (Wᵀ * W) (W₀ᵀ * W₀) := shadows_matrix_iff.mpr fun i j => by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Shadows.sum fun k _ => (w.entry k i).mul (w.entry k j)
    rw [iso] at z
    exact z.uniq .one
  refine (sh_mul h sw).uniq ?_
  rw [step, ← cast_mul]
  exact sh_cast (shadows_matrix_iff.mpr fun i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Shadows.sum fun k _ => (w.entry i k).mul (c.entry k j))

end

theorem nonsingular {belt : K} {B₀ : Matrix ι ι ℂ} (h : Shadows (belt • B) B₀)
    (nz : ∀ z, Root B z → ¬ Shadows (belt • z) 0) : B₀.det ≠ 0 := by
  obtain ⟨U, u, tri⟩ := schur B
  obtain ⟨V, v⟩ := sh_iso u
  have s := sh_mul (sh_star v) (sh_mul h v)
  rw [Matrix.smul_mul, Matrix.mul_smul] at s
  let A := Vᴴ * (B₀ * V)
  let : LinearOrder ι := LinearOrder.lift' pos (Fintype.equivFin ι).injective
  have t : A.BlockTriangular id := by
    intro i j lt
    have e := s.entry i j
    rw [Matrix.smul_apply, tri i j lt, smul_zero] at e
    exact e.uniq .zero
  have d : A.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular t]
    refine Finset.prod_ne_zero_iff.mpr fun i _ eq => nz _ (root u tri i) ?_
    rw [← eq]; exact s.entry i i
  unfold A at d
  rw [Matrix.det_mul, Matrix.det_mul] at d
  exact left_ne_zero_of_mul (right_ne_zero_of_mul d)

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem cast_scale (b : K) (A : Matrix ι κ K) : cast (b • A) = b • cast A := by
  ext i j : 1; simp; rw [Algebra.smul_def]; rfl

theorem nonsingular_real {belt : K} {A : Matrix ι ι K} {A₀ : Matrix ι ι ℝ}
    (h : Shadows (belt • A) A₀) (nz : ∀ z, Root (cast A) z → ¬ Shadows (belt • z) 0) :
    A₀.det ≠ 0 := by
  have s := sh_cast h
  rw [cast_scale] at s
  intro eq
  apply nonsingular s nz
  have e := Complex.ofRealHom.map_det A₀
  rw [eq, map_zero] at e
  exact e.symm

omit [DecidableEq ι] in
theorem scored_limit {p : Pins} {b : TrackBand p}
    {f : TrackGraph p ι} {r sharp d W}
    (he : b.Exception r sharp d) (hw : b.Scored f d W)
    {belt : K} {B₀} (hB : Shadows (belt • b.gen f) B₀)
    (hn : ∀ (l : KC) (y : ι → KC), y ≠ 0 → b.gen f *ᵥ y = l • y →
      l.re < -0.9 → ¬ Shadows (belt • l) 0) :
    ∃ W₀ C₀, Shadows W W₀ ∧ Shadows (belt • d.C) C₀ ∧ W₀ᵀ * W₀ = 1 ∧
      B₀ * (W₀.map Complex.ofReal) = (W₀ * C₀).map Complex.ofReal ∧ C₀.det ≠ 0 := by
  have w : b.gen f * cast W = cast W * cast d.C := by rw [← cast_mul]; exact hw.intertwine
  have step : (belt • b.gen f) * cast W = cast W * cast (belt • d.C) := by
    rw [cast_scale, Matrix.smul_mul, Matrix.mul_smul, w]
  obtain ⟨W₀, C₀, x, y, j, k⟩ := reduce_shadow hw.iso step hB
  refine ⟨W₀, C₀, x, y, j, k, nonsingular_real y (fun z v => ?_)⟩
  obtain ⟨t, n, m⟩ := carry (cast_iso hw.iso) w v
  apply hn _ _ n m
  have neg : K.real d.γhi ≤ -z.re := by
    refine detect he.expanding (carry (W := cast d.P) (L := cast (d.P⁻¹)) ?_ ?_ v)
    · rw [← cast_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he.det), cast_one]
    rw [← cast_mul, ← cast_mul, he.change_basis]
  have hi := K.real_strictMono (show 0.9 < d.γhi by linarith only [he.lo, he.gap])
  rw [show K.real 0.9 = 0.9 by norm_num [map_ofNat]] at hi
  linarith only [hi, neg]

end Capsule
end

open ZoomCalc Pins TrackBand

public theorem trackTheory [GenericTheory] [ExpansionTheory] : TrackTheory where
  narrow h := h.keep
  tail_comm h := h.quiet
  chart g h := h.chart g
  mixed g h i _ test := h.estimate g i test
  gap g h _ excited price := g.elliptic.deep h excited price
  sharp_x c r := c.sharp_x r
  graph g h := TrackBand.graph g h
  refine_price g e h := refine_graph g e h
  real g e h := graph_real g e h
  stable g e h safe _ hr := by
    obtain ⟨N, t, u⟩ := Capsule.stable (h.price_gen g)
      (fun z ⟨x, ne, eq⟩ => safe z x ne eq)
    exact use_stable g h e hr t u
  exception g e h _ r real _ hr := by
    obtain ⟨z, m⟩ := graph_real g e h r real
    obtain ⟨d⟩ := Capsule.report (h.price_gen g)
      (Matrix.ext (fun i j => m i j))
    exact use_report g h r z e hr d
  inverse g h := by
    obtain ⟨Y, k⟩ := resolver g h
    exact ⟨Y, k.herm, k.bound, fun _ => k.narrow, k.excited, k.left, k.right⟩
  scored_limit e w := Capsule.scored_limit e w
  simultaneous b := Selection.simultaneous b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.trackTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
