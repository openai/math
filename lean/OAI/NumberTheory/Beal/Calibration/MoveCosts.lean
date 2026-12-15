module

public import OAI.NumberTheory.Beal.Calibration.MoveBounds
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter
open Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

namespace GS

/-!
## Orthogonalization with a given order of rows
-/
section Gram

variable {i j : Type*} [Fintype i] [Fintype j]

/-- Row Gram matrix. -/
def gram (A : Matrix i j ℂ) : Matrix i i ℂ :=
  A * Aᴴ

/-- Log covolume (over ℂ). -/
def vol [DecidableEq i] (A : Matrix i j ℂ) : ℝ :=
  log ‖(gram A).det‖ / 2

omit [Fintype i] in
lemma norm_gram_apply (A : Matrix i j ℂ) (x : i) :
    ‖gram A x x‖ = ∑ y, ‖A x y‖ ^ 2 := by
  have : gram A x x = Complex.ofReal (∑ y, ‖A x y‖ ^ 2) := by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  positivity

omit [Fintype i] in
lemma gram_rows (A : Matrix i j ℂ) {k : Type*} (f : k → i) :
    gram (A.submatrix f id) = (gram A).submatrix f f := rfl

lemma gram_mul {k : Type*} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    gram (L * A) = L * gram A * Lᴴ := by
  simp [gram, Matrix.mul_assoc]

lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} (h : IsUnit A) :
    (gram A).PosDef := by
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit h)

lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1)
    (A : Matrix i j ℂ) :
    (gram (L * A)).det = (gram A).det := by
  simp [gram_mul, h]

lemma vol_zero [DecidableEq i] {A : Matrix i i ℂ} (h : A.det = 1) :
    vol A = 0 := by
  simp [vol, gram, h]

/-- Eliminate below the diagonal, using rows in order of increasing rank. -/
structure Orth (r : i → ℕ) (A : Matrix i j ℂ) where
  inj : Function.Injective r
  pos : (gram A).PosDef
  L : Matrix i i ℂ
  diag (x : i) : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram (L * A) x y = 0

lemma orth_exists {r : i → ℕ} {A : Matrix i j ℂ} (hr : Function.Injective r)
    (ha : (gram A).PosDef) : Nonempty (Orth r A) := by
  let := LinearOrder.lift' r hr
  let : LocallyFiniteOrderBot i :=
    ⟨fun x => {y | y < x}, fun x => {y | y ≤ x}, by simp, by simp⟩
  let M := LDL.lowerInv ha
  have hd : (∏ x, M x x) ≠ 0 := by
    rw [← M.det_of_isLowerTriangular (fun _ _ h => LDL.isLowerTriangular_lowerInv ha h)]
    exact (isUnit_iff_isUnit_det M |>.mp (isUnit_of_invertible M)).ne_zero
  let D := diagonal fun x => (M x x)⁻¹
  refine ⟨hr, ha, D * M, ?_, ?_, ?_⟩
  · intro x
    rw [diagonal_mul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hd x (Finset.mem_univ _))]
  · intro x y h
    rw [diagonal_mul, show M x y = 0 from LDL.isLowerTriangular_lowerInv ha h, mul_zero]
  · intro x y h
    rw [Matrix.mul_assoc, gram_mul, gram_mul, ← LDL.diag_eq_lowerInv_conj]
    simp [D, LDL.diag, h]

namespace Orth
variable {r : i → ℕ} {A : Matrix i j ℂ} (O : Orth r A)

/-- Log lengths after elimination. -/
def len (x : i) : ℝ :=
  log ‖gram (O.L * A) x x‖ / 2

lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular _ (fun _ _ h => O.tri h)]
  simp [O.diag]

lemma nz (x : i) : 0 < ‖gram (O.L * A) x x‖ := by
  classical
  have u : IsUnit O.L := by
    rw [isUnit_iff_isUnit_det, O.det]
    exact isUnit_one
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit u)).diag_pos.ne'

lemma norm (x : i) :
    ∑ y, ‖(O.L * A) x y‖ ^ 2 = exp (2 * O.len x) := by
  rw [len, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (O.nz x), norm_gram_apply]

lemma total [DecidableEq i] :
    ∑ x, O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular (gram (O.L * A)) (fun _ _ h => O.off (ne_of_lt h)), norm_prod,
    log_prod (fun x _ => (O.nz x).ne')]

/-- Sum of lengths over an initial segment. -/
lemma initial {k : Type*} [Fintype k] [DecidableEq k] (f : k → i)
    (hf : Function.Injective f)
    (h : ∀ x y, y ∉ Set.range f → r (f x) < r y) :
    ∑ x, O.len (f x) = vol (A.submatrix f id) := by
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id := by
    ext x z
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hf _ _ ?_ (fun _ => rfl)
    intro y hy
    rw [O.tri (h x y hy), zero_mul]
  let W : Orth (r ∘ f) (A.submatrix f id) := {
    inj := O.inj.comp hf
    pos := O.pos.submatrix hf
    L := O.L.submatrix f f
    diag _ := O.diag _
    tri := O.tri
    off := by intro x y hxy; rw [H]; exact O.off (hf.ne hxy) }
  rw [← W.total]
  simp [len, W, H, gram_rows]

end Orth
end Gram

/-!
## Lift lengths on the X alphabet to the full alphabet

The matrix has blocks `[A cA; 0 I]` where `c=0` in pure and negative moves
and `c=1` in the mixed move. We can process the X rows first even if
depths are negative (in that case `c=0`); the Z rows simply need projection
off the X row space. So given an orthogonalization for A, we build a
certificate (`exists_lift`) by block formulas. There is a toll, negligible
as the Z column log-scale w goes to −∞ and zero if `c=0`.
-/
section MoveLift

variable {r : Coord m → ℕ} {A : Matrix (Coord m) (Coord m) ℂ}

section
variable (w c : ℝ)

/-- Log-length increment from replicating a row on Z columns with factor c. -/
def toll : ℝ :=
  log (1 + c ^ 2 * exp (2 * w)) / 2

@[simp] lemma toll_zero : toll w 0 = 0 := by simp [toll]

def corr : ℝ :=
  -(c * exp (2 * w)) / (1 + c ^ 2 * exp (2 * w))

lemma exp_toll : exp (2 * toll w c) = 1 + c ^ 2 * exp (2 * w) := by
  rw [toll, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log]
  positivity

lemma corr_norm :
    (corr w c) ^ 2 + (corr w c * c + 1) ^ 2 * exp (2 * w)
      = exp (2 * (w - toll w c)) := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  ring

variable (O : Orth r A)

def liftedL : Matrix (Letter m) (Letter m) ℂ :=
  .fromBlocks O.L 0 (corr w c • A⁻¹) 1

lemma liftedL_mul (ha : A.det = 1) :
    liftedL w c O * fromBlocks A (c • A) 0 1 =
      fromBlocks (O.L * A) (c • (O.L * A)) (corr w c • 1) ((corr w c * c + 1) • 1) := by
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ (ha.symm ▸ isUnit_one),
    add_smul, mul_smul]
  exact smul_comm _ _ _

def lengths : Letter m → ℝ :=
  Sum.elim (fun i => O.len i + toll w c) (fun _ => w - toll w c)

lemma norm_lifted (ha : A.det = 1) (i : Letter m) :
    ∑ j, ‖(liftedL w c O * (fromBlocks A (c • A) 0 1 : Matrix (Letter m) (Letter m) ℂ)) i j‖ ^ 2 *
      exp (2 * Act.logScale w j) = exp (2 * lengths w c O i) := by
  rw [liftedL_mul w c O ha, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [Act.logScale, lengths, -Complex.ofReal_add, -Complex.ofReal_mul]
        using corr_norm w c
    all_goals intro j _ h; simp [Ne.symm h]

lemma total_lifted (ha : A.det = 1) :
    ∑ i, lengths w c O i = ∑ i : Letter m, Act.logScale w i := by
  rw [Fintype.sum_sum_type (f := Act.logScale w), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total,
    vol_zero ha]

def liftedRank (r : Coord m → ℕ) : Letter m → ℕ :=
  Sum.elim r (fun _ => Finset.univ.sup r + 1)

lemma tri_lifted {h : Coord m → ℝ}
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (i j : Letter m) (hne : liftedL w c O i j ≠ 0) :
    i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h (fun _ => 0) i ≤
      Sum.elim h (fun _ => 0) j := by
  rcases i with i | i <;> rcases j with j | j
  · rcases lt_trichotomy (r j) (r i) with e | e | e
    · exact Or.inr ⟨e, hr i j e⟩
    · rw [O.inj e]; exact Or.inl rfl
    · exact (hne (O.tri e)).elim
  · exact (hne rfl).elim
  · right
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ j)), hc ?_ j⟩
    intro hz
    exact hne (by simp [liftedL, corr, hz])
  · left
    simpa [liftedL, one_apply] using hne

end

lemma exists_lift (a : Act K m) (w c : ℝ) (h : Coord m → ℝ) (r : Coord m → ℕ)
    (M : (K →+* ℂ) → Matrix (Coord m) (Coord m) ℂ) (P : (K →+* ℂ) → ℝ)
    (hmat : ∀ σ : K →+* ℂ, a.mat.map (fun x => σ x) =
      fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1)
    (hh : a.h = Sum.elim h (fun _ => 0))
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M σ)), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = (∑ σ, P σ) + Module.finrank ℚ K * (∑ i, h i) * toll w c := by
  let O (σ) : Orth r (M σ) :=
    (orth_exists hi (gram_pos (by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one))).some
  let V : a.Vol w := {
    len σ := lengths w c (O σ)
    lo σ := liftedL w c (O σ)
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, (O σ).diag]
    tri σ i j hne := hh.symm ▸ tri_lifted w c (O σ) hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact (norm_lifted w c (O σ) (hdet σ) i).le
    total σ := total_lifted w c (O σ) (hdet σ) }
  refine ⟨V, ?_⟩
  unfold Act.Vol.pred
  rw [Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [V, lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]

/-- A rank function with the first block up front. -/
def front : Coord m → ℕ :=
  Sum.elim (fun i => (Fintype.equivFin _ i).val)
    (fun i => Fintype.card (XCoord m) + i.val)

lemma front_lt (i : XCoord m) (j : Fin 2) : front (.inl i) < front (m := m) (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt (Nat.le_add_right _ _)

lemma front_injective : Function.Injective (front (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext h))
  · exact (front_lt i j).ne h |>.elim
  · exact (front_lt j i).ne' h |>.elim
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))

/-- With second block up front. -/
def back : Coord m → ℕ :=
  Sum.elim (fun i => 2 + (Fintype.equivFin _ i).val) (fun i => i.val)

lemma back_lt (i : XCoord m) (j : Fin 2) : back (m := m) (.inr j) < back (.inl i) :=
  lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)

lemma back_injective : Function.Injective (back (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))
  · exact (back_lt i j).ne' h |>.elim
  · exact (back_lt j i).ne h |>.elim
  · exact congrArg _ (Fin.ext h)

def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap (𝓞 K) K)

omit [NumberField K] in
lemma det_map (M : Matrix (Coord m) (Coord m) (𝓞 K)) (hd : M.det = 1) (σ : K →+* ℂ) :
    (M.map (emb σ)).det = 1 :=
  ((emb σ).map_det M).symm.trans (hd ▸ _root_.map_one (emb σ))

lemma lift_xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K))
    (h : Coord m → ℝ) (w : ℝ) (r : Coord m → ℕ) (P : (K →+* ℂ) → ℝ)
    (hdet : M.det = 1) (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M.map (emb σ))), ∑ i, h i * O.len i = P σ) :
    ∃ V : (Act.xOnly M h).Vol w, V.pred = ∑ σ, P σ := by
  have hmat (σ : K →+* ℂ) : (Act.xOnly M h).mat.map (emb σ) =
      fromBlocks (M.map (emb σ)) ((0 : ℝ) • M.map (emb σ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Act.xOnly, one_apply, apply_ite (emb σ)]
  simpa using exists_lift (Act.xOnly M h) w 0 h r (fun σ => M.map (emb σ)) P
    hmat (det_map M hdet) rfl (by simp) hi hr hpred

end MoveLift

/-!
## Volumes via graph metric

Cipher rows `C = [I, -L]` and `Y = [0, I]`. The residual `proj` of Y after
eliminating C has Gram matrix inverse to the graph metric Xi. This gives
volume formulas for appending a flag row to C.
-/
section MoveGraph

variable (s : Input K) (σ : K →+* ℂ)

def linear : Matrix (XCoord s.m) (Fin 2) ℂ := s.L.map (emb σ)

def localJ : ℝ := log ‖(s.Xi σ).det‖ / 2

lemma sum_localJ :
    ∑ σ, localJ s σ = Module.finrank ℚ K * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl

lemma xi_eq : s.Xi σ = 1 + (linear s σ)ᴴ * linear s σ := rfl

lemma xi_pos : (s.Xi σ).PosDef :=
  .add_posSemidef .one (posSemidef_conjTranspose_mul_self (linear s σ))

lemma xi_ne : (s.Xi σ).det ≠ 0 := (xi_pos s σ).det_pos.ne'

def C : Matrix (XCoord s.m) (Coord s.m) ℂ := fromCols 1 (-(linear s σ))

def Y : Matrix (Fin 2) (Coord s.m) ℂ := fromCols 0 1

def H : Matrix (Fin 2) (XCoord s.m) ℂ := (s.Xi σ)⁻¹ * (linear s σ)ᴴ

/-- Orthogonal residual of Y after eliminating C. -/
def proj : Matrix (Fin 2) (Coord s.m) ℂ := Y s + H s σ * C s σ

lemma det_gram_C : (gram (C s σ)).det = (s.Xi σ).det := by
  simp [C, gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact det_one_add_mul_comm _ _

lemma vol_C : vol (C s σ) = localJ s σ := by rw [vol, det_gram_C]; rfl

lemma rows_cipher :
    (cipher s).map (emb σ) = fromRows (C s σ) (Y s) := by
  ext (i | i) (j | j) <;> simp [cipher, C, Y, linear, one_apply, apply_ite (emb σ)]

lemma proj_eq :
    proj s σ = fromCols (H s σ) (s.Xi σ)⁻¹ := by
  have d : 1 - H s σ * linear s σ = (s.Xi σ)⁻¹ := by
    rw [H, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ← xi_eq, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ))]
  rw [← d]
  ext i (j | j) <;> simp [proj, Y, C, sub_eq_add_neg]

lemma orth_proj : proj s σ * (C s σ)ᴴ = 0 := by
  simp [proj_eq, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]

lemma gram_proj : gram (proj s σ) = (s.Xi σ)⁻¹ := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc _ (C s σ)ᴴ,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

lemma vol_proj : vol (proj s σ) = -localJ s σ := by
  simp [vol, gram_proj, localJ, neg_div]

lemma det_gram_rows {i : Type*} [Fintype i] [DecidableEq i] (F : Matrix i (Fin 2) ℂ) :
    (gram (fromRows (C s σ) (F * Y s))).det =
      (s.Xi σ).det * (F * (s.Xi σ)⁻¹ * Fᴴ).det := by
  let L : Matrix (XCoord s.m ⊕ i) (XCoord s.m ⊕ i) ℂ :=
    fromBlocks 1 0 (F * H s σ) 1
  have hd : L.det = 1 := by simp [L]
  have he : L * fromRows (C s σ) (F * Y s) = fromRows (C s σ) (F * proj s σ) := by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  rw [← det_gram_mul hd, he, gram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show F * proj s σ * (C s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj]

end MoveGraph

/-!
## Costs for pure and mixed moves

Use `Orth.initial` on the relevant prefixes of A: cipher rows
(`head_len`) and cipher-plus-flag rows (`seg_len`).
-/
section MoveForward

variable (s : Input K)

lemma head_len (σ : K →+* ℂ) {A : Matrix (Coord s.m) (Coord s.m) ℂ}
    (O : Orth front A) (h : A.submatrix Sum.inl id = C s σ) :
    ∑ i, O.len (.inl i) = localJ s σ := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  · exact (hj ⟨_, rfl⟩).elim
  exact front_lt i j

lemma exists_pure (U t : ℝ) (htu : t ≤ U) (w : ℝ) :
    ∃ V : (Act.pure s U t).Vol w, V.pred = (U - t) * finrank ℚ K * s.j := by
  rw [mul_assoc, ← sum_localJ, Finset.mul_sum]
  refine lift_xOnly _ _ w front _ (cipher_det s) front_injective ?_ ?_
  · rintro (i | i) (j | j) h
    · exact le_rfl
    · exact (front_lt i j).not_gt h |>.elim
    · exact htu
    · exact le_rfl
  · intro σ O
    have h := O.total
    rw [vol_zero (det_map _ (cipher_det s) σ), Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type]
    simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      ← head_len s σ O (by rw [rows_cipher]; rfl)]
    linear_combination t * h

variable (v : FinPlace K) (σ : K →+* ℂ)

def basisA : Matrix (Coord s.m) (Coord s.m) ℂ := (cipherFlag s v).map (emb σ)

lemma basisA_det : (basisA s v σ).det = 1 := det_map _ (cipherFlag_det s v) σ

lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = C s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, C, linear, one_apply, apply_ite (emb σ)]

def seg : XCoord m ⊕ Unit → Coord m := Sum.map id (fun _ => 0)

theorem seg_injective : Function.Injective (@seg m) :=
  Function.injective_id.sumMap (Function.injective_of_subsingleton _)

theorem seg_lt (i : XCoord m ⊕ Unit) (j : Coord m) (h : j ∉ Set.range seg) :
    front (seg i) < front j := by
  obtain j | j := j
  · exact (h ⟨.inl j, rfl⟩).elim
  obtain i | i := i
  · exact front_lt i j
  fin_cases j
  · exact (h ⟨.inr (), rfl⟩).elim
  exact Nat.lt_succ_self _

def α : Fin 2 → ℂ := fun i => (s.flag v).α i

def flg : Matrix Unit (Fin 2) ℂ := .of (fun _ => α s v)

lemma seg_rows : (basisA s v σ).submatrix seg id =
    fromRows (C s σ) (flg s v * Y s) := by
  ext (i | _) j
  · exact congrFun (congrFun (basisA_head s v σ) i) j
  · obtain j | j := j <;>
      simp [basisA, cipherFlag, seg, Y, flg, α]

lemma seg_det :
    (gram ((basisA s v σ).submatrix seg id)).det =
      (s.Xi σ).det * ((α s v ᵥ* (s.Xi σ)⁻¹) ⬝ᵥ α s v) := by
  rw [seg_rows, det_gram_rows, det_unique (n := Unit)]
  simp only [flg, α, Matrix.mul_apply, vecMul, dotProduct, of_apply, conjTranspose_apply,
    star_intCast]

lemma seg_len (O : Orth front (basisA s v σ)) :
    (∑ i, O.len (.inl i)) + O.len (.inr 0) =
      localJ s σ / 2 + (s.flag v).fee (s.Xi σ) := by
  have hlen := O.initial seg seg_injective seg_lt
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun i : Unit => _), vol, seg_det] at hlen
  have ne : (gram ((basisA s v σ).submatrix seg id)).det ≠ 0 :=
    (O.pos.submatrix seg_injective).det_pos.ne'
  rw [seg_det, mul_ne_zero_iff] at ne
  refine hlen.trans ?_
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr ne.1) (norm_ne_zero_iff.mpr ne.2), localJ]
  unfold α
  simp only [Flag.fee]
  ring

lemma pred_flag (U t : ℝ) (O : Orth front (basisA s v σ)) :
    ∑ i, flagH s U t v i * O.len i =
      (U - t) * localJ s σ + (s.flag v).w * (s.flag v).fee (s.Xi σ) := by
  have h := O.total
  rw [vol_zero (basisA_det s v σ), Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  linear_combination
    (t - (s.flag v).w / 2) * h +
    (U - t - (s.flag v).w / 2) * head_len s σ O (basisA_head s v σ) +
    (s.flag v).w * seg_len s v σ O

lemma flagH_front {U t : ℝ} (h : t + (s.flag v).w / 2 ≤ U)
    (i j : Coord s.m) (hij : front j < front i) :
    flagH s U t v i ≤ flagH s U t v j := by
  have hh : t - (s.flag v).w / 2 ≤ t + (s.flag v).w / 2 := by
    linarith only [(s.flag v).w_nonneg]
  rcases i with i | i <;> rcases j with j | j
  · exact le_rfl
  · exact (front_lt i j).not_gt hij |>.elim
  · fin_cases i
    · exact h
    · exact hh.trans h
  · have : j < i := Nat.lt_of_add_lt_add_left hij
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    rw [hi, hj]
    exact hh

lemma exists_mix (U t : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (w : ℝ) :
    ∃ V : (Act.mix s U t v).Vol w,
      V.pred = (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v +
        finrank ℚ K * (∑ i, flagH s U t v i) * toll w 1 := by
  have hS : ∑ σ, (s.flag v).fee (s.Xi σ) = finrank ℚ K * s.S v := by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl
  rw [mul_assoc (U - t), mul_comm _ (s.flag v).w, mul_assoc (s.flag v).w, ← hS,
    ← sum_localJ, Finset.mul_sum, Finset.mul_sum (a := (s.flag v).w),
    ← Finset.sum_add_distrib]
  refine exists_lift _ w 1 _ front (basisA s v) _ ?_ (basisA_det s v) rfl ?_ front_injective
    (flagH_front s v hu) (fun σ => pred_flag s v σ U t)
  · intro σ
    change (Act.mix s U t v).mat.map (emb σ) = _
    ext (i | i) (j | j) <;> simp [Act.mix, basisA, one_apply, apply_ite (emb σ)]
  · exact fun _ i => (Act.mix_h_mem s v ht hu (.inl i)).1

lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num)
  have h'' := tendsto_exp_atBot.comp (h'.const_mul_atBot (show (0 : ℝ) < 2 by norm_num))
  simpa [toll, Function.comp_def] using ((h''.const_add 1).log (by simp)).div_const 2

lemma eventually_mix (U t ε : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε := by
  filter_upwards [(tendsto_toll.const_mul
      (finrank ℚ K * ∑ i, flagH s U t v i)).eventually
        (ge_mem_nhds (a := ε) (by simpa using he))] with D hD
  obtain ⟨V, hV⟩ := exists_mix s v U t ht hu (-2 * log D)
  exact ⟨V, hV.trans_le (by gcongr)⟩

end MoveForward

/-!
## Negative move

Use the two padded rows to facilitate a unimodular completion. The
initial segment (`sent`) is now the pair `n Y + [B I] C`.
Choose B by archimedean lattice rounding so that this pair approximates
n times the projected rows (`approx_sent`); the identity block is
acceptable because the two padded rows have coefficient zero in the
projection matrix H.
-/
section MoveBackward

variable (s : Input K)

def shearCol (n : ℕ) : Matrix (XCoord s.m) (Fin 2) (𝓞 K) :=
  fromRows 0 ((n - 1 : 𝓞 K) • 1)

variable (n : ℕ) (B : Matrix (Fin 2) (Fin s.m) (𝓞 K))

def backward : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) * cipher s

lemma backward_det : (backward s n B).det = 1 := by
  let R := Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  have h : (fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) : R) =
      (fromBlocks 1 0 (fromCols B 1) 1 : R) * fromBlocks 1 (shearCol s n) 0 1 := by
    simp [fromBlocks_multiply, shearCol, fromCols_mul_fromRows, sub_smul]
  simp [backward, h, cipher_det]

def negativeMove (hn : 0 < n) : Trans s where
  N := n
  pos := hn
  A := fromCols B 1
  mat := backward s n B
  unit := by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one
  row i := by
    funext j
    rw [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
    simp [one_apply, -Fintype.sum_sum_type, -Fin.sum_univ_two]

variable (σ : K →+* ℂ)

/-- Last two rows. -/
def sent : Matrix (Fin 2) (Coord s.m) ℂ :=
  ((backward s n B).map (emb σ)).submatrix Sum.inr id

lemma sent_eq :
    sent s n B σ = (n : ℂ) • Y s + fromCols (B.map (emb σ)) 1 * C s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher]
  rw [fromBlocks_map, fromBlocks_mul_fromRows, fromCols_map,
    Matrix.map_smulₛₗ _ (emb σ) _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) (by simp), Matrix.smul_mul, Matrix.one_mul]
  exact (add_comm _ _)

lemma sent_pos : (gram (sent s n B σ)).PosDef := by
  rw [sent, gram_rows]
  apply PosDef.submatrix _ Sum.inr_injective
  apply gram_pos
  rw [isUnit_iff_isUnit_det, det_map _ (backward_det s n B)]
  exact isUnit_one

lemma pred_negative (U t : ℝ) (O : Orth back ((backward s n B).map (emb σ))) :
    ∑ i, pureH s (-U) (-t) i * O.len i = (U - t) * vol (sent s n B σ) := by
  have h := O.total
  rw [vol_zero (det_map _ (backward_det s n B) σ), Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  · simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    linear_combination -U * h
  · rintro i (j | j) hj
    · exact back_lt j i
    · exact (hj ⟨j, rfl⟩).elim

lemma H_star :
    H s (star σ) = (H s σ).map conj := by
  have hL : linear s (star σ) = (linear s σ).map conj := rfl
  have hX : s.Xi (star σ) = (s.Xi σ).map conj := by
    rw [xi_eq, xi_eq, hL, Matrix.map_add _ (by simp),
      Matrix.map_one _ (by simp) (by simp), Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]
  have hI : (s.Xi (star σ))⁻¹ = ((s.Xi σ)⁻¹).map conj := by
    apply Matrix.inv_eq_left_inv
    rw [hX, ← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ)),
      Matrix.map_one _ (by simp) (by simp)]
  rw [H, H, hL, hI, Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]

lemma H_dummy (i j : Fin 2) : H s σ i (.inr j) = 0 := by
  simp [H, Matrix.mul_apply, linear, s.Ldummy]

lemma approx_sent :
    ∃ b : ℕ → Matrix (Fin 2) (Fin s.m) (𝓞 K), ∀ σ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • sent s n (b n) σ) atTop (𝓝 (proj s σ)) := by
  choose x hx using fun i j =>
    ArchApprox.approximate (fun σ => H s σ i (.inl j)) (fun σ => by rw [H_star]; rfl)
  let b (n : ℕ) := Matrix.of (fun i j => x i j n)
  refine ⟨b, fun σ => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • fromCols ((b n).map (emb σ)) 1)
      atTop (𝓝 (H s σ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr ?_)
    rintro (j | j)
    · exact hx i j σ
    · simp only [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
      have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
      simpa only [zero_mul] using ht.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hc : Continuous (fun M : Matrix _ _ ℂ => Y s + M * C s σ) :=
    continuous_const.add (continuous_id.matrix_mul continuous_const)
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), Matrix.smul_mul]

lemma continuousAt_vol {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) : ContinuousAt vol A := by
  have hc : Continuous (fun M : Matrix i j ℂ => ‖(gram M).det‖) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm
  exact (hc.continuousAt.log (norm_ne_zero_iff.mpr h)).div_const _

lemma vol_smul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    vol (z • A) = vol A + Fintype.card i * log ‖z‖ := by
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
      (norm_ne_zero_iff.mpr h), log_pow, log_pow, vol]
  push_cast
  ring

lemma exists_sent_le (u ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ B,
      ∑ σ, u * vol (sent s n B σ) ≤
        u * finrank ℚ K * (2 * log n - s.j) + ε := by
  obtain ⟨b, hb⟩ := approx_sent s
  have ht (σ) : Tendsto (fun n : ℕ => vol (sent s n (b n) σ) - 2 * log n)
      atTop (𝓝 (-localJ s σ)) := by
    rw [← vol_proj]
    have hne : (gram (proj s σ)).det ≠ 0 := by
      rw [gram_proj, det_nonsing_inv]
      simp [xi_ne]
    refine ((continuousAt_vol hne).tendsto.comp (hb σ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,
      vol_smul (sent_pos s n (b n) σ).det_pos.ne' _
        (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
    simp [sub_eq_add_neg]
  have hsum := (tendsto_finsetSum Finset.univ (fun σ _ => ht σ)).const_mul u
  obtain ⟨n, hn, hk⟩ := ((eventually_gt_atTop 0).and
    (hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  refine ⟨n, hn, b n, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_localJ, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hk
  rw [← Finset.mul_sum]
  linear_combination hk

lemma exists_neg (U t ε : ℝ) (htu : t ≤ U) (he : 0 < ε) :
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U - t) * finrank ℚ K * (2 * log T.N - s.j) + ε := by
  obtain ⟨n, hn, B, hB⟩ := exists_sent_le s (U - t) ε he
  refine ⟨negativeMove s n B hn, fun w => ?_⟩
  have hr (i j) (h : back j < back i) : pureH s (-U) (-t) i ≤ pureH s (-U) (-t) j := by
    rcases i with i | i <;> rcases j with j | j
    · exact le_rfl
    · exact neg_le_neg htu
    · exact (back_lt j i).not_gt h |>.elim
    · exact le_rfl
  obtain ⟨V, hV⟩ := lift_xOnly _ _ w _ _ (backward_det s n B) back_injective hr
    (fun σ => pred_negative s n B σ U t)
  exact ⟨V, hV.trans_le hB⟩

end MoveBackward

end GS

public theorem movesAPI (s : Input K) : MovesAPI s where
  pure U t _ := GS.exists_pure s U t
  mix U t v := GS.eventually_mix s v U t
  neg U t ε _ := GS.exists_neg s U t ε

end OAI.NumberTheory.Beal.Calibration
