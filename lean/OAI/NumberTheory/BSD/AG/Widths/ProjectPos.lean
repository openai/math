module

public import OAI.NumberTheory.BSD.AG.Widths.Project

/-!
# Positivity of the real-width projection

Predictably, the linear projection to real widths respects positivity:
first keep the diagonal blocks, then average with conjugation in the E block.
-/

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

private theorem real_pos {M : Matrix Axis Axis ℂ} (h : M.PosSemidef) :
    (Matrix.of fun i j => ((M i j).re : ℂ)).PosSemidef := by
  have e : (Matrix.of fun i j => ((M i j).re : ℂ)) =
      (2 : ℝ)⁻¹ • (M + M.transpose) := by
    ext1 i j
    rw [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      ← h.isHermitian.apply j i]
    apply Complex.ext <;> simp
    ring
  rw [e]
  exact (h.add h.transpose).smul (by norm_num)

/-- Restrict to the divided block of color c (zero-pad). -/
private noncomputable def blockMat (W : Width) (c : Color) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j =>
    if (i.color = c ∧ i.div) ∧ (j.color = c ∧ j.div) then W i j else 0

private theorem block_pos {W : Width} (h : W.mat.PosSemidef) (c : Color) :
    (blockMat W c).PosSemidef := by
  -- Realize this as a submatrix using a fresh axis.
  obtain ⟨s, hs⟩ := W.exists_in
  obtain ⟨k, hk, -⟩ := exists_fresh_axis c true s
  let f (i : Axis) := if i.color = c ∧ i.div then i else k
  have e : blockMat W c = W.mat.submatrix f f := by
    ext1 i j
    rw [blockMat, Matrix.of_apply, Matrix.submatrix_apply]
    by_cases hi : i.color = c ∧ i.div
    · by_cases hj : j.color = c ∧ j.div
      · rw [ite_eq_left ⟨hi, hj⟩]; simp only [f, ite_eq_left hi, ite_eq_left hj]
      · rw [ite_eq_right fun h => hj h.2, show f j = k from ite_eq_right hj]
        exact (hs.2 hk).symm
    · rw [ite_eq_right fun h => hi h.1, show f i = k from ite_eq_right hi]
      exact (hs.1 hk).symm
  exact e ▸ h.submatrix f

private theorem decomp (W : Width) :
    (projectEntries W).mat =
      (Matrix.of fun i j => ((blockMat W .E i j).re : ℂ)) +
      blockMat W .M +
      Matrix.diagonal (fun i => if i.div then 0 else projectEntry i i (W i i)) := by
  ext1 i j
  change projectEntry i j (W i j) = _
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, blockMat, blockMat,
    Matrix.of_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
    cases hd : i.div
    · simp
    · cases hc : i.color <;> simp [projectEntry, hc]
  rw [Matrix.diagonal_apply_ne _ h, add_zero]
  generalize W i j = z
  rw [projectEntry]
  cases i.color <;> cases j.color <;>
    by_cases hd : i.div = true ∧ j.div = true <;> simp [h, hd]

/-- Keeping only the allowed blocks and taking real parts on E
preserves positivity. -/
public theorem projectEntries_nonneg {W : Width} (h : 0 ≤ W) :
    0 ≤ projectEntries W := by
  have hw : W.mat.PosSemidef := FMat.nonneg_iff.mp h
  rw [FMat.nonneg_iff]
  change (projectEntries W).mat.PosSemidef
  rw [decomp]
  refine ((real_pos (block_pos hw .E)).add (block_pos hw .M)).add
    (Matrix.PosSemidef.diagonal ?_)
  intro i
  change (0 : ℂ) ≤ if i.div then 0 else _
  split
  · exact le_rfl
  · rw [projectEntry, ite_eq_left ⟨rfl, .inl rfl⟩]
    have hd : 0 ≤ W i i := hw.diag_nonneg
    split
    · exact ⟨hd.1, rfl⟩
    · exact hd

/-- Real-width projection preserves positivity. -/
public theorem projectWidth_nonneg {W : Width} (h : 0 ≤ W) :
    0 ≤ projectWidth W := by
  have he : (projectEntries W).mat.PosSemidef :=
    FMat.nonneg_iff.mp (projectEntries_nonneg h)
  rw [FMat.nonneg_iff, projectWidth_def]
  exact (he.add he.conjTranspose).smul (a := (2 : ℝ)⁻¹) (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)

public theorem projectWidth_mono : Monotone projectWidth := by
  intro U V h
  exact sub_nonneg.mp (map_sub projectWidth V U ▸ projectWidth_nonneg (sub_nonneg.mpr h))

end OAI.NumberTheory.BSD
