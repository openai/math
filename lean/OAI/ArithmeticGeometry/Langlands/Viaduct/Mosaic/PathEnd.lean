module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Density
import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Canvas.Span

/-!
Path witness for a recoverable array.

When the bit is itself recovered, the closed path span contains
the bit. Therefore in the nondegenerate case, splitting off a row endpoint
changes the joint readout of the bit with some path.

MS comparison: `bridge:paths`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI.NumberTheory.Langlands.Grid
open scoped RealInnerProductSpace

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
namespace Canvas

variable (c : Canvas)

private lemma split_path (law : ArrayLaw c.r c.μ) (hl : 0 < c.density) (hr : c.density < 1)
    (i i' j : ℕ) (ne : i ≠ i') :
    ∃ p ∈ paths (i, j), noRow i' p ∧
      c.r (.inf (.var (i, j)) p) ≠ c.r (.inf (.var (i', j)) p) := by
  by_contra! same
  have zero : ⟪c.vec (.var (i, j)) - c.vec (.var (i', j)), c.fit (i, j)⟫ = 0 := by
    apply c.orth_plane (c.fit_fresh ne j.lt_succ_self.ne)
    rintro p ⟨path, row, _⟩
    rw [inner_sub_left, inner_vec, inner_vec, same p path row, sub_self]
  have pair : (i', j) ≠ (i, j) := ne_of_apply_ne Prod.fst ne.symm
  rw [← c.recovered law, inner_sub_left, inner_self, inner_vec,
    c.fabric.single, c.fabric.pair pair] at zero
  linarith only [zero, mul_pos hl (sub_pos.mpr hr)]

end Canvas

/-- There is a discrepancy when splitting the row endpoint. Here only
the last two steps of the path witness are exposed. -/
public theorem path_witness {r : Word → ℝ} {ρ : ℝ} {μ : Measure Pattern}
    (hf : Fabric r ρ) (law : ArrayLaw r μ) (hl : 0 < ρ) (hr : ρ < 1) :
    ∃ (i i' k j l : ℕ) (w : Word),
      i ≠ i' ∧ i ≠ k ∧ i' ≠ k ∧ j ≠ l ∧
      (∀ t ∈ w.inks, t.1 ≠ i' ∧ t.1 ≠ k ∧ t.2 ≠ j) ∧
      let p : Word := .inf (.inf w (.var (k, l))) (.var (k, j))
      r (.inf (.var (i, j)) p) ≠ r (.inf (.var (i', j)) p) := by
  let c : Canvas := { μ, r, prob := law.prob, density := ρ, fabric := hf, word := law.word }
  obtain ⟨i, i', ne⟩ := exists_pair_ne ℕ
  obtain ⟨j⟩ : Nonempty ℕ := inferInstance
  obtain ⟨p, ⟨path, off⟩, row, diff⟩ := c.split_path law hl hr i i' j ne
  change Canvas.Walk i j p at path
  cases path with
  | one => exact (off (by simp)).elim
  | @step l k _ w path freshRow freshCol =>
    rw [Canvas.noRow_inf, Canvas.noRow_inf] at row
    have hk : k ≠ i' := by simpa [Canvas.noRow] using row.2
    exact ⟨i, i', k, j, l, w, ne, path.row_ne freshRow, hk.symm, (path.col_ne freshCol).symm,
      fun t ht => ⟨row.1.1 t ht, freshRow t ht, freshCol t ht⟩, diff⟩

end OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic
