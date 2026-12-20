module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Mark
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-!
# Real-rational row for a step; backing walls for markers

Marker pencils use the `Step` predicate, which is defined with a row
possibly using Gaussian coefficients. A step with rational-real entries
can be expressed using a rational-real row. We can use a row of the
matrix itself.

This yields `MarkSteps` on standard wall domains as well as domains
of two kinds.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion

namespace HMat.Step

variable {H : HMat ℕ}

theorem sq_row (h : H.Step) (i : ℕ) :
    (QMat.unitRow i * H.mat).sq = H.diagonal i • H := by
  apply HMat.ext_apply
  intro a b
  simp only [HMat.mat_sq, QMat.col_mul_row_apply, QMat.adj_apply,
    QMat.unitRow_mul_apply, H.star_apply, HMat.mat_smul, QMat.smul_apply]
  obtain ⟨_, v, r, _, _, rfl⟩ := h
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  simp only [diagonal, HMat.mat_smul, QMat.smul_apply,
    HMat.mat_sq, QMat.col_mul_row_apply, QMat.adj_apply]

  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, ← mul_assoc (v () i),
    Quaternion.self_mul_star, Quaternion.coe_mul_eq_smul, mul_smul_comm,
    Quaternion.star_mul_self, Quaternion.re_smul, Quaternion.re_coe,
    smul_eq_mul, mul_smul, smul_comm (Quaternion.normSq _) (r : ℝ)]

/-- A nonzero step has a positive diagonal pivot. -/
theorem exists_pos_diagonal (h : H.Step) (hne : H ≠ 0) : ∃ i, 0 < H.diagonal i := by
  by_contra! hd
  apply hne
  apply HMat.ext_apply
  intro i j
  have hi := (hd i).antisymm (diagonal_nonneg h.nonneg i)
  have hz : QMat.unitRow i * H.mat = 0 := by
    rw [← QMat.sq_eq_zero, h.sq_row, hi, zero_smul]
  rw [← QMat.unitRow_mul_apply i H.mat () j, hz]
  rfl

/-- Use a row of the matrix as a rational-real ray. -/
theorem exists_row (h : H.Step) (he : H.EntriesIn qRat) (hne : H ≠ 0) :
    ∃ (i : ℕ) (t : ℝ), RatReal t ∧ 0 < t ∧
      QMat.unitRow i * H.mat ≠ 0 ∧ H = t • (QMat.unitRow i * H.mat).sq := by
  obtain ⟨i, hi⟩ := h.exists_pos_diagonal hne
  have hrepr : (H.diagonal i)⁻¹ • (QMat.unitRow i * H.mat).sq = H := by
    rw [h.sq_row, inv_smul_smul₀ hi.ne']
  refine ⟨i, _, RatReal.inv ?_, inv_pos.mpr hi, ?_, hrepr.symm⟩
  · obtain ⟨q, hq⟩ := mem_qRat.mp (he.diagonal i)
    refine ⟨q, ?_⟩
    rw [← qcoe_ratCast] at hq
    exact Quaternion.coe_injective hq
  · intro hz
    rw [hz, QMat.sq_zero, smul_zero] at hrepr
    exact hne hrepr.symm

theorem exists_rat_ray (h : H.Step) {s : Finset ℕ} (he : H.EntriesIn qRat)
    (hs : H.On s) (hne : H ≠ 0) :
    ∃ (v : QRow ℕ) (t : ℝ), v.Cols s ∧ v.EntriesIn qRat ∧ v ≠ 0 ∧
      RatReal t ∧ 0 < t ∧ H = t • v.sq := by
  obtain ⟨i, t, ht, ht', hn, hrepr⟩ := h.exists_row he hne
  exact ⟨_, t, hs.cols.mul _, (QMat.entriesIn_unitRow qRat i).mul he, hn, ht, ht', hrepr⟩

end HMat.Step

namespace WallDom

theorem markSteps_axes_of_subset (rw : Bool) {s z : Finset ℕ} (hz : z ⊆ s) :
    (axes s rw).MarkSteps (rat z).Valid := by
  intro H hv hs hn
  obtain ⟨v, t, hc, he, hne, ht, ht', hrepr⟩ := hs.exists_rat_ray hv.2 hv.1 hn
  refine ⟨v, t, ⟨hc.mono hz, he, hne⟩, ?_, ht', hrepr⟩
  cases rw
  · exact ht
  · trivial

theorem markSteps_axes (s : Finset ℕ) (rw : Bool) :
    (axes s rw).MarkSteps (rat s).Valid :=
  markSteps_axes_of_subset rw (Finset.Subset.refl s)

end WallDom

namespace C05.Kinds

variable {k : Kinds}

theorem Width.exists_ray_row {H : HMat ℕ} (hw : k.Width false H) (hs : H.Step) (hn : H ≠ 0) :
    ∃ (i : ℕ) (t : ℝ), k.Ray (QMat.unitRow i * H.mat) ∧
      RatReal t ∧ 0 < t ∧ H = t • (QMat.unitRow i * H.mat).sq := by
  obtain ⟨i, t, ht, ht', hne, hrepr⟩ := hs.exists_row hw.entries hn
  exact ⟨i, t, ⟨hne, k i, (QMat.Graded.unitRow i).mul hw.mat⟩, ht, ht', hrepr⟩

theorem markSteps (k : Kinds) (s : Finset ℕ) (rw : Bool) :
    (k.dom s rw).MarkSteps (k.Allows s) := by
  intro H ha hs hn
  obtain ⟨_, t, hr, ht, ht', hrepr⟩ := ha.mark.width.exists_ray_row hs hn
  exact ⟨_, t, ⟨ha.on.cols.mul _, hr⟩, (dom_closed ..).rat ht, ht', hrepr⟩

end C05.Kinds
end OAI.NumberTheory.BSD.RADCOM
