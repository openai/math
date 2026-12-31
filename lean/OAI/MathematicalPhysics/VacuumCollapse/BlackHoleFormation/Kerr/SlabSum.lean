module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabMajor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel

/-!
# ℓ¹ summation over slabs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

open scoped SmoothBranching.FilterAll
open MeasureTheory Filter SmoothBranching.Ultra SmoothBranching.Gauge

/-- Hyperfinite absolute sum: pay two powers of the generic ℓ² amplitude. -/
public lemma sum_of_often {f : Hy (ℕ → ℝ)} {s : Hy (Finset ℕ)} {r : Hy ℝ} {θ : Bool}
    (h : Often fun k A => Ev (k ∈ s) → f k ≲{θ} r * A^2) :
    (∑ k ∈ s, |f k|) ≲{θ} r := by
  let g : Hy (ℕ → ℝ) := fun k => if k ∈ s then f k else 0
  have hg : GBound (Rel θ) (L1 Measure.count) g r := by
    apply gbound_major_one.mpr
    majorize [h] with k A hk
    rcases ev_or.mp (show Ev (k ∈ s ∨ k ∉ s) from .of_forall (em _)) with hk' | hk'
    · exact Rel.pre (.of_at 1 (filter_all _i => by simp [g, ¡hk'])) (hk hk')
    · exact Rel.pre (.of_at 1 (filter_all _i => by simp [g, ¡hk'])) Rel.zero
  obtain ⟨a, ha, hr⟩ := hg
  refine Rel.pre (.of_le (.of_forall (Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_) hr
  filter_upwards [ha] with i hi
  exact (Finset.sum_congr rfl (fun k hk => show |f k| = ‖g k‖ by simp [g, hk])).trans_le
    (count_sum_le hi s)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
