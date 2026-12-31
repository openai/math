module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.Algebra.Ring.Periodic

/-!
# Regions for the gate estimate

`Region` accommodates both the smaller gate annulus around the repelling generator in
Theorem A and the full expanding annulus through the stop in Theorem C (with margins).
The region is fixed in advance at the periodic scale, not narrowed for higher derivatives.
Its defining function is also used for cutoffs in the energy estimate; in particular
the bounds of each order can be sought just inside the region, away from level zero.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false
noncomputable section

open scoped ContDiff

/-- A periodic worldtube with an inflow buffer. The gate estimate will use the spacelike
outflow condition outside the buffer, formulated as `rho` nonincreasing on future causal
vectors. `rho` can be locally constant away from the boundary collars. -/
structure Region where
  rho : V 4 → ℝ
  inflow : Set (V 4)
  period : ℝ
  period_pos : 0 < period
  periodic : Function.Periodic rho (Pi.single 0 period)
  smooth : ContDiff ℝ ∞ rho
  bounded : ∃ C, ∀ x, 0 ≤ rho x → ‖sp x‖ ≤ C

namespace Region

variable (R : Region)

abbrev step : V 4 := Pi.single 0 R.period

/-- Closed region, including `rho = 0`. -/
def K : Set (V 4) := {x | 0 ≤ R.rho x}

/-- A fundamental compact set. -/
def cell : Set (V 4) := {x ∈ R.K | x 0 ∈ Set.Icc 0 R.period}

theorem isClosed_K : IsClosed R.K :=
  isClosed_le continuous_const R.smooth.continuous

theorem cell_subset_K : R.cell ⊆ R.K :=
  fun _ hx => hx.1

theorem compact_slice {s : Set ℝ} (hs : IsCompact s) :
    IsCompact {x ∈ R.K | x 0 ∈ s} := by
  obtain ⟨C, hC⟩ := R.bounded
  have h := (hs.prod (isCompact_closedBall (0 : V 3) C)).image (txCLE 3).continuous
  refine h.of_isClosed_subset (R.isClosed_K.inter (hs.isClosed.preimage (continuous_apply 0))) ?_
  intro x hx
  exact ⟨(x 0, sp x), ⟨hx.2, mem_closedBall_zero_iff.mpr (hC _ hx.1)⟩, tx_sp x⟩

theorem cell_compact : IsCompact R.cell :=
  R.compact_slice isCompact_Icc

theorem exists_add_zsmul_mem_cell {x : V 4} (hx : x ∈ R.K) :
    ∃ n : ℤ, x + n • R.step ∈ R.cell := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico R.period_pos (x 0) 0
  refine ⟨n, ?_, ?_⟩
  · change 0 ≤ R.rho _
    exact (R.periodic.zsmul n x).symm ▸ hx
  · simpa [step] using Set.Ico_subset_Icc_self hn

theorem periodic_all (p : V 4 → Prop) (hp : Function.Periodic p R.step)
    (h : ∀ x ∈ R.cell, p x) : ∀ x ∈ R.K, p x := by
  intro x hx
  obtain ⟨n, hn⟩ := R.exists_add_zsmul_mem_cell hx
  exact hp.zsmul n x ▸ h _ hn

theorem image_compact {α : Type*} [TopologicalSpace α] {f : V 4 → α}
    (hp : Function.Periodic f R.step) (hc : ContinuousOn f R.K) :
    IsCompact (f '' R.K) := by
  have e : f '' R.K = f '' R.cell := by
    refine Set.Subset.antisymm ?_ (Set.image_mono R.cell_subset_K)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := R.exists_add_zsmul_mem_cell hx
    exact ⟨_, hn, hp.zsmul n x⟩
  exact e.symm ▸ R.cell_compact.image_of_continuousOn (hc.mono R.cell_subset_K)

end Region

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
