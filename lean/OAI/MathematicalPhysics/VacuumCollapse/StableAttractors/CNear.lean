module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalPartition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported

-- internal

/-!
# Globalizing local extensions

Smooth partitions need only sum to one on an open set containing the
prescribed domain, so that a single extension works even if the domain
is not closed or locally closed.
We patch the local extensions with such a partition.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CNear

open Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {s : Set E} {f : E → F}

/-- If locally extendible, admits a single extension of class `k`
along the domain (for finite `k`, hence on a neighborhood). -/
theorem extension (h : CNear k f s) : ∃ g, EqOn g f s ∧ COn k g s := /-impl-/ by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨f, eqOn_refl _ _, fun _ hy => hy.elim⟩
  let U (g : E → F) := interior {x | x ∈ s → g x = f x ∧ CAt k g x}
  have cover : s ⊆ ⋃ g, U g := by
    intro x hx
    obtain ⟨g, he, hc⟩ := h x hx
    exact mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsWithin_iff.mp (he.and hc))⟩
  obtain ⟨g, p, hp, one⟩ := loc_partition (U := U) (fun _ => isOpen_interior) (hs.mono cover)
  let G x := ∑ᶠ n, p n x • g n x
  suffices good : ∀ x ∈ s, G x = f x ∧ CAt k G x from
    ⟨G, fun _ hx => (good _ hx).1, fun _ hx => (good _ hx).2⟩
  intro x hx
  obtain ⟨t, ht⟩ := one x (cover hx)
  have eqn : G =ᶠ[𝓝 x] fun y => ∑ n ∈ t, p n y • g n y := by
    refine ht.mono fun y hy => finsum_eq_sum_of_support_subset _ fun n hn => ?_
    by_contra hnt
    exact hn (by simp only [hy.2 n hnt, zero_smul])
  have loc (n) (hn : x ∈ tsupport (p n)) : g n x = f x ∧ CAt k (g n) x :=
    interior_subset ((hp n).2 hn) hx
  constructor
  · have he (n) : p n x • g n x = p n x • f x := by
      by_cases h0 : p n x = 0
      · simp only [h0, zero_smul]
      rw [(loc n (subset_tsupport _ h0)).1]
    rw [eqn.eq_of_nhds]
    simp only [he, ← Finset.sum_smul, ht.self_of_nhds.1, one_smul]
  · refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun n _ => ?_) eqn
    exact contDiffAt_smul_of_tsupport
      ((hp n).1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) fun hn => (loc n hn).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CNear
