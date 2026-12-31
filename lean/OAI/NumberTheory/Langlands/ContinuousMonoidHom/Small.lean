module

public import OAI.NumberTheory.Langlands.HeckeDefs
import OAI.NumberTheory.Langlands.HeckeUnitary

/-! Characters are trivial on small subgroups. -/

public section

open Topology

theorem OAI.NumberTheory.Langlands.ContinuousMonoidHom.exists_small {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℂˣ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H ≤ χ.ker := by
  have hc := (Units.continuous_val.comp (map_continuous χ)).continuousAt (x := 1)
  rw [ContinuousAt, Function.comp_apply, map_one, Units.val_one] at hc
  refine ⟨_, hc (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < 1/2 by norm_num)),
    fun H h x hx ↦ ?_⟩
  change χ x = 1
  refine Units.ext (eq_one_of_small_powers fun n ↦ ?_)
  have hn : dist (χ (x ^ n) : ℂ) 1 ≤ 1/2 := h (H.pow_mem hx n)
  rwa [map_pow, Units.val_pow_eq_pow_val, dist_eq_norm] at hn
