module

public import OAI.GroupTheory.Langlands.GC.GMod

/-!
# Discrete coefficients
-/

@[expose] public section

namespace OAI.GroupTheory.Langlands.GC.GMod

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]

abbrev trivial (G : Type) [Group G] [TopologicalSpace G]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] :
    GMod G where
  carrier := M
  ρ _ := AddMonoidHom.id _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_act := continuous_snd

variable [IsTopologicalGroup G]

/-- Constructor from eventual stabilizers. -/
abbrev ofDiscrete {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    (ρ : G → M →+ M) (one : ∀ x, ρ 1 x = x)
    (mul : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (smooth : ∀ x, ∀ᶠ g in 𝓝 (1 : G), ρ g x = x) :
    GMod G where
  carrier := M
  isTop := { continuous_add := continuous_of_discreteTopology
             continuous_neg := continuous_of_discreteTopology }
  ρ := ρ
  act_one := one
  act_mul := mul
  continuous_act := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g,x⟩
    have h : Tendsto (fun z : G × M ↦ g⁻¹*z.1) (𝓝 (g,x)) (𝓝 1) :=
      (inv_mul_cancel g) ▸ (continuous_const.mul continuous_fst).continuousAt
    have k : ∀ᶠ z in 𝓝 (g,x), z.2 = x :=
      continuous_snd.continuousAt ((isOpen_discrete {x}).mem_nhds (Set.mem_singleton x))
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually (smooth x), k] with z hz kz
    rw [kz, ← show g * (g⁻¹*z.1) = z.1 from mul_inv_cancel_left g _, mul, hz]

omit [IsTopologicalGroup G] in
theorem eventually_act (A : GMod G) [DiscreteTopology A] (x : A) :
    ∀ᶠ g in 𝓝 (1 : G), A.ρ g x = x :=
  (A.continuous_act_comp continuous_id continuous_const).continuousAt
    ((isOpen_discrete {x}).mem_nhds (A.act_one x))

end OAI.GroupTheory.Langlands.GC.GMod
