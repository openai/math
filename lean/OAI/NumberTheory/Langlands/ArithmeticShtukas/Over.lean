module

public import OAI.NumberTheory.Langlands.UFrame.Branch
public import Mathlib.Topology.Separation.Regular

/-!
# Iterated branch limits
-/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Over

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {X : Type*} [TopologicalSpace X] {x : I → X} {y : J → X} {t : X}
variable (b : U.Branch V)

lemma tendsto_fiber (h : ∀ᶠ i in U.f, Tendsto y (b.over i).f (𝓝 (x i)))
    (hx : Tendsto x U.f (𝓝 t)) :
    Tendsto y V.f (𝓝 t) := by
  intro s hs
  apply b.eventually_iff.mpr
  filter_upwards [h, hx (interior_mem_nhds.mpr hs)] with i hi hxi
  exact hi (mem_interior_iff_mem_nhds.mp hxi)

lemma tendsto_of_fiber [RegularSpace X]
    (h : ∀ᶠ i in U.f, Tendsto y (b.over i).f (𝓝 (x i)))
    (hy : Tendsto y V.f (𝓝 t)) :
    Tendsto x U.f (𝓝 t) := by
  intro s hs
  obtain ⟨_, hs', hc, hsub⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ i in U.f, x i ∈ s
  filter_upwards [h, b.eventually_iff.mp (hy hs')] with i hi hyi
  exact hsub (hc.mem_of_tendsto hi hyi)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Over
