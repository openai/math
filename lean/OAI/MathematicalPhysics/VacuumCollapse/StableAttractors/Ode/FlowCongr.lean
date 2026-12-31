module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Time locality of ODE operators

The predicate used to choose a solution depends only on the time germ.
Thus even without existence or regularity assumptions, the flow (and
likewise the propagator) depends only on that germ along the segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode

set_option autoImplicit false

public section

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {v w : ℝ → E → E} {s t : ℝ}

lemma Regular.congr_field {x : E} (h : Regular v t x) (he : w =ᶠ[𝓝 t] v) :
    Regular w t x := by
  obtain ⟨hc, L, hL⟩ := h
  refine ⟨?_, L, ?_⟩
  · filter_upwards [hc, continuousAt_fst.eventually he.eventually_nhds] with z hz he
    exact hz.congr_of_eventuallyEq
      ((continuousAt_fst.eventually he).mono fun _ h ↦ congrFun h _)
  filter_upwards [hL, continuousAt_fst.eventually he] with z hz he
  rw [he]; exact hz

variable [NormedSpace ℝ E]

lemma Sol.congr_field {y : ℝ → E} {I : Set ℝ} (h : Sol v y I)
    (he : ∀ t ∈ I, w =ᶠ[𝓝 t] v) : Sol w y I := by
  intro t ht
  rw [(he t ht).self_of_nhds]
  exact ⟨(h t ht).1.congr_field (he t ht), (h t ht).2⟩

lemma flow_restrict_eq (he : ∀ τ ∈ Set.uIcc s t, v =ᶠ[𝓝 τ] w) :
    flow v s t = flow w s t := by
  funext x
  classical
  let pick (p : (ℝ → E) → Prop) := if h : ∃ y, p y ∧ y s = x then h.choose t else x
  change pick (fun y ↦ Sol v y _) = pick (fun y ↦ Sol w y _)
  exact congrArg pick (funext fun _ ↦ propext
    ⟨fun h ↦ h.congr_field (fun τ hτ ↦ (he τ hτ).symm), fun h ↦ h.congr_field he⟩)

lemma prop_restrict {a b : ℝ → E →L[ℝ] E} (h : ∀ τ ∈ Set.uIcc s t, a =ᶠ[𝓝 τ] b) :
    prop a s t = prop b s t :=
  congrFun (flow_restrict_eq (fun τ hτ ↦ (h τ hτ).mono fun _ he ↦ by rw [he])) _

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode
