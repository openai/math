module

public import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-!
# Derivative in a holomorphic chart
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Filter

section
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open scoped Classical in
/-- Arbitrary local left inverse when one exists. -/
def localInv (z : X → Y) (x : X) : Y → X :=
  if h : ∃ g, g ∘ z =ᶠ[𝓝 x] id then h.choose else fun _ => x

variable [Plots X] [Plots Y] {z : X → Y} {x : X}

lemma localInv_left (h : HolIsoAt z x) : (localInv z x) ∘ z =ᶠ[𝓝 x] id := by
  obtain ⟨g,hg,hleft,_⟩ := h.exists_inverse
  have k : ∃ g, g ∘ z =ᶠ[𝓝 x] id := ⟨_,hleft⟩
  rw [localInv,dite_eq_left k]
  exact k.choose_spec

lemma localInv_apply (h : HolIsoAt z x) : localInv z x (z x) = x :=
  (localInv_left h).self_of_nhds

lemma localInv_right (h : HolIsoAt z x) : z ∘ (localInv z x) =ᶠ[𝓝 (z x)] id := by
  rw [← h.map_nhds_eq]
  exact eventually_map.mpr ((localInv_left h).fun_comp z)

lemma holIsoAt_localInv (h : HolIsoAt z x) : HolIsoAt (localInv z x) (z x) :=
  h.symm (localInv_left h)

lemma tendsto_localInv (h : HolIsoAt z x) : Tendsto (localInv z x) (𝓝 (z x)) (𝓝 x) := by
  rw [Tendsto, (holIsoAt_localInv h).map_nhds_eq, localInv_apply h]

lemma localInv_eq (h : HolIsoAt z x) {g : Y → X} (hg : g ∘ z =ᶠ[𝓝 x] id) :
    localInv z x =ᶠ[𝓝 (z x)] g := by
  rw [← h.map_nhds_eq]
  exact eventually_map.mpr ((localInv_left h).trans hg.symm)

end

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

def chartDeriv (z : X → E) (f : X → F) (x : X) : E →L[ℂ] F :=
  fderiv ℂ (f ∘ localInv z x) (z x)

variable [Plots X] [Plots E] {z : X → E} {f : X → F} {x : X}

lemma chartDeriv_eq (h : HolIsoAt z x) (f : X → F) {g : E → F} (hg : f =ᶠ[𝓝 x] g ∘ z) :
    chartDeriv z f x = fderiv ℂ g (z x) :=
  ((hg.comp_tendsto (tendsto_localInv h)).trans ((localInv_right h).fun_comp g)).fderiv_eq

lemma chartDeriv_congr (h : HolIsoAt z x) {g : X → F} (hg : f =ᶠ[𝓝 x] g) :
    chartDeriv z f x = chartDeriv z g x :=
  (hg.comp_tendsto (tendsto_localInv h)).fderiv_eq

lemma eventually_chartDeriv_eq (h : HolIsoAt z x) (f : X → F)
    {g : E → F} (hg : f =ᶠ[𝓝 x] g ∘ z) :
    chartDeriv z f =ᶠ[𝓝 x] (fderiv ℂ g) ∘ z := by
  filter_upwards [h.eventually,hg.eventuallyEq_nhds] with y hy eq
  exact chartDeriv_eq hy f eq

variable [Plots F] [NormedSpace ℝ E] [NormedSpace ℝ F]
  [IsHolModel E] [IsHolModel F] [FiniteDimensional ℂ E] [CompleteSpace F]

lemma hasFDerivAt_chartDeriv (h : HolIsoAt z x) (hf : HolAt f x) :
    HasFDerivAt (f ∘ localInv z x) (chartDeriv z f x) (z x) :=
  (holAt_iff.mp ((show HolAt f (localInv z x (z x)) from
    (localInv_apply h).symm ▸ hf).comp (holIsoAt_localInv h).holAt)).differentiableAt.hasFDerivAt

end OAI.AlgebraicGeometry.ZilberPink.AG
