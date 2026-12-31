module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Gesture.Conductor
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Reach
public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI

/-!
# Projective integration and pullback
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [ConnectedSpace G]
  {T : SubTor G} {C : T.Chamber}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

open LieAlg (Ad)
open NormedSpace

namespace Gesture
variable (d : Gesture G V)

variable [TorusTheory.{0}]

private theorem rostrum : ∃ r : G → V ≃ₗ[ℂ] V, ∀ g, d.Conducts g (r g) := by
  have (g : G) : ∃ r, d.Conducts g r := by
    obtain ⟨x,rfl⟩ := reach g
    exact ⟨_,d.play_conducts x⟩
  choose r h using this
  exact ⟨r,h⟩

variable {d}

private theorem proj (sch : Schur d) :
    ∃ α : G →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V),
      ∀ {g r}, d.Conducts g r → α g = r.conjAlgEquiv ℂ := by
  obtain ⟨r,h⟩ := d.rostrum
  refine ⟨{
    toFun := fun g => (r g).conjAlgEquiv ℂ
    map_one' := unique_conj sch (h _) d.conducts_one
    map_mul' := fun g k => unique_conj sch (h _) ((h g).mul (h k))
  }, fun {g _} hr => unique_conj sch (h _) hr⟩

variable {α : G →* (Module.End ℂ V ≃ₐ[ℂ] Module.End ℂ V)}
    (h : ∀ {g r}, d.Conducts g r → α g = r.conjAlgEquiv ℂ)
include h

open Filter Topology

attribute [local instance 80] MatLie.ratAlgebra

omit [ConnectedSpace G] [TorusTheory] in
private theorem continuous_proj (f : Module.End ℂ V) (v) :
    Continuous fun g => α g f v := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let p (x : LieAlg G) := LieAlg.exp x * g
  have nh : map p (𝓝 0) = 𝓝 g := by
    change map ((Homeomorph.mulRight g) ∘ LieAlg.exp) (𝓝 0) = 𝓝 g
    rw [← map_map, LieAlg.map_nhds_exp, Homeomorph.map_nhds_eq]
    simp
  have zero : p 0 = g := by simp [p]
  have cont : Continuous fun x => α (p x) f v := by
    let := FiniteDimensional.complete ℂ V
    have cd : Continuous d := d.toLinearMap.continuous_of_finiteDimensional
    have k : Continuous fun x => exp (d x) (α g f (exp (-d x) v)) :=
      (exp_continuous.comp cd).clm_apply ((LinearMap.continuous_of_finiteDimensional _).comp
        ((exp_continuous.comp cd.neg).clm_apply continuous_const))
    refine k.congr fun x => ?_
    rw [show p x = _ from rfl,map_mul,h (d.play_conducts x)]
    rfl
  have t := cont.tendsto 0
  rw [zero] at t
  rw [ContinuousAt,← nh,tendsto_map'_iff]
  exact t

omit [ConnectedSpace G] [TorusTheory] in
private theorem fixed_proj (sch : Schur d) (f) (hf : ∀ g, α g f = f) :
    ∃ c : ℂ, f = c • 1 := by
  apply sch
  intro x v
  have eq (t : ℝ) : f (exp (t • d x) v) = exp (t • d x) (f v) := by
    rw [← map_smul]
    let r := d.play (t • x)
    have fix := hf (LieAlg.exp (t • x))
    rw [h (d.play_conducts _)] at fix
    have k := LinearMap.congr_fun fix.symm (r v)
    change f (r v) = r (f (r.symm (r v))) at k
    rw [LinearEquiv.symm_apply_apply] at k
    exact k
  have left : HasDerivAt (fun t : ℝ => f (exp (t • d x) v)) (f (d x v)) 0 :=
    ((LinearMap.toContinuousLinearMap f).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (deriv_exp_vec (d x) v)
  rw [funext eq] at left
  exact left.unique (deriv_exp_vec (d x) (f v))

omit h

theorem pull (sch : Schur d) {L : Type} [Group L] [TopologicalSpace L] (hl : ProjectiveLift L)
    (φ : L →ₜ* G) (hφ : Surjective φ) :
    ∃ ρ : L →* (V ≃ₗ[ℂ] V),
      (∀ v, Continuous fun g => ρ g v) ∧ ∀ g, d.Conducts (φ g) (ρ g) := by
  obtain ⟨α,k⟩ := proj sch
  obtain ⟨ρ,c,hρ⟩ := hl V (α.comp φ.toMonoidHom)
    (fun f v => (continuous_proj k f v).comp φ.continuous)
    (fun f hf => fixed_proj k sch f (hφ.forall.mpr hf))
  obtain ⟨r,hr⟩ := d.rostrum
  exact ⟨ρ,c,fun g => (hr (φ g)).congr ((hρ g).trans (k (hr _)))⟩

end Gesture
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
