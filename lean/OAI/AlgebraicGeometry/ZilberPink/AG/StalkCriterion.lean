module

import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth
public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
import OAI.NumberTheory.Transcendence.Geo.RET.Normal
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth

/-!
# Smoothness from a parametrization inducing a stalk isomorphism
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open Function

variable {X : Type} [Var X]
variable {M : Type} [TopologicalSpace M] [Plots M] {n : ℕ} {m : M}

-- Compare OAI.NumberTheory.Transcendence.PeriodBounds.Altitude.Aerostat for a related criterion.
lemma smoothPt_of_bijective_stalk {f : M → X} (hm : HasDim m n)
    (hf : HolAt (points X ∘ f) m)
    (hb : Bijective ((HolOs.pull _ hf).comp ((model X).π.anHolOs _))) :
    SmoothPt (f m) ∧ HolIsoAt f m := by
  let g := points X ∘ f
  let π := (model X).π
  let p := (HolOs.pull g hf).comp (π.anHolOs _)
  have hs : Function.Surjective (π.tgToTangent (g m) ∘ dHol g m) := by
    intro v
    obtain ⟨u,rfl⟩ := π.surjective_tangentAOs _ v
    refine ⟨(p.inv hb).tangent u, RingHom.Tangent.ext fun a => ?_⟩
    rw [comp_apply, Scheme.Hom.tgToTangent_apply, dHol_apply hf]
    exact congrArg u (p.inv_apply hb _)
  have hx := π.smoothAt_of_param hm g hf rfl (by rwa [dHol'_rfl])
  have hi : HolIsoAt g m := by
    refine HolIsoAt.of_bijective_dHol_of_hasDim hm hx.hasDim_an hf ⟨?_,
      (Function.Surjective.of_comp_iff' hx.bijective_tgToTangent _).mp hs⟩
    intro v w e
    refine RingHom.Tangent.ext (fun a => ?_)
    obtain ⟨b,rfl⟩ := hb.2 a
    exact ((dHol_apply hf v (π.anHolOs _ b)).symm.trans
      (congrArg (fun t : Tg (g m) => t (π.anHolOs _ b)) e)).trans (dHol_apply hf w _)
  exact ⟨hx, ((holIsoAt_points_symm _).comp hi).congr
    (.of_forall (fun _ => (points X).symm_apply_apply _))⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
