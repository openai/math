module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticLens

/-!
# Angle derivatives of transported amplitudes

Two ways of computing the input jet for the transport operator.
Also, its angle average vanishes (at points of periodicity in space germs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open Stab.Laser WJ _root_.Filter
open scoped _root_.ContDiff Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v : V 4 × ℝ → E} {c : Bool} {y : V 4} {θ : ℝ}

theorem contDiff_put_fast (c : Bool) : ContDiff ℝ ∞ (fun z : V 4 × ℝ => (putAt c z.1, z.2)) :=
  ((contDiff_putAt c).comp contDiff_fst).prodMk contDiff_snd

theorem dTheta_put (hv : DifferentiableAt ℝ v (putAt c y, θ)) :
    dTheta (fun z => v (putAt c z.1, z.2)) (y, θ) = dTheta v (putAt c y, θ) :=
  (dTheta_slice (hv.comp (y, θ)
    ((contDiff_put_fast c).contDiffAt.differentiableAt (by simp)))).unique (dTheta_slice hv)

theorem dTheta_jFast (hv : ContDiffAt ℝ 2 v (putAt c y, θ)) :
    (jFast (fun z => v (putAt c z.1, z.2)) (y, θ)).2.1 =
      j1 (fun z => dTheta v (putAt c z, θ)) y := by
  refine Prod.ext (dTheta_put (hv.differentiableAt (by decide))) (funext fun i => ?_)
  have h := hv.comp (y, θ) ((contDiff_put_fast c).contDiffAt.of_le (by decide))
  refine (dSpace_slice ((cd_dTheta h (m := 1) (by decide)).differentiableAt (by decide)) i).trans
    (Filter.EventuallyEq.pd_eq ?_)
  filter_upwards [(((contDiff_putAt c).continuous.tendsto y).prodMk_nhds tendsto_const_nhds).eventually
    (hv.eventually (by decide))] with z hz
  exact dTheta_put (hz.differentiableAt (by decide))

theorem continuousAt_jFast {z : V 4 × ℝ} (hv : ContDiffAt ℝ 2 v z) :
    ContinuousAt (jFast v) z := by
  have x (i : Fin 4) := cd_dSpace hv i (m := 1) (by decide)
  have t := cd_dTheta hv (m := 1) (by decide)
  refine ((hv.continuousAt.prodMk (continuousAt_pi.mpr fun i => (x i).continuousAt)).prodMk
    ?_).prodMk
    ((t.continuousAt.prodMk ?_).prodMk (cd_dTheta t (m := 0) (by decide)).continuousAt)
  · exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (cd_dSpace (x j) i (m := 0) (by decide)).continuousAt
  · exact continuousAt_pi.mpr fun i => (cd_dSpace t i (m := 0) (by decide)).continuousAt

theorem continuous_jFast (hv : ∀ θ, ContDiffAt ℝ 2 v (y, θ)) :
    Continuous (fun θ => jFast v (y, θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (continuousAt_jFast (hv θ)).comp (continuousAt_const.prodMk continuousAt_id)

theorem circleMean_jFast [CompleteSpace E] (hv : ∀ θ, ContDiffAt ℝ 2 v (y, θ))
    (hp : ∀ᶠ x in 𝓝 y, Function.Periodic (fun θ => v (x, θ)) (2 * π)) :
    circleMean (fun θ => (jFast v (y, θ)).2.1) = 0 := by
  apply circleMean_zero_of_hasDerivAt
    (f := fun θ => (jFast v (y, θ)).1.1) _ (continuous_jFast hv).snd.fst
  · intro θ
    refine (dTheta_slice ((hv θ).differentiableAt (by decide))).prodMk
      (hasDerivAt_pi.mpr fun i => ?_)
    change HasDerivAt (fun t => dSpace i v (y, t)) (dSpace i (dTheta v) (y, θ)) θ
    rw [← dTheta_dSpace (hv θ)]
    exact dTheta_slice ((cd_dSpace (hv θ) i (m := 1) (by decide)).differentiableAt (by decide))
  · intro θ
    refine Prod.ext (hp.self_of_nhds θ) (funext fun i => ?_)
    exact (dSpace_slice ((hv _).differentiableAt (by decide)) i).trans
      ((Filter.EventuallyEq.pd_eq (hp.mono fun _ h => h θ)).trans
        (dSpace_slice ((hv _).differentiableAt (by decide)) i).symm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic
