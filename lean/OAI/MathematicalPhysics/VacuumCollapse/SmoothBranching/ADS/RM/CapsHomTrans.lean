module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomLag
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc.CapsHomOsc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack

/-!
# Transmission estimates for lag kernels

Analytic ingredient of ADS. `LagAnalysis`:
for each valid kernel we get a retarded operator with the physical estimates
(including the piecewise-smooth transmission bound through slab tops), and
a corresponding operator on periodic cylinders, with pseudodifferential
bounds and explicit principal symbol.

The physical operator is linearly extended on arbitrary fields; we prescribe
its values by the kernel on smooth fields. On `PW` fields we supply both the
physical estimates and the spectral comparison (if periodic).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Action
open scoped ContDiff FastInstances FastInstances.Normed

namespace Lag

variable {E F I J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The leading frame symbol. -/
def leading (L : Lag E F) (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) :
    FSym I J :=
  fun p ζ => Matrix.of fun j i =>
    Osc.abel (fun v => Pack.matrix d e (L.near p.2 0 v) j i) ζ

structure Pair [Fintype I] [Fintype J] (L : Lag E F)
    (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ))
    (T : PhysicalOp E F) (S : PerOp I J) : Prop where
  retarded : Retarded T
  on_smooth {f} : Cm ESU ∞ f → T f = L.act f
  cf [Period] {f} (hp : Per f) (hf : PW Set.univ f) :
    S (Pack.cf d f) = Pack.cf e (T f)
  station : Station (-1) S
  principal [HPeriod] : Principal .base 1 (-1) S (L.leading d e)
  far_only (m : ℝ) : L.near = 0 → Station m S

end Lag

class LagAnalysis : Prop where
  analyze {E F I J : Type} [Fintype I] [Fintype J]
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {L : Lag E F} (h : L.Valid)
      (d : E ≃ₗ[ℝ] (I → ℝ)) (e : F ≃ₗ[ℝ] (J → ℝ)) :
    ∃ (T : PhysicalOp E F) (S : PerOp I J), L.Pair d e T S

namespace Lag.Valid
export LagAnalysis (analyze)
end Lag.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
