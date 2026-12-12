module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Arc
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Radius
import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.TubeLiftUpper

/-!
# Arc radius on sector
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws]

lemma soft_arc (x) (b) :
    Soft (𝓝[≠] 0) (fun q => -Real.log ‖q‖)
      (fun q => c.stage.radius (c.arc x (slitLog b q))) := by
  obtain ⟨t,ht⟩ := high_iff.mp (c.tube_high x)
  let u : ℂ := ⟨0,t⟩
  have inT (z : Unit → ℂ) (hz : OAI.NumberTheory.Transcendence.MumfordTate.Spec.High 0 z) :
      (x,z () + u) ∈ c.tube :=
    ht _ ((Complex.add_im ..).symm ▸ lt_add_of_pos_left t (hz ()))
  let T : TubeLift c.venue Unit := {
    f := fun z => c.arc x (z () + u)
    hol := fun z hz => (c.arc_slice (inT z hz)).comp (f:=fun z : Unit → ℂ => z () + u)
      ((regAt_apply _).add regAt_const)
    γ := fun _ => c.stride
    mem := fun _ => c.stride_mem
    step := fun z hz _ => by
      rw [Pi.add_apply, Pi.single_eq_same, add_right_comm]
      exact c.arc_step (inT z hz) }
  obtain ⟨C,d,h⟩ := T.upper
  obtain ⟨r,h⟩ := OAI.NumberTheory.Transcendence.MumfordTate.Spec.eventually_deep_iff.mp h
  let f (q) (_ : Unit) := slitLog b q - u
  have sf : Soft _ _ f := .pi fun _ => (soft_slit b).sub (.const _)
  refine ((Soft.const C).mul (((Soft.const 2).add sf.norm).pow d)).of_le ?_
  filter_upwards [(high_slit b).eventually (high_gt (r+t))] with q hq
  specialize h (f q) (fun _ => by simpa [f,u,lt_sub_iff_add_lt] using hq)
    (fun _ => by simpa [f,u] using re_slitLog b q)
  rw [Real.norm_of_nonneg (c.stage.radius_nonneg _)]
  simpa only [T,f, sub_add_cancel] using h

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
