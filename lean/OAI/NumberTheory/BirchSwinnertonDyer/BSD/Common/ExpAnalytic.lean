module
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Velocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FlowImpl

/-!
# Analyticity and first-order expansion of the exponential
-/

@[expose] public section

noncomputable section


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.Common

variable {R K : Type} [CommRing R] [RCLike K]

lemma GS.analyticPtAt_exp (G : GS K) [G.IsSmooth] (v : G.Lie) :
    G.AnalyticPtAt G.exp v := by
  exact GS.Impl.analyticPtAt_exp G v

lemma GS.analyticPtAt_expOver (G : GS R) [G.IsSmooth] [Algebra R K] (v : G.LieOver K) :
    G.AnalyticPtAt (G.expOver K) v :=
  (G.bc (algebraMap R K)).analyticPtAt_exp v

namespace Sch.AffChart

variable {G : GS R} [G.IsSmooth] (c : G.space.AffChart)
  {f : R →+* K} (hf : c.contains (0 : G.pt f)) (s : c.S)

include hf in
lemma analytic_coord_exp :
    AnalyticAt K (fun v => c.coord s ((G.bc f).exp v)) 0 :=
  (show G.space.AnalyticPtAt (f := f) (G.bc f).exp 0 from
    (G.bc f).analyticPtAt_exp 0).coord c (by rw [map_zero]; exact hf) s


lemma hasFDeriv_coord_exp :
    HasFDerivAt (fun v => c.coord s ((G.bc f).exp v))
      (c.dlieAt hf s).toContinuousLinearMap 0 := by
  obtain ⟨L,hL⟩ := (c.analytic_coord_exp hf s).differentiableAt
  suffices L = (c.dlieAt hf s).toContinuousLinearMap by rwa [← this]
  ext v
  have e : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact ((hL.restrictScalars ℝ).comp_hasDerivAt_of_eq _ e (zero_smul ..).symm).unique
    (c.hasDeriv_coord hf ((G.bc f).isExp_exp v) s)

lemma isBigO_coord_exp :
    (fun v => c.coord s ((G.bc f).exp v) - c.coord s (0 : G.pt f) - c.dlieAt hf s v)
      =O[𝓝 0] (fun v => ‖v‖^2) := by
  obtain ⟨p,hp⟩ := c.analytic_coord_exp hf s
  have h := hp.isBigO_image_sub_norm_mul_norm_sub.comp_tendsto
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have he := hp.hasFDerivAt.unique (c.hasFDeriv_coord_exp hf s)
  have e (v) : p 1 (fun _ => v) = c.dlieAt hf s v :=
    congrArg (fun L => L v) he
  simpa [Function.comp_def, e, pow_two] using h

lemma dlieAt_eq {A : Type} [CommRing A] {a : R →+* A}
    (h : c.contains (0 : G.pt (.id R))) (ha : c.contains (0 : G.pt a)) :
    c.dlieAt ha s = G.lieDualBC a (c.dlie h s) := by
  let := a.toAlgebra
  apply G.lie_ext
  intro w
  exact (c.dlie_baseChange h ha s w).trans (G.lieDualBC_baseChange _ _ _).symm

variable (K)

lemma isBigO_coord_expOver [Algebra R K] (h : c.contains (0 : G.pt (.id R))) :
    (fun v => c.coord s (G.expOver K v) - algebraMap R K (c.coord s (0 : G.pt (.id R))) -
      G.lieDualOver K (c.dlie h s) v) =O[𝓝 0] (fun v => ‖v‖^2) := by
  have k := c.isBigO_coord_exp (c.contains_zero h (algebraMap R K)) s
  rw [c.dlieAt_eq s h, c.coord_zero h] at k
  exact k

end Sch.AffChart
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
