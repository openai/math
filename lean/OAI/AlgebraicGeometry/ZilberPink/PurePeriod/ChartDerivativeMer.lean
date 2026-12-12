module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ChartDerivativeOps
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Meromorphic

/-!
# Meromorphic stability under derivatives
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Set Filter Topology

open AG
variable {X I : Type} [TopologicalSpace X] [Fintype I] {x : X} {z : X → I → ℂ}
variable [Plots X] [CManifold X] [DecidableEq I]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [Plots E] [IsHolModel E] [CompleteSpace E] {f : X → E}

lemma Mer.axis (hf : Mer f x) (hz : HolIsoAt z x) (i) :
    Mer (ax z i f) x := by
  obtain ⟨a,ha,h⟩ := hf
  have h₁ := (ax_hol hz h i).lit_mer
  have h₂ := (ax_hol hz ha.hol i).lit_mer.smul (show Mer f x from ⟨a,ha,h⟩)
  apply (ha.hol.lit_mer.inv.smul (h₁.sub h₂)).congr_off ha
  filter_upwards [hz.eventually,h.eventually, ha.hol.eventually] with y e p q hy
  have g : HolAt f y :=
    ((q.inv hy).smul p).congr ((q.continuousAt.eventually_ne hy).mono
      fun _ hn => inv_smul_smul₀ hn _)
  simp only [ax,chart_smul e q g,add_sub_cancel_right,inv_smul_smul₀ hy]

lemma Mer.wh (hf : Mer f x) (hz : HolIsoAt z x) (b i) :
    Mer (wheel z b i f) x :=
  (spoke_hol hz b i).lit_mer.smul (hf.axis hz i)

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
