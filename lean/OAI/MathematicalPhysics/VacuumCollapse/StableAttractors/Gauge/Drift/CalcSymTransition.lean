module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Smooth transition symbol
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift

set_option autoImplicit false

public section

open Filter Topology
open Real (smoothTransition)

/-- Derivative control on f gives symbol control of the transition as f
passes 0,1. No value bound needed (compact variation). -/
theorem smoothTransition {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Axes E ι] {k : ℕ∞} {G : Gauge} {f : ℋ (E → ℝ)} {x : ℋ E}
    {c : ℋ (ι → ℝ)} {m : Mask ι}
    (h : G.Drift k f x c 1 m) :
    G.Sym k (fun y => smoothTransition (f y)) x c 1 m := by
  have hs := h.uc 0 (by simp)
  by_cases hw : Ev (f x < 0)
  · refine (Sym.const (Dom.zero (E := ℝ))).congr ?_
    evt [hs, hw]
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds hw)] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  by_cases hh : Ev (1 < f x)
  · refine (Sym.const Dom.refl).congr ?_
    evt [hs, hh]
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rw [← Ev.not_iff] at hw hh
  refine h.smooth (S := Set.Icc 0 1) (fun _ _ => Real.smoothTransition.contDiffAt)
    (Safe.of_compact isCompact_Icc ?_)
  evt [hw, hh]
  exact ⟨not_lt.mp hw, not_lt.mp hh⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift
