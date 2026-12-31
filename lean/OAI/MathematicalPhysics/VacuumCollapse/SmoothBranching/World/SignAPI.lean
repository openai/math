module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Pre.Pre

/-!
# Properties of the sign decomposition (full visibility)

Frontier location; predictability (in the sense of the pre-region hypotheses);
smoothness up to the horizon away from the exceptional ruling;
angular cost to reach Scri. See Am2.1–2, An and Ao.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

@[expose] public section

open Set

/-- Pre-region, horizon and causal properties. -/
structure Workspace.SignFacts (w : Workspace) (G : Graph.Horizon)
    (s : Strip w.N) : Prop where
  pre : w.Pre (w.preA G s)
  closure_pre : closure (w.preA G s) = w.preA G s ∪ w.hzA G s
  disjoint : Disjoint (w.preA G s) (w.hzA G s)
  pre_e ⦃x⦄ (hx : x ∈ w.E) : x ∈ w.preA G s ↔ G.gap (w.ec x) < 0
  pre_upper ⦃x⦄ (hx : x ∈ w.Upper) : x ∈ w.preA G s ↔ s.u x < 0
  hz_e ⦃x⦄ (hx : x ∈ w.E) : x ∈ w.hzA G s ↔ G.gap (w.ec x) = 0
  hz_upper ⦃x⦄ (hx : x ∈ w.Upper) : x ∈ w.hzA G s ↔ s.u x = 0
  pastSet_closure : w.h.PastSet w.W (closure (w.preA G s))
  smooth_pre ⦃x⦄ (hx : x ∈ w.preA G s ∩ w.P) : w.Smooth x
  smooth_upper ⦃x⦄ (hx : x ∈ w.hzA G s ∩ w.P) (hu : x ∈ w.Upper)
    (hne : (s.L x).val ≠ G.star) : w.Smooth x
  u_mono ⦃x y⦄ (hxy : w.h.Causal w.Upper x y) : s.u x ≤ s.u y
  angle_eq ⦃x y⦄ (hxy : w.h.Causal w.Upper x y) (hx : s.u x = 0) (hy : s.u y = 0) :
    s.L x = s.L y
  strip_cost : ∃ C > 0, ∀ z ∈ w.E ∩ w.Upper, G.gap (w.ec z) ≤ 0 →
    ∀ y ∈ w.Upper, s.u y = 0 → w.h.Causal w.W z y →
    dist (angle (sp (w.ec z))) (s.L y).val ^ 2 ≤ C * -G.gap (w.ec z)

namespace Workspace.SignFacts

variable {w : Workspace} {G : Graph.Horizon} {s : Strip w.N}
  (h : w.SignFacts G s) {x : w.N}
include h

theorem closure_e (hx : x ∈ w.E) :
    x ∈ closure (w.preA G s) ↔ G.gap (w.ec x) ≤ 0 := by
  rw [h.closure_pre, mem_union, h.pre_e hx, h.hz_e hx, ← le_iff_lt_or_eq]

theorem closure_upper (hx : x ∈ w.Upper) :
    x ∈ closure (w.preA G s) ↔ s.u x ≤ 0 := by
  rw [h.closure_pre, mem_union, h.pre_upper hx, h.hz_upper hx, ← le_iff_lt_or_eq]

theorem hz_eq : w.hzA G s = closure (w.preA G s) \ w.preA G s := by
  rw [h.closure_pre]
  exact Subset.antisymm
    (fun _ hx => ⟨.inr hx, fun hy => disjoint_left.mp h.disjoint hy hx⟩)
    (fun _ hx => hx.1.resolve_left hx.2)

end Workspace.SignFacts

class SignAPI : Prop where
  sign_shape {w r gi ge rp G F s} (h : Workspace.ShapeA w r gi ge rp G F s) :
    w.SignFacts G s
  /-- Reading causal relations in the auxiliary (pre-repair) metric. -/
  to_aux_shape {w r gi ge rp G F s} (h : Workspace.ShapeA w r gi ge rp G F s)
      {x y} (hxy : w.h.Causal w.E x y) (hy : G.gap (w.ec y) ≤ 0) :
    (Lor.ofSlice ge).Causal eCoords (w.ec x) (w.ec y)

theorem SignAPI.sign [SignAPI] {w r d gi ge rp G F s} (h : Workspace.SolvedA w r d gi ge rp G F s) :
    w.SignFacts G s := SignAPI.sign_shape h.shape

theorem SignAPI.to_aux [SignAPI] {w r d gi ge rp G F s} (h : Workspace.SolvedA w r d gi ge rp G F s)
    {x y} (hxy : w.h.Causal w.E x y) (hy : G.gap (w.ec y) ≤ 0) :
    (Lor.ofSlice ge).Causal eCoords (w.ec x) (w.ec y) := SignAPI.to_aux_shape h.shape hxy hy

alias Workspace.ShapeA.sign := SignAPI.sign_shape
alias Workspace.ShapeA.to_aux := SignAPI.to_aux_shape

namespace Workspace.SolvedA
export SignAPI (sign to_aux)
end Workspace.SolvedA

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
