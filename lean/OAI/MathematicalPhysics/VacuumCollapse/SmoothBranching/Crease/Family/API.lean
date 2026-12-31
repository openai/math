module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseObstructionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.PinInput

/-!
# Compact families of horizon generators: interface

The input describes the geometry needed to take all generators reaching a
compact piece of horizon back to an early common seam in the E chamber.
The output, combining this with the station dynamics, gives compact smooth
parametrizations and approach to the pin; cf. Ii2.2 (generator compactness),
Ii3.2, Ik1.1–Ik2.1. Only the physical horizon is used here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped ContDiff Topology

/-- Abstract horizon with early chamber. Time is negative in the early portion;
`τ` keeps the clock continuous (e.g. zero in a later portion). -/
structure Input {N : Mfd 4} (g : Lor N) (P H : Set N)
    (e : OpenPartialHomeomorph N (V 4)) (A : Set (V 3)) (m : V 4 → Mat 4 4)
    (τ : N → ℝ) : Prop where
  regular : g.Regular ∞ P
  strong : g.StronglyCausal P
  chamber : ∀ p : V 4, p 0 < 0 → sp p ∈ interior A →
    p ∈ e.target ∧ e.symm p ∈ P ∧
    (g.inChart e).cone p = Cone.ofSlice (m p) ∧ Sliced (m p)
  chart : IsChart N ∞ e
  sub : H ⊆ P
  achronal : ∀ ⦃x y⦄, x ∈ H → y ∈ H → ¬g.Chron P x y
  convex : ∀ ⦃x y z⦄, x ∈ H → z ∈ H → g.Causal P x y → g.Causal P y z → y ∈ H
  diamond : ∀ ⦃K L⦄, IsCompact K → K ⊆ H → IsCompact L → L ⊆ H →
    IsCompact (g.future P K ∩ g.past P L)
  cont : ContinuousOn τ H
  early : ∀ ⦃y⦄, y ∈ H → τ y < 0 →
    y ∈ e.source ∧ e y 0 = τ y ∧ sp (e y) ∈ interior A
  strict : ∀ ⦃x y⦄, x ∈ H → y ∈ H → g.Causal P x y → x ≠ y →
    τ y < 0 → τ x < τ y
  slice : ∀ t < 0, IsCompact {x ∈ H | τ x = t}
  ancestor : ∀ ⦃y⦄, y ∈ H → ∀ t < 0, t < τ y →
    ∃ x ∈ H, τ x = t ∧ g.Causal P x y

class API : Prop where
  param_and_approach {N : Mfd 4} {g : Lor N} {P H : Set N}
      {e : OpenPartialHomeomorph N (V 4)} {A : Set (V 3)} {m₀ m : V 4 → Mat 4 4}
      {τ : N → ℝ} {period : ℝ} {z : Slope.Z} {L : ℕ → ℝ} :
    Input g P H e A m τ → PinStation A period m₀ z → PinActual A period m₀ m L →
    Param g P H ∧ ∀ p ∈ H, ∀ U ∈ 𝓝 z.1, ∀ᶠ n in atTop,
      ∃ x ∈ interior A, x ∈ U ∧ e.symm (tx (pinTime period n) x) ∈ H ∧
        g.Causal P (e.symm (tx (pinTime period n) x)) p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease.Family
