module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerReport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Auxiliary solution for expansion

Besides the comparison information (`ETracks`) we need a choice of
gate and vacuum conclusions. We get reduced equations around the
core (Ai2.1) and smooth vacuum through the gate (Aj2.1). Importantly
we do **not** need regularity to all orders or gauge satisfaction
in a full collar of the core: these conclusions are limited here to
the gate. For the creased case the gate is taken far enough out,
and then this gives smooth vacuum through stop.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section

open Set Filter World PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise
/-- Uniform approximation on the raw interior service domain,
prior to actually securing vacuum. -/
class IUniform [BaseStation] [Interior.Service] : Prop where
  close {R : ℝ} : R < 0.1304 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r (p : V 4),
    -Interior.Service.margin < p 0 → rad (sp p) ≤ R →
    dist ((Interior.Service.run n r).u p) (BaseStation.i p) < ε

open BaseStation (P)
open EField ECore

variable [Run] [ECore] [BiGauge] [IField] [EField]

/-- Smooth vacuum germ in gauge. -/
def Sealed (n : ℕ) (p : V 4) : Prop :=
  ∀ᶠ q in 𝓝 p,
    ContDiffAt ℝ ∞ (phys n) q ∧ Ein.C BiGauge.e (phys n) q = 0 ∧
    Coord.ricci (phys n) q = Run.lambda n • phys n q

class ESuccess [BaseStation] [BiSeries] : Prop where
  pos : 0 < width
  small : width < clearance
  fit : Gate.Auxiliary.GateFit P BaseStation.e Γ (fun t => tx t (src t)) gate width
  per : ∀ᶠ n in atTop, PerOn univ (phys n)
  close : ∀ᶠ i in deepTime, ∀ x : V 3,
    ‖e i.1 (tx i.2 x) - BiSeries.e i.1 (tx i.2 x)‖ ≤ BiSeries.δ i.1 i.2 / 2
  wave : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o → rim ≤ rad (sp p) → Γ.gap p < width →
    ∀ᶠ q in 𝓝 p, Ein.FΛ (Run.lambda n) BiGauge.e (phys n) q = 0
  sealed : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o → rim ≤ rad (sp p) → gate.gap p ≤ 0 →
    Sealed n p
  slow : ∀ᶠ n in atTop, ∀ p : V 4, rim ≤ rad (sp p) → gate.gap p ≤ 0 →
    SlowCAt (atBot : Filter ℤ) (fun k => k)
      (fun k p => e n (tx (k * P) 0 + p)) p
  slow_window : ∀ᶠ n in atTop, ∀ p : V 4, rim ≤ rad (sp p) → gate.gap p ≤ 0 →
    SlowCAt (atBot : Filter ℤ) (fun k => k)
      (fun k => Coord.window (phys n) (k * P) (IField.unit n (-(k * P)))) p

variable [BaseStation] [BiSeries] [ESuccess]

lemma gate_gap (p : V 4) :
    |gate.gap p - Γ.gap p| < width / 4 := by
  rw [RadGraph.gap, RadGraph.gap, sub_sub_sub_cancel_left, abs_sub_comm]
  exact ESuccess.fit.near (p 0) _ (rad_angle (sp p))

lemma through_gap [StopCore] {p : V 4} (hx : rad (sp p) ≤ through) : gate.gap p < 0 := by
  have h : Γ.gap p ≤ -clearance := by
    rw [RadGraph.gap, StopCore.eq]
    unfold through at hx
    linarith only [hx]
  linarith only [(abs_lt.mp (gate_gap p)).2, ESuccess.small, ESuccess.pos, h]

lemma through_sealed [StopCore] :
    ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o → rad (sp p) ∈ Icc rim through →
      Sealed n p :=
  ESuccess.sealed.mono fun _ h p ht hx => h p ht hx.1 (through_gap hx.2).le

variable [PinChoice]

/-- Timelike path near the pin, assembled from one arc per cycle. -/
class PinArcs : Prop where
  arcs : Expansion.Arcs P PinChoice.K src e

/-- Anchor via the detuning test. -/
theorem makePinArcs [Expansion.AnchorAPI] [PinDetunes] [ETracks] : PinArcs where
  arcs := by
    refine Expansion.AnchorAPI.arcs PinDetunes.detunes _ ?_
      (ESuccess.close.mono fun _ h x _ => le_trans (h x)
        (by have := (norm_nonneg _).trans (h x); linarith only [this]))
    intro t _
    have h : 1 ≤ order Run.r := by unfold order; omega
    refine ((ETracks.tends _).of_le (by exact_mod_cast h)).congr ?_ (.refl ..)
    filter_upwards with ⟨i, y⟩
    dsimp only
    rw [← zero_add (sp y), tx_add, tx_sp]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Merger.makePinArcs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
