module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Worker
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Plus

/-!
# Inputs to whole-face repair in E

This file gives the two service interfaces (expansion solution;
horizon for that solution) that will be used by Repair. We want
a vacuum passage through that horizon, giving fold Cauchy data.
See `Merger.Worker`: the expansion solver and horizon worker are
fixed as functions of the rowwise requests, with continuity
guarantees on good requests, and (stronger) conclusions for
actual runs.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Merger SmoothBranching.World SmoothBranching.PDE
open scoped Topology ContDiff NNReal Matrix.Norms.Elementwise

/-! ## Expansion -/

open SmoothBranching.ECore

open SmoothBranching.Merger.EWorker in
/-- A width outside the limiting horizon. -/
class EWidth [ECore] [EWorker] : Prop where
  pos : 0 < width
  small : width < clearance

open SmoothBranching.EField in
/-- Expansion conclusions on actual runs. We also use tracking and
regularity, separately. -/
class Auxiliary [Run] [IField] [ECore] [BiGauge] [EField] : Prop where
  per : ∀ᶠ n in atTop, PerOn univ (phys n)
  wave : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o → rim ≤ rad (sp p) → Γ.gap p < width →
    ∀ᶠ q in 𝓝 p, Ein.FΛ (Run.lambda n) BiGauge.e (phys n) q = 0
  sealed : ∀ᶠ n in atTop, ∀ p : V 4, p 0 < o → rad (sp p) = rim → Sealed n p
  lam : Tendsto Run.lambda atTop (𝓝 0)

open SmoothBranching.EField in
/-- Extra E regularity to run a second (higher-order) passage. -/
class HighExpansion [Plus] [IField] [EField] : Prop where
  high : 100 ≤ Plus.j
  cd : ∀ᶠ n in atTop, ContDiff ℝ (Plus.j + 45 : ℕ) (phys n)

/-! ## Horizon -/

/-- Convergence of horizon angles for bounded times. -/
def AnglesVary (a : ℕ → Graph.Horizon) (b : Graph.Horizon) : Prop :=
  ∀ t ≤ 0, ∀ x, rad x = 1 → TendsCAt 0 atTop (fun j => (a j).flow) b.flow (t, x)

/-- Extra continuity of the horizon service, transferred through repair. -/
class AngleOK [Target] [IZone] [AWorker] : Prop where
  varies {s : ℕ → ERequest} {r} :
    AWorker.good r → (∀ j, AWorker.good (s j)) → EVary s r →
    AnglesVary (fun j => AWorker.h (s j)) (AWorker.h r)

class HWorker where
  h : ERequest → Graph.Horizon
  C : ℝ≥0
  good : ERequest → Prop

open HWorker

class HWorkerOK [Target] [IZone] [EWorker] [HWorker] : Prop where
  continuous {s : ℕ → ERequest} {r} :
    EWorker.good r → (∀ j, EWorker.good (s j)) →
    good r → (∀ j, good (s j)) → EVary s r →
    HVaries (fun j => h (s j)) (h r) ∧ AnglesVary (fun j => h (s j)) (h r)

variable [Run] [IField] [EField] [ECore] [HWorker]
open SmoothBranching.EField

structure Sweep (n : ℕ) : Prop where
  good : HWorker.good (request n)
  basic : (h (request n)).Basic Run.seamOrder (Iio o)
  null : (h (request n)).Null (phys n) (Iio o)
  brief : (h (request n)).BriefPast (phys n) (Iio o)
  gap {t x} : t < o → rad x = 1 → |(h (request n)).r (t, x) - Γ.r (t, x)| ≤ width / 2
  lipschitz {t} : t < o →
    LipschitzOnWith C (fun x => (h (request n)).r (t, x)) {x | rad x = 1}

class Sweeps : Prop where
  valid : ∀ᶠ n in atTop, Sweep n
  tends_fold {x : V 3} : rad x = 1 →
    TendsCAt Run.seamOrder atTop (fun n => (h (request n)).r) Γ.r (0, x)

/-- The passage uses this very horizon. -/
class SweepMatch [Closed.Passage] : Prop where
  eq (n : ℕ) : Closed.Passage.h n = HWorker.h (Merger.request n)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
