module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicGoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.CenterBerth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Center.Dock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationBase

/-!
# From a gas ladder to raw vacuum paths

A ladder-shaped path (through macroscopic data) can be followed by
a ladder of actual periodic vacua. Each spine edge has an auxiliary
branch, a stub, at its far end. The anchor (at the very start) and
each of the stub ends are special: there is a filling condition at
each, for continuing the construction outwards (anchor) or inwards
(stub ends). See `LadderAPI`. Compare PRS Part I.F–K; we do not need
a smoothly varying period – one can pass to longer periods by
repetition. Also this is the raw stage: regularity fixed from the
start, not rising. But geometry tests of any requested accuracy can
be met (with the test order fixed), separately on each rung.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render DeckStat Set Filter
open scoped Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Shape -/

structure Ladder (α : Type) where
  spine : ℕ → unitInterval → α
  stub : ℕ → unitInterval → α

namespace Ladder

variable {α : Type}

def arm (f : Ladder α) (n : ℕ) (b : Bool) := if b then f.stub n else f.spine n

abbrev anchor (f : Ladder α) := f.spine 0 0

structure Glue (f : Ladder α) : Prop where
  step (n) : f.spine n 1 = f.spine (n+1) 0
  seam (n) : f.spine n 1 = f.stub n 0

end Ladder

/-! ## Gas track -/

structure MacroSeed (l : ℕ) (y : Seed) : Prop where
  reg : Cone.GasGood 1 y
  css : Render.IsCSS y
  gentle : Damping.Gentle l y.1
  mem : (seedC (gasMode 2) l).mem y

structure GasTrack (l : ℕ) (gas : Ladder Seed) : Prop extends gas.Glue where
  seed (n b t) : MacroSeed l (gas.arm n b t)
  cont (n b t) : (seedC (gasMode 2) l).Tendsto (gas.arm n b) (𝓝 t) (gas.arm n b t)
  berth (n) : Cone.Center.Berth l (gas.stub n 1)

/-! ## Raw vacuum track -/

structure RawTrack (k m : ℕ) (gas : Ladder Seed) (M : ℕ → ℝ) (budget : ℕ → ℕ)
    (pitch : ℕ → ℕ) (raw : Ladder Tensor) : Prop extends raw.Glue where
  large (n) : 2 ≤ pitch n
  step_dvd (n) : pitch n ∣ pitch (n+1)
  cont (n b t) : (cdGauge k).Tendsto (raw.arm n b) (𝓝 t) (raw.arm n b t)
  goal (n b t) : ∃ s, Goal k m (pitch n) (M n) (gas.arm n b s).1 (raw.arm n b t)
  left (n b) : Goal k m (pitch n) (M n) (gas.arm n b 0).1 (raw.arm n b 0)
  right (n b) : Goal k m (pitch n) (M n) (gas.arm n b 1).1 (raw.arm n b 1)
  dock (n) (hd : Damping.Damped coreLevel (raw.stub n 1)) : Cone.Center.Dock (budget n) k (raw.stub n 1)

/-- Physical brightness. -/
abbrev lightOf (y : Seed) : Glow := Gas.phys (Gas.light y.1 (y.2 ^ 2))

class LadderAPI : Prop where
  realize (k m : ℕ) :
    ∀ᶠ l in atTop, ∀ gas, GasTrack l gas →
      ∃ Bmin : ℝ, ∀ P : Plan,
        P.TwinReady l univ (met gas.anchor.1) (lightOf gas.anchor) → Bmin ≤ P.B →
        ∀ (M : ℕ → ℝ) (budget : ℕ → ℕ), (∀ n, 2 ≤ M n) →
          ∃ pitch raw, RawTrack k m gas M budget pitch raw ∧
            ∃ d : TwinDraw, d.Valid k P (met raw.anchor) (M 0)

/-! ## Projections -/

variable {y : Seed} {k l m : ℕ} {gas : Ladder Seed}
  {M : ℕ → ℝ} {budget pitch : ℕ → ℕ} {raw : Ladder Tensor}

theorem MacroSeed.of_le (h : MacroSeed l y) (hk : k ≤ l) : MacroSeed k y :=
  { h with gentle := h.gentle.of_le hk, mem := (seedC_drop hk).mem h.mem }

theorem MacroSeed.metric_mem (h : MacroSeed l y) : (cdGauge l).mem y.1 :=
  let ⟨_, hr⟩ := h.mem
  ⟨_, hr.1⟩

theorem GasTrack.anchor (h : GasTrack l gas) : MacroSeed l gas.anchor :=
  h.seed 0 false 0

theorem GasTrack.metric_cont (h : GasTrack l gas) (n b t) :
    (cdGauge l).Tendsto (fun s => (gas.arm n b s).1) (𝓝 t) (gas.arm n b t).1 :=
  (Gauge.tendsto_prod.mp (h.cont n b t)).1

theorem GasTrack.compact (h : GasTrack l gas) (n b) :
    (cdGauge l).Compact (range fun t => (gas.arm n b t).1) := by
  rw [← image_univ]
  refine Gauge.compact_image isCompact_univ (fun t _ => (h.seed n b t).metric_mem) (fun t _ => ?_)
  rw [nhdsWithin_univ]
  exact h.metric_cont n b t

theorem RawTrack.base (h : RawTrack k m gas M budget pitch raw) (n b t) :
    BaseRaw k (pitch n) (raw.arm n b t) :=
  let ⟨_, hs⟩ := h.goal n b t
  hs.base

theorem RawTrack.anchor (h : RawTrack k m gas M budget pitch raw) :
    Goal k m (pitch 0) (M 0) gas.anchor.1 raw.anchor :=
  h.left 0 false

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
