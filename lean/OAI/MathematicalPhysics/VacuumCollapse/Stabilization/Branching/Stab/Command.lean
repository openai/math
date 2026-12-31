module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Meter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Device
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Tuning controls

Everything to specify the optical and east outputs as functions of the metrics.
-/

@[expose] public section

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

open SmoothBranching

@[ext] structure Cmd where
  job : Hb.Job
  kit : Hb.MarkKit
  device : EastDevice
  knobs : Hb.Knob → ℝ
  slip : Code.Node → ℝ
  tilt : Hb.TiltKey → ℝ

instance : Inhabited Cmd := ⟨⟨default, default, default, 0, 0, 0⟩⟩

namespace Cmd

variable (c : Cmd)

def rack : Gear.Rack := ⟨c.job.c.nodes, c.kit.setting⟩

def row (g : Bichar.Met) : Hb.Row → ℝ := c.kit.eval c.job g c.knobs c.slip c.tilt

def drow (g h : Bichar.Met) (dk : Hb.Knob → ℝ) (r : Hb.Row) : ℝ :=
  deriv (fun t : ℝ => c.kit.eval c.job (g + t • h) (c.knobs + t • dk) c.slip c.tilt r) 0

def opening : Code.Node → ℝ := Hb.opening c.knobs c.slip

/-- Bridge detuning residuals. -/
def detune (g : Bichar.Met) (n : Code.Node) : ℝ :=
  c.kit.detune c.job g n + c.opening n ^ 2

/-- All active knob keys. -/
def active : Finset Hb.Knob := c.job.keys ∪ c.device.keys

/-- Knobs varied in tuning. -/
def adjust : Finset Hb.Knob := c.job.knobs ∪ c.device.keys

open Filter Topology in
def TendsKnobs {ι : Type} (l : Filter ι) (z : ι → Hb.Knob → ℝ) (z₀ : Hb.Knob → ℝ) : Prop :=
  ∀ a ∈ c.active, Tendsto (fun i => z i a) l (𝓝 (z₀ a))

lemma west_active : c.job.keys ⊆ c.active := Finset.subset_union_left

lemma east_active : c.device.keys ⊆ c.active := Finset.subset_union_right

lemma west_adjust : c.job.knobs ⊆ c.adjust := Finset.subset_union_left

lemma east_adjust : c.device.keys ⊆ c.adjust := Finset.subset_union_right

lemma active_eq : c.active = c.job.presets ∪ c.adjust :=
  Finset.union_assoc ..

lemma adjust_active : c.adjust ⊆ c.active := by rw [c.active_eq]; exact Finset.subset_union_right

variable {c}

lemma active_congr {d : Cmd} (h : c.job = d.job) (h' : c.device = d.device) :
    c.active = d.active := by rw [active, active, h, h']

lemma adjust_congr {d : Cmd} (h : c.job = d.job) (h' : c.device = d.device) :
    c.adjust = d.adjust := by rw [adjust, adjust, h, h']

open Filter Topology

variable {ι : Type} {l : Filter ι} {z : ι → Hb.Knob → ℝ} {z₀ : Hb.Knob → ℝ}

lemma TendsKnobs.west (h : c.TendsKnobs l z z₀) (a) (ha : a ∈ c.job.keys) :
    Tendsto (fun i => z i a) l (𝓝 (z₀ a)) :=
  h a (c.west_active ha)

lemma TendsKnobs.east (h : c.TendsKnobs l z z₀) (a) (ha : a ∈ c.device.keys) :
    Tendsto (fun i => z i a) l (𝓝 (z₀ a)) :=
  h a (c.east_active ha)

lemma TendsKnobs.congr (h : c.TendsKnobs l z z₀) {d : Cmd}
    (hj : c.job = d.job) (hd : c.device = d.device) : d.TendsKnobs l z z₀ := by
  rw [TendsKnobs, ← active_congr hj hd]
  exact h

end Cmd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
