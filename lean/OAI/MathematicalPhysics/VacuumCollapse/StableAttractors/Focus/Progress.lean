module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady

/-!
# Parameters organizing the focused recurrence

For each scenario (training/carving, probing), `ProgressAPI` give steps to construct an expansion. This
file: `Track` parameters and basic assumptions on them. See also
`Studio` for stages *within* the recurrence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {c : Source.Config} {j : Job c}

open Veil ER Set
open Corner hiding Pt

/-- Fixed configuration. Here we have the particular venue `v`,
as opposed to `Job.Scene`. -/
structure Scene (v : j.Venue) : Prop where
  ground : Ground j
  sound : v.Sound

/-- Run parameters, along with `j`. Venue and frequency; limiting
aperture `b`; insertion tick `e`; leading data `u`; target `r`. -/
structure Track (j : Job c) where
  v : j.Venue
  K : Scale
  b : ℝ
  e : Tick
  u : ℋ (Harp j)
  r : ℋ Target

namespace Track
variable (s : Track j)

/-- Variation for pinning (training or carving): wave inserted
in primal. In a probing job we instead insert in a periodic
variation, around an inactive primal. -/
def pin : Bool := !s.e.δ

/-- Common hypotheses. In particular: admissible data, target
only for pinning; for pinning, nodes separated from the period
seams (`Seams`). -/
structure Fits : Prop extends Scene s.v where
  width : s.b ∈ Ico 0 (j.w / 8)
  pos : 0 < s.e.n
  harp : Harp.OK j s.K s.b s.u
  force : Admissible j s.K s.r
  untargeted : s.pin = false → Ev (s.r = Target.zero)
  seams : s.pin = true → s.v.Seams

abbrev Safe := Leaf.Safe s.v s.K s.pin s.b
abbrev Healthy := World.Healthy s.v s.K s.pin s.b
abbrev Runs := World.Runs s.v s.K s.b s.e s.u s.r
abbrev Lite := World.Lite s.v s.K s.b
abbrev Opening := World.Opening s.v s.K s.b s.e s.u
abbrev Halt := World.Halt s.v s.b

/-- Pinned job. Training: macro controller, profile control.
Carving: stability. -/
structure Funded : Prop extends Fits s where
  active : s.pin = true
  width_zero : s.b = 0
  inject : s.e = ⟨j.order, false⟩
  train : j.order = 1 → j.root.Catch j.box ∧ Controller s.v s.K s.u
  carve : j.order ≠ 1 → 8 ≤ j.order ∧ j.root.Stable

/-- Probing job. -/
structure Testing : Prop extends Fits s where
  insert : s.e = ⟨1, true⟩
  first : j.order = 1

variable (w : ℋ (World j))

/-- Node invariant for probing: primal inactive through order
`n`, variation pure first harmonics (at all orders). -/
structure Rest (n : ℕ) : Prop where
  primal (i : j.Id) (k : ℋ ℤ) : Coil.PrimalRest (s.v.hub i s.b) (w.coil i k) n
  first (i : j.Id) (k : ℋ ℤ) : Ev ((w.coil i k).probe = w.coil i k)

end Track

namespace World

/-- Agreement through a tick. -/
def Agrees (z : Tick) (w d : ℋ (World j)) : Prop :=
  ∀ t ≤ z, Ev (w t = d t)

/-- Support in a finite low set. -/
def Ends (w : World j) (z : Tick) : Prop :=
  ∀ t, ¬ t ≤ z → w t = 0

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
