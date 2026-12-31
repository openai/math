module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Sound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Nylon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Frame

/-!
# The transition wave operators on an actual annulus

Context for applying the oscillators in this directory. One can use
just long waves, or all waves (and include usage with the extra clock).

* `Setting`: parameters, shutter, optional extra clock from a Lamp;
  to be used with the Head geometry.
* `Weather`: criterion on a metric for vacuum inversion.
* `Armor`: calibration warranty.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open T.Glide ZoomCalc Axis DSL E.Place

variable [Zoom]

/-- Metric of the quiet annulus. -/
def nominal (a : Ann K) : MF := fun x => (a.gCart x).map (algebraMap K KC)

/-- Lower boundary for the aperture, at level r with a halo. -/
def Shore (a : Ann K) (D r : K) (x : K4) : Prop :=
  ∀ ε : ℝ, 0 < ε → r - K.real ε * D ≤ a.level x

variable [Request] [Design] [Forecast] {m : Menu}

namespace Skin

variable (s : Skin m)

/-- Depth unit at bottom of area. -/
def bottom (d : Dial K) : K := if s.wide then d.δ ^ 2 else d.W

abbrev Stage (x : K4) : Prop :=
  ∃ h, s.enjoys h ∧ Stave.Bright ((s.b.chart h).pad x)

/-- Where metric tests are needed. -/
def site : Set K4 :=
  {x | x ∈ s.shutter ∧ ∃ h, s.enjoys h ∧ x ∈ s.footprint h}

/-- Additional data criterion in the case allowing the extra clock. -/
structure Uses (a : Ann K) (l : Lamp) : Prop where
  clear : ∃ w, w ≤ s.fee ∧ l.Clear a w (s.f * db m)
  torque (h z) : s.kit.torque h z =
    s.b.turn * l.M * (s.b.angle h * s.b.pitch) ^ 2 / 2
  apron {x} : x ∈ s.site → x ∈ s.apron →
    disc (s.f * (db m * 2.15)) x ⊆ s.apron
  xi {p} : p ∈ a.pocketBand →
    a.pocketChart p ∈ s.site → a.pocketChart p ∈ s.apron →
    ∀ {η}, IntK η → s.band η →
      s.xi η (a.pocketChart p) = KC.wave (η * l.χ p)

structure Setting (a : Ann K) (d : Dial K) : Prop where
  unit : s.kit.unit = a.pocketUnit
  tiny_pos : 0 < s.kit.tiny
  tiny : Price (100 * s.f) s.kit.tiny
  edge (h) : s.edge h = d.χ * s.b.dur h
  shutter : ∃ r ∈ Set.Icc (-0.02 * s.bottom d) (0.00001 * s.bottom d),
    ∀ x, s.Stage x → (x ∈ s.shutter ↔ Shore a (s.bottom d) r x)
  lifts : Lifts s.kit.cut
  cut (x) : Price 0 (s.kit.cut x)
  supp (x) : s.Stage x → s.kit.cut x ≠ 0 → x ∈ s.shutter
  lambda : s.Λ.Nonempty ∧ ∀ c ∈ s.Λ, Price (-s.fee) c
  zero (x) : s.xi 0 x = 1
  short : s.wide = false → s.kit.torque = 0
  wide : s.wide = true → ∃ l, s.Uses a l

/-- Changes of metric: successive perturbations can have
different widths if price gains compensate. -/
inductive Shift (x : K4) : MF → Prop
  | localZero {y} : NearZ x {p | y p = 0} → Shift x y
  | shock {y} (w : ℝ) : 1000 * s.cost ≤ w →
      Hol y (disc w x) → (∀ z ∈ disc w x, Price (10 * w) (y z)) →
      Shift x y
  | add {y z} : Shift x y → Shift x z → Shift x (y + z)

/-- A metric is well behaved if near active points it's a perturbation
of the quiet metric, with a global regularity and branch condition. -/
structure Weather (a : Ann K) (g : MF) : Prop where
  shift {x} : x ∈ s.site → s.Shift x (g - nominal a)
  regular : ∃ t, UniformZ t g
  symm (x) : (g x).IsSymm
  negative (x) : (g x).det.re < 0

structure Armor [E.Size] (a : Ann K) : Prop where
  issued : s.Issued
  pathC : Pathed s.kit.harp.C
  pathT : Pathed s.kit.harp.T
  pathBuzz : Pathed s.kit.buzz
  nylonC : Nylon s.kit.harp.C
  nylonT : Nylon s.kit.harp.T
  nylonBuzz : Nylon s.kit.buzz
  weather {g} : s.Weather a g → s.plan.Background g

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre
