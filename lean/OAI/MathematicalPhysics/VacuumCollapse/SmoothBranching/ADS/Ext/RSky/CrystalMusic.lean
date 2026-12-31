module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CrystalMove

/-!
# Band estimates

The frequency used for the fresh solve is exactly the legacy
frequency at the current clocks. Forcing may change this by an
amount below the low-jet budget of `Clear`. Here we collect uniform
conditions and aperture-width properties. See ADS `roptic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Harbor.Morn] [Harbor.Shed] [Harbor.Legacy]

namespace Wave

variable [Zoom] (a : Wave)

/-- Neutral band conditions. -/
structure Band (D : Set K) (f : Note) : Prop where
  toric : ∀ x ∈ slab D, f.toric x
  close : ∀ x ∈ slab D,
    |f x - Harbor.weight| + |f.ω x - Harbor.weight| + |f.Ω x| ≤ a.d 257
  tempo : ∀ x ∈ slab D, f.ω x ∈ Icc 0.18 0.2
  twist : ∀ x ∈ slab D, x.c ∈ Icc 0.239 0.241 →
    f.Ω x ∈ Icc (a.p.s / 2000) (2 * a.p.s) ∧
    -difZ f.Ω x Label.dc ∈ Icc (a.p.s^2 / 2000) (2 * a.p.s^2)

/-- A stationary sample. -/
def mute : Note :=
  fun x => a.tune (((x.atAng 0 0).atV 0).atT 0)

structure Music : Prop where
  /-- `prism` for fresh probes. -/
  prism {x : K → Label K} (h : Arc x) (hd : (x 0).c ∈ Icc 0.092 0.25)
      (hc : ∀ s ∈ delta, High a.p.w ((x s).c - (x 0).c))
      (hv : ∀ s ∈ delta, High a.p.delay ((x s).v - (x 0).v))
      (ht : ∀ s ∈ delta, High (a.p.delay - a.baseCost) ((x s).t - (x 0).t)) :
    Arc (fun s => a.tune (x s)) ∧ Arc (fun s => a.tune.ω (x s)) ∧ Arc (fun s => a.tune.Ω (x s))
  paid : Paid a.mist (slab (Icc 0.092 0.25)) a.tune
  omega : ∀ x ∈ slab (Icc 0.092 0.25),
    a.tune.Ω x = a.p.lens.speed (a.clock x, x.c)
  close : ∀ x ∈ slab (Icc 0.092 0.25),
    |a.tune x - Harbor.weight| + |a.tune.ω x - Harbor.weight| + |a.tune.Ω x| ≤ a.d 258
  twist : ∀ x ∈ slab (Icc 0.239 0.241),
    a.tune.Ω x ∈ Icc (a.p.s / 1000) a.p.s ∧
    -difZ a.tune.Ω x Label.dc ∈ Icc (a.p.s^2 / 1000) (a.p.s^2)
  band : a.Band (Icc 0.092 0.25) a.tune
  dale : ∀ x ∈ slab (Icc 0.092 0.25), ∀ y : Label K, y.c = x.c →
    Price (1.85 * a.baseCost) (a.tune y - a.tune x) ∧
    Price (1.85 * a.baseCost) (a.tune.ω y - a.tune.ω x) ∧
    Price (1.85 * a.baseCost) (a.tune.Ω y - a.tune.Ω x)
  loop : ∀ x ∈ slab (Icc 0.092 0.25), ∀ h, a.Loop h → a.tune (x+h) = a.tune x
  turn : ∀ x ∈ slab (Icc 0.092 0.25), ∀ h, a.Turn h → a.tune (x+h) = a.tune x

  chordOpen : a.chord.Open (a.w 40)
  muteBand : a.Band a.core a.mute
  mutePaid : Paid a.mist (slab a.core) a.mute
  chordWage : Wage a.chord a.mute

  beatOpen : a.beat.Open (a.w 181)
  mix {C r w slack} : a.Clear C r w slack → a.mist ≤ w → 0 ≤ slack →
    a.Band a.core (a.tune + r)

  chimeOpen : a.chime.Open (a.w 40)
  chimeWage : Wage a.chime a.tune
  moveWage (m : a.Move) : m.Correct → Wage m.schedule a.tune

end Wave

class MusicTheory : Prop where
  music [Zoom] (a : Wave) : a.Valid → a.Music

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
