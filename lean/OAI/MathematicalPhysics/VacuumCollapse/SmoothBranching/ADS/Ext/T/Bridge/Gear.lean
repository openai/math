module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round.Axle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TFillTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ward.PatchLantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacWorld

/-!
# The private activity supplying the disk filling problem

After bridging, there is a final active solution (one for all
private rings). Here is the torus account of the resulting
private **venue** metrics (the global references in computational
Cartesian, each including just its own hard part):

* the stationary inputs, core solution, recovery;
* the computational screw for each disk, the ruling lamp, the
  computational frame for the Atlas, and a phase key;
* these coordinates realize each venue metric exactly through
  the broad region;
* the Ward guarantee for pupils fitting a depth criterion.

The lamp itself isn't detuned: it uses the *target* pair of time
frequencies. The screw and frame are detuned. This trivial-looking
distinction matters in the feedback: a change of physical frequency
wouldn't allow a small difference estimate for the physical
oscillatory metric globally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Glide Silo RawVac
open scoped Matrix

variable [Request] [Design] [Block] [Radii.Spec] [Ridge]

namespace Gear

/-- Phases in cycles in the computational coordinates. -/
def lamp (j : Center) : Lamp where
  wind := Round.wind
  center := loc j
  size := rZ
  freq i := Round.target j i / (2 * K.pi)
  num i := Round.axial j i / (2 * K.pi)

def key (j : Center) : KMat 2 2 :=
  (Matrix.of fun i => vec2 ((lamp j).freq i) ((lamp j).num i))⁻¹

variable [Forecast] [Fill.Table]

def screw (j : Center) := Screw.read (Fill.Table.screw j)

/-- Fiber frame taking Atlas coordinates to computational time
and azimuth. -/
def frame (j : Center) : KMat 2 2 :=
  Ward.spin (screw j)

variable [Loop]

def coord (j : Center) (Z : KV 2) : KV 2 :=
  (εZ / K.real (Loop.L (.disk j))) • Z

def Roomy [Fleet] (j : Center) (c : Soft.Cup) : Prop :=
  c.Good diskW ∧
  ∀ Z ∈ disk c,
    Cart.size (coord j Z) ≤ 2 ∧
    -quiet .base (.disk j) ≤
      (Fleet.naked (.disk j)).ann.level ((lamp j).X Z 0 0)

end Gear

open Ell Gear

/-- Stationary input to the raw torus solver. -/
structure Fire where
  θ : KV 2
  S : KFieldM
  H : KFieldV

variable [RawFamily] [KRespond]

abbrev Fire.x (a : Fire) : Flock := RawFamily.solve a.θ a.S a.H
abbrev Fire.δ (a : Fire) (j : Center) : KV 2 := a.x.detune j
abbrev Fire.active (a : Fire) (j : Center) : Ward.Tensor :=
  a.x.active a.S a.H j
abbrev Fire.space (a : Fire) (j : Center) (D : Set (KV 2)) :=
  RawVac.space j (a.δ j) D

variable [Forecast] [Loop] [Fleet] [Vista] [Fill.Table]

class Gear where
  fire : Fire
  valid : Valid (s 473) fire.θ fire.S fire.H
  quality : Quality fire.x (s 473) fire.θ fire.S fire.H
  recovery : Recovery fire.x fire.S fire.H

  lock (j) : screw j = Round.cog j (fire.δ j)
  fits (j) (D) : Ward.Fits (lamp j) (fire.space j D) (frame j)
  right (j) : Ward.Key (lamp j) (key j)
  ready (j) : (lamp j).Ready broad (s 473)
  strobe (j) : Ward.Strobe (lamp j) Round.mzZ
  pos (j) : 0 < (frame j).det
  X (j) (Z t z) : (lamp j).X Z t z =
    (Belt.base (.disk j)).send t z (coord j Z)

  realizes (j) : Ward.Realizes (fire.space j broad) (frame j)
    (fire.active j) (venue (.disk j))
  ward (j) (c) : Roomy j c →
    Ward.Ready (fire.space j (disk c)) (s 477) (fire.active j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
