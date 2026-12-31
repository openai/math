module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Peak

/-!
# Preparing the bridges and mates

We contribute
* `mount`: to the ridge data, determined early;
* `Show`: recipe for the bridge layer and its mating layer.

`Favor`: to organize choices of sufficiently small parameters for our
arguments about these two layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealLinear

open Ultra ZoomCalc

def mount (p : ℝ) : Mount := ⟨rise p, riseK p⟩

theorem mount_ok [Grain] : (mount Grain.p).OK := by
  let b : Board := {
    p := Grain.p
    pos := Grain.pos
    small := Grain.tiny.trans (by norm_num)
    y₁ := 0.5668
    y₂ := 0.5692
    loc₁ := by rlinear
    loc₂ := by rlinear
  }
  refine ⟨?_, ⟨100, fun x y => lip_rise b.budget y x⟩, b.rise_le⟩
  intro _ _ _ _ h
  exact rise_reads b.budget h

class Mounts [Grain] [Peaks] : Prop where
  eq : Peaks.mid = mount Grain.p

variable [Request] [Design] [Forecast]

class Show [Block] where
  bridge : Piecework
  mate : Piecework

variable [Block]

class Fit [Show] [PiecerAll] : Prop where
  bridge : Piecer.piece .bridge = Show.bridge
  mate : Piecer.piece .mate = Show.mate

class Favor where
  grants : Grain → Margin → Prop
  preparation : PreGrains fun g => Prepares (grants g)

class ReadyFavor [Favor] [g : Grain] : Prop where
  preparation : Prepares (Favor.grants g)

class Honored [Favor] [g : Grain] [m : Margin] : Prop where
  ok : Favor.grants g m

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
