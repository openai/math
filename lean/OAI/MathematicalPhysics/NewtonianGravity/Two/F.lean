module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.FSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Steer.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Focus
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.TwistSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Entrance
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Calib
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Terminal
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Action
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Conjugacy

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Euler Filter

/-- Calibration at a fold, given our local hypotheses. -/
public theorem calibrate {T : Setup} (hT : T.Good)
    (steer : Frame.CanSteer T) (detect : T.Detect) (ellipse : Twisted T)
    (seed : T.Seed) : CanFocus T := by
  intro _ K α hK hInf
  let c : Clock := ⟨K, hK, hInf⟩
  obtain ⟨aim, tune⟩ := Terminal.spec T hT detect steer c
  exact Finale.spec T hT c tune α
    (prepared Entrance.spec T hT steer detect ellipse seed c aim α)

public theorem spec (epoch : EpochAPI) (steer : Steer.Spec) (vf : VF.Spec) : Spec := by
  intro m hm ht h₁ h₂ K hc hpos
  have ord : Wedge.Ordered m := ⟨hm, h₁, h₂⟩
  obtain ⟨H, σs, R⟩ := steer.results m ord K hc hpos
  let S : Station := ⟨m, -1/2, H⟩
  refine ⟨S, σs, rfl, rfl, R.para, R.small, R.exit, ?_⟩
  have fold := vf R.good ord R.small R.late R.relay
  have ell := Twist.spec R.good R.small R.twist
  filter_upwards [R.ready, ell, fold] with r ready ell fold
  filter_upwards [ready, ell, fold] with n ready ellipse seed
  have focus : CanFocus (S.setup (σs n) r) :=
    calibrate ready.good ready.steer ready.detect ellipse seed
  exact ⟨ready.good, Dimer.spec epoch Action.spec Dimer.conjugacySpec _ ready.good ht rfl R.para
    ready.steer focus, ready.steer, ready.saddle⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.F
