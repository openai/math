module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.BaseSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Steer.Spec

import OAI.MathematicalPhysics.NewtonianGravity.Two.Path
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio
import OAI.MathematicalPhysics.NewtonianGravity.Two.Arm
import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Proof
import OAI.MathematicalPhysics.NewtonianGravity.Two.Frame.Steering
import OAI.MathematicalPhysics.NewtonianGravity.Two.J
import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Control
import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Relay.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Two.Scale
import OAI.MathematicalPhysics.NewtonianGravity.Two.Turn.Proof

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Steer

open Euler Filter

public theorem spec (base : Base.Spec) (euler : Euler.Spec) (loss : Loss.Spec) : Spec := by
  refine ⟨?_, Density.probeProof⟩
  intro m hm K hK hpos
  -- Choose the station at a wall with rich holonomy.
  obtain ⟨D, hD⟩ := loss.holonomy hm
  have h : (-1/2 : ℝ) < 0 := by norm_num
  obtain ⟨H, hs, hp⟩ := base.para D.split hm.pos h
  obtain ⟨hd, hr⟩ := hD h hs hp
  let S : Station := ⟨m, -1/2, H⟩
  have good : S.Good := ⟨hp.toIsSeam, hp.safe_zero⟩
  -- The repeated Euler turns give a spin sequence.
  have hν : 11 / 8 ≤ m.nu := Wedge.Pos.nu_lb hm.pos .B hm.bc (hm.ab.trans hm.bc)
  obtain ⟨j, θ, hj, hθ, series⟩ := Turn.spec euler m hm.pos hν
  let σ := Turn.spinSeq m j
  have hσ : SmallSpin σ := ⟨Turn.spinSeq_tendsto hν j, Turn.spinSeq_pos m hj⟩
  -- Connect back to this station; this also gives terminal access.
  have wall : H.split ≠ .C := by rw [hs]; cases D <;> decide
  obtain ⟨reg, arm⟩ := Arm.spec base euler.frame euler.armCut loss.arms S ⟨good, wall, hp, hr⟩
  have made := arm σ θ hσ hθ series
  have exit := made.exit K hK hpos
  -- Open the collinear passages (including in space).
  obtain ⟨col, hol⟩ := S.collinear_dock hd hr hp.cartanic hσ
  -- Now both families needed for density are available.
  obtain ⟨A, B, turns⟩ := made.turns
  have out : Density.Output S σ :=
    Density.proof ⟨good, hσ, ⟨_, hol⟩, A, B, θ, turns⟩
  -- Match a Lagrange visit to Euler on the same sequence for the relay.
  obtain ⟨late, ⟨f⟩⟩ := J.results euler good hν reg hj (Turn.period_pos hν)
  have relay := R.Relay.bridge good hσ col (R.control good col) f
  refine ⟨H, σ, good, hp.toIsPara, hσ, late, relay, out.twist, exit, ?_⟩
  -- Assemble outcomes for large scaled radius, then far enough along the sequence.
  filter_upwards [eventually_gt_atTop 0, R.detect col hσ,
    exit.eventually hσ, out.saddle] with R hR hd he hs
  filter_upwards [good.setup hσ hR, out.frames R hR, hd, he, hs] with n hg hf hd he hs
  exact ⟨hg, Frame.canSteer hg rfl hf.1 hf.2, he, hd, hs⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Steer
