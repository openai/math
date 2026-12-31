module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Arm.RegularSpec

import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Connect
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.LingerBuild
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Join
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Jets
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Attach
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Spiral
import OAI.MathematicalPhysics.NewtonianGravity.Two.J.Global

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Euler

/-- The matching results used for the fold and for relay. -/
public theorem results (e : Euler.Spec)
    {S : Station} (h : S.Good) (hν : 11 / 8 ≤ Wedge.nu S.m) (a : Arm.Regular S)
    {j t : ℝ} (hj : 0 < j) (ht : 0 < t) :
    Late S (Wedge.frame S.m) (fun n => j * Real.exp (-t * n)) ∧
    Nonempty (Fountain S (fun n => j * Real.exp (-t * n))) := by
  have hk : 1 < (Wedge.frame S.m).k₁ := by
    rw [Wedge.frame_k₁]
    linear_combination 2 * hν
  have he : Spiral (Wedge.frame S.m) :=
    ⟨e.frame.frame h.pos, Wedge.frame_real _, zero_lt_one.trans hk,
      by rw [Wedge.frame_k₂]; linear_combination hν⟩
  have ha {v} (d : EDwell (Wedge.frame S.m) v) : Attachment S d :=
    attach e.radial e.armCut e.ejection a (flex e.radial he d)
  rw [← geo_exp]
  constructor
  · obtain ⟨d⟩ := e_dwell e.radial he ht
    exact late (ha d) rfl hj
  · obtain ⟨L, hm, hl⟩ := e.frame.lagrange h.pos
    obtain ⟨u, hu, hi⟩ := he.exists_irr
    obtain ⟨d⟩ := l_dwell e.radial hl ht
    obtain ⟨c⟩ := e_dwell e.radial he hu
    have hc := connect e.radial globalSpec hl he hk hm d c
    exact fountain hm (coneJets hm rfl hc (ha c) hi) (joinJets e.hg hl hm d hj)

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
