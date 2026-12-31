module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs

/-!
# Action of the quantized phase on packets

The basis for the path recovery and the extraction of the phase in
the current calculations of ADS X–Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable [Request] [Design] [Scene] [RakeData] [Press]

/--
Packet contract for our quantization: its value on analyzed packets
is to leading order just the scalar phase on their labeled rays.
Use when packet uncertainty is small relative to the phase scales,
in frequency and position.
-/
class PocketAPI : Prop where
  packet {p R tc t : Hy ℝ} (hp : RakeScale p R) (ht : Ev (|t - tc| ≤ 0.003 * R))
    {v : Hy PartVeil} (hv : PartVeil.Basic v)
    (hx : rakeWidth p R / v.R ≲[faint] N ^ (-0.2 : ℝ))
    (hξ : N ^ (0.2 : ℝ) ≲[faint] v.p * rakeWidth p R) :
    let r : Hy Rake := rake p R tc
    OMB faint 1 1
      (r.matrix t ⊚ v.space t -
        MatOp.diag (fun i : r.Label =>
          v.val i.2.1 t (r.pos t i.2.1 i.1) (r.freq t i.2.1 i.1)) ⊚ r.matrix t)
      (N ^ (-0.0005 : ℝ) / v.R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
