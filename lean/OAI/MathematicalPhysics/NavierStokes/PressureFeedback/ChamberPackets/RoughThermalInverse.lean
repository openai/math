module
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Data


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open scoped FastVector

namespace PressureFeedback.ChamberPackets

/-- Physical Laplacian in frame `W`. -/
def frameLap (W : R3 → Mat 3 3) (u : R3 → R3) (x : R3) : R3 :=
  ∑ i : Fin 3, advect (fun y => W y (unitVec i)) (advect (fun y => W y (unitVec i)) u) x

def Staff.muteInv (f : Staff) (t : ℝ) (x : R3) := (f.o.F₀ t x).inverse

/-- Componentwise heat operator for the muted metric. -/
def Staff.chill (f : Staff) (p : CostBounds) (u : ℝ → R3 → R3) (t : ℝ) : R3 → R3 :=
  p.ν • frameLap (f.muteInv t) (u t)

/-- Approximate thermal inverse for the rough play.
Uses the *muted* geometry. Exact zero launch and qualitative spatial
smoothness. The solution `u` is two orders smoother in the soft ball.
-/
class ThermalLaw (p : CostBounds) : Prop where
  solve {f} {c : Camera p} (h : Staff.Primed f c) {k s s' a g b}
    (hk : k ≤ 348)
    (hs : Slot.Ok s) (hs' : Slot.Ok s') (hle : s ≤ s')
    (hstep : s.loss + (p.S ^ (1.128 : ℝ))⁻¹ ≤ s'.loss)
    (ha : a ∈ f.period)
    (hin : c.wall.In s.loss g)
    (hg : Ball c k s g b) :
    ∃ u e, Ball c (k + 2) s' u (p.a 897 * b) ∧ Ball c k s' e (b / p.a 897) ∧
      c.wall.In s'.loss u ∧ c.wall.In s'.loss e ∧
      u = prim a f.b (f.chill p u + g + e)

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
