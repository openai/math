module

public import OAI.NumberTheory.Langlands.BlochKato.World
public import OAI.NumberTheory.Langlands.BoothUnit
public import OAI.NumberTheory.Langlands.SquareHeat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift

/-!
# Recognizing the heat stack
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet Mark EN Lab MarkerBridge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
variable {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}

variable [Arith.HaveSys] [LengthComplete E.R.G]
variable {n : Mixed.Spindle E.R} {N : Sky finiteKit E.R} (g : GLift N)
variable (W : World C k B E r ⟨n,g.regs 1⟩)
variable [HaveMarker]

/-- Heat agrees with the marker-register stack of the Gaussian lift.
Opposite lattice: the `gt (-u)` event of the external score can equally
be read as the `ge u` event of its dual flag. -/
def Lit (H : Heat W.Ext) : Prop :=
  ∀ (A : Lab finiteKit) (q : Mark.Place A) t u,
    W.fresh.emb (OrderDual.ofDual ((H.line q.wires t).val.gt (-u))) =
      W.marker.putCut q ((g.flag 1 (anchor N.gen A t)).ge u)

end OAI.NumberTheory.Langlands.BlochKato.World
