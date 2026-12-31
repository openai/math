module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Recover
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Integral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VertMacro

/-!
## Vertical naturality

Playing packets commutes with vertical operators, by linearity and
fiberwise dependence.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

section

open Analysis.AsymptoticField Set Filter Topology

variable [Scale] {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

open scoped FastPack

namespace Deck

variable {p : Tile X} {b : Tile Y}
variable (d : Deck p b) (c : Band)

theorem play_prim (f : Packet (b.prod c.tile)) :
    (d.prod c.tile).play (Pack.map c.prim f) = c.prim ((d.prod c.tile).play f) := by
  refine natural (fun (x, z) hx _ _ h => ?_) f
  change c.prim _ (d.base x, z) = _
  rw [c.prim_apply _ (d.dom hx.1) hx.2, c.prim_apply _ hx.1 hx.2]
  exact c.intervalIntegral_agree (fun u hu => h (x, u) ⟨hx.1, hu⟩ rfl rfl) c.lo_mem hx.2

theorem play_upper (f : Packet (b.prod c.tile)) :
    (d.prod c.tile).play (Pack.map c.upper f) = c.upper ((d.prod c.tile).play f) := by
  refine natural (fun (x, z) hx _ _ h => ?_) f
  change c.upper _ (d.base x, z) = _
  rw [c.upper_apply _ (d.dom hx.1) hx.2, c.upper_apply _ hx.1 hx.2]
  exact c.intervalIntegral_agree (fun u hu => h (x, u) ⟨hx.1, hu⟩ rfl rfl) hx.2 c.hi_mem

theorem play_integ (l r : 𝓡) (f : Packet (b.prod c.tile)) :
    d.play (Pack.map (c.integ l r) f) = c.integ l r ((d.prod c.tile).play f) := by
  refine natural (fun x hx _ _ h => ?_) f
  rw [c.integ_apply' _ _ _ (d.dom hx), c.integ_apply' _ _ _ hx]
  exact c.intervalIntegral_agree (fun u hu => h (x, u) ⟨hx, hu⟩ rfl rfl)
    (c.tile.clip_mem l) (c.tile.clip_mem r)

theorem play_em {η : 𝓡} (hη : ‖η‖ < c.radius) (f : Packet (b.prod c.tile)) :
    (d.prod c.tile).play (Pack.map (c.em η) f) = c.em η ((d.prod c.tile).play f) := by
  refine natural (fun (x, z) hx _ _ h => ?_) f
  exact c.em_congr hη (d.dom hx.1) hx.1 (fun u hu => h (x, u) ⟨hx.1, hu⟩ rfl rfl) z hx.2

end Deck

end

/-! ### Going between packets and physical moments -/

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale] {w : Width}

namespace Packet

theorem playQ_liftQ (f : Ypk) : playQ (liftQ f) = TrigonometricField.fst (playY f) :=
  deckY.play_fst qBand.tile f

theorem playY_liftY (f : Skt) : playY (liftY f) = TrigonometricField.fst (playS f) :=
  deckS.play_fst yBand.tile f

theorem playY_intQ (f : Qpkt) : playY (intQ f) = qBand.total (playQ f) :=
  deckY.play_integ qBand qBand.lo qBand.hi f

theorem playQ_loQ (f : Qpkt) : playQ (loQ f) = qBand.prim (playQ f) :=
  deckY.play_prim qBand f

theorem playQ_hiQ (f : Qpkt) : playQ (hiQ f) = qBand.upper (playQ f) :=
  deckY.play_upper qBand f

end Packet

/-- Integrate in profile coordinates, then recover the packet. -/
def PhysQ.sumQ (f : PhysQ) : Ypk :=
  deckY.recover (qBand.total f)

theorem PhysQ.sumQ_eq {f g} (hg : TSlow w g) (h : playY g = qBand.total f) :
    sumQ f = g := by
  rw [sumQ, ← h, deckY.recover_play hg]

theorem Packet.TSlow.sumQ_playQ {f : Qpkt} (hf : TSlow w f) :
    PhysQ.sumQ (playQ f) = intQ f :=
  PhysQ.sumQ_eq (vert_intQ.tSlow hf) (playY_intQ f)

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
