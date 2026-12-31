module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket

/-!
# Columns of fields and packets
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField FiberEquations Column
open scoped FastPack

variable [Scale]

/-- Height tile: Taylor series can be used throughout the *open ball*,
without needing convergence estimates at the norm boundary. -/
def FiberEquations.Column.heightTile : Tile 𝓡 where
  dom := {h | ‖h‖ < reach}
  cap := {h | ‖h‖ < reach}
  cap_mem := (isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : 𝓡)‖ < reach from (norm_zero.trans_lt reach_pos))
  nonempty := ⟨0, norm_zero.trans_lt reach_pos⟩
  step _ _ hx hv _ ht := um_add_lt hx ((um_smul_left ht le_rfl).trans_lt hv)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Add a collar to a tile. -/
abbrev Tile.sky (b : Tile X) := b.prod heightTile

namespace FiberEquations.Column

variable (b : Tile X)

def fld (et ex ea : X) : Column X (TrigonometricField b) (TrigonometricField b.sky) 𝓒 where
  tr := TrigonometricField.slice 0
  dh := TrigonometricField.pd (0, 1)
  ev x h := TrigonometricField.ev (x, h)
  lift := TrigonometricField.fst
  H := TrigonometricField.build b.sky (fun y => y.2)
  dt := TrigonometricField.pd (et, 0)
  dx := TrigonometricField.pd (ex, 0)
  da := TrigonometricField.pd (ea, 0)

def pkt (et ex : X) : Column X (Packet b) (Packet b.sky) (Pack Label 𝓒) where
  tr := Pack.map (TrigonometricField.slice 0)
  dh := Packet.pd (0, 1)
  ev x h := Packet.ev (x, h)
  lift := Pack.map TrigonometricField.fst
  H := Pack.single 0 (fld b et ex 0).H
  dt := Packet.pd (et, 0)
  dx := Packet.pd (ex, 0)
  da := Packet.da

variable {b} (et ex ea : X)

theorem height_zero : (0 : 𝓡) ∈ heightTile.dom := norm_zero.trans_lt reach_pos

theorem fld_ev (f : TrigonometricField b.sky) (x : X) (h : 𝓡) :
    (fld b et ex ea).ev x h f = f (x, h) := rfl

theorem fld_lift (f : TrigonometricField b) {x} (hx : x ∈ b.sky.dom) :
    (fld b et ex ea).lift f x = f x.1 :=
  TrigonometricField.fst_apply _ hx

theorem fld_tr (f : TrigonometricField b.sky) {x} (hx : x ∈ b.dom) :
    (fld b et ex ea).tr f x = f (x, 0) :=
  TrigonometricField.slice_apply f height_zero hx

theorem fld_H {x} (hx : x ∈ b.sky.dom) : (fld b et ex ea).H x = x.2 := by
  let := b.sky.model
  exact TrigonometricField.build_apply (Tile.fits_linear (b := b.sky) (l := .snd ..)
    ⟨reach, fun _ h => le_of_lt h.2⟩) hx

theorem pkt_lift (f : Packet b) (i : Label) {x} (hx : x ∈ b.sky.dom) :
    (pkt b et ex).lift f i x = f i x.1 :=
  TrigonometricField.fst_apply _ hx

theorem pkt_tr (f : Packet b.sky) (i : Label) {x} (hx : x ∈ b.dom) :
    (pkt b et ex).tr f i x = f i (x, 0) :=
  TrigonometricField.slice_apply (f i) height_zero hx

theorem pkt_H :
    (pkt b et ex).H = Pack.single 0 (fld b et ex 0).H := rfl

end FiberEquations.Column

namespace EmissionCurve

/-- Column over fields on coordinates ((time, meridian), angle). -/
abbrev columnF (b : Tile ((𝓡 × 𝓡) × 𝓡)) := Column.fld b Frame.et Frame.ez (0, 1)

/-- Column over packets on coordinates (time, meridian). -/
abbrev columnP (b : Tile (𝓡 × 𝓡)) := Column.pkt b Frame.et Frame.ez

end EmissionCurve
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
