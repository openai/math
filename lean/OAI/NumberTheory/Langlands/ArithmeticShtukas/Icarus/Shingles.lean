module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Horizon

/-!
# The roof moves in reindexings

Expose the roof as the kernel of a *mail*, by following
the stop with the section into the ambient page (the “shingle”).
Thus when this mail moves, the roof cut moves.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Icarus

open LatticeModifications Place Supply PIT
open scoped Ac

namespace Carrier

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
  {x : Costume E S} {a : S.Record} {H : Grade → K}
  (c : Carrier x a H) (u w : Atom K Grade)

abbrev tile : Mor (x.wire (chest H u w)) (x.wire (bin H u w)) :=
  c.stop u w ≫ₐ (c.slot _ _).σ

abbrev shingle : x.Msg (chest H u w) (bin H u w) := x.B.F.map (c.tile u w)

variable (v : x.View)

-- As in Pay.lean on obstruction kernels.
private theorem roof_raw :
    c.roof v u w = ((x.eye v).eval.map (c.stop u w)).ker := by
  rw [roof, ← c.floor_hi, stop, (x.eye v).eval.map_seq, Leg.map_stop, Mor.ker_seq]
  rfl

private theorem checktile : c.tile u w ≫ₐ (c.slot _ _).stop = c.stop u w := by
  rw [tile, stop, Mor.seq_assoc, Mor.seq_assoc, Leg.σ_stop]

theorem roof_shingle :
    c.roof v u w = ((x.eye v).map (c.shingle u w)).ker := by
  rw [roof_raw]
  change _ = ((x.eye v).eval.map (c.tile u w)).ker
  apply le_antisymm
  · rw [tile, (x.eye v).eval.map_seq (c.stop u w)]
    exact Mor.ker_le_seq ..
  rw [← checktile, (x.eye v).eval.map_seq (c.tile u w)]
  exact Mor.ker_le_seq ..

end Carrier

section

open Display Depths

variable [Wires.ExtensionKit.{0,0}] {B : Backdrop} [QLinear B.N]
variable (d : Podium B) (w : {x : ℝ // 0 < x}) {X Y : B.N.op}

theorem unwind_kernel (p : d.armor.B.Arr (d.wire X) (d.wire Y)) :
    RX.unwind d w (X := X) (((d.armor.eye w).map p).ker) =
      (d.A.op.W.coeff (X := d.emb.op X) (Y := d.emb.op Y) p w).unop.range := by
  let := d.minusQ
  refine (congrArg Sb.unop (d.A.op.armorCompare_sb w (X := d.emb.op X)
    (((d.armor.eye w).map p).ker))).trans ?_
  erw [(Aperture.exact d.A.op.C w).sub_ker, Sb.unop_ker]
  rfl

end

namespace Atlas

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (x : Atlas F B U V) {c d : Cabin} (r : d.Reindex c) (j : J)

variable {X Y : B.N.op}

private theorem kernel_wind (p : (x.actor c j).Msg X Y) :
    RX.unwind (x.t.here (x.host c j)) (x.weight j) (X := X)
      ((((x.actor c j).eye (x.weight j)).map p).ker) =
      (x.exposeMat c j p).unop.range :=
  unwind_kernel (x.t.here _) (x.weight j) (X := X) (Y := Y) p

theorem moves_ker {p q} (h : x.MovesMail r j (X := X) (Y := Y) p q) :
    x.MovesCut r j (X := X)
      ((((x.actor c j).eye (x.weight j)).map p).ker)
      ((((x.actor d j).eye (x.weight j)).map q).ker) := by
  erw [MovesCut, kernel_wind, kernel_wind]
  exact ((x.pull r j).sub_range _).trans (congrArg Mor.range h)

abbrev unmail (p : (x.actor c j).Msg X Y) :=
  (x.t.actor (x.band j) c).W.munop
    (U := (x.t.Demb (x.band j) c X.unop).op)
    (V := (x.t.Demb (x.band j) c Y.unop).op) p

/-- Strict move of a through-width mail in the cabin reindexing. -/
abbrev relay (p : (x.actor c j).Msg X Y) : (x.actor d j).Msg X Y :=
  (x.t.actor (x.band j) d).W.mop ((x.pull r j).mat
    (X := x.t.Demb (x.band j) c Y.unop)
    (Y := x.t.Demb (x.band j) c X.unop)
    (x.unmail j p))

theorem moves_relay (p : (x.actor c j).Msg X Y) :
    x.MovesMail r j p (x.relay r j p) :=
  (x.pull r j).arr_coeff
    (X := x.t.Demb (x.band j) c Y.unop)
    (Y := x.t.Demb (x.band j) c X.unop) (x.weight j)
    (x.unmail j p)

theorem moves_roof {n : x.Fleet} {i} {s : x.Store i} (o : Order n s)
    (a : o.Posts c j) (b : o.Posts d j)
    (h : x.relay r j (a.shingle o.u o.w) = b.shingle o.u o.w) :
    x.MovesCut r j (X := o.box) (Order.roofAt a) (Order.roofAt b) := by
  erw [Order.roofAt, Order.roofAt, Carrier.roof_shingle, Carrier.roof_shingle, ← h]
  exact x.moves_ker _ _ (x.moves_relay r j _)

end Atlas
end Icarus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
