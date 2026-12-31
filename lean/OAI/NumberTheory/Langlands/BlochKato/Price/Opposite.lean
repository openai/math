module

public import OAI.NumberTheory.Langlands.BlochKato.Price.VenueBasic
public import OAI.NumberTheory.Langlands.TensorOp

/-! # Opposites -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac NNReal
variable {O : Type} [CommRing O]

@[instance_reducible]
def Venue.op (C : Venue O) : Venue O where
  ac := C.ac.op
  scale a f := (C.scale a f.unop).op
  scale_add a f g := congrArg Mor.op (C.scale_add a f.unop g.unop)
  add_scale a b f := congrArg Mor.op (C.add_scale a b f.unop)
  mul_scale a b f := congrArg Mor.op (C.mul_scale a b f.unop)
  one_scale f := congrArg Mor.op (C.one_scale f.unop)
  scale_seq a f g := congrArg Mor.op (C.seq_scale a g.unop f.unop)
  seq_scale a f g := congrArg Mor.op (C.scale_seq a g.unop f.unop)
  scale_tMap a f g := congrArg Mor.op (C.scale_tMap a f.unop g.unop)
  tMap_scale a f g := congrArg Mor.op (C.tMap_scale a f.unop g.unop)


theorem Venue.op_op (C : Venue O) : C.op.op = C := rfl

theorem VLinear.op {C D : Venue O} {F : TFun C D} (h : VLinear F) :
    VLinear (C := C.op) (D := D.op) F.op :=
  fun _ _ a f => h a (Mor.unop f)

def Rank.op {C : Ac} [Tensor C] (r : Rank C) : Rank C.op where
  val f := r.val f.unop
  zero _ _ := r.zero ..
  seq_left f g := r.seq_right g.unop f.unop
  seq_right f g := r.seq_left g.unop f.unop
  unit := r.unit
  mul f g := r.mul f.unop g.unop
  block f g := by
    rw [← r.block]
    apply congrArg (fun h => r.val h)
    exact congrArg₂ (· + ·)
      (Mor.seq_assoc bip.fst f.unop bip.inl).symm
      (Mor.seq_assoc bip.snd g.unop bip.inr).symm

theorem Rank.op_op {C : Ac} [Tensor C] (r : Rank C) :
    r.op.op = r := rfl

end OAI.NumberTheory.Langlands.BlochKato.Price
