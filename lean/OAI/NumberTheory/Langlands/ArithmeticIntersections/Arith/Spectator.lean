module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.WireSys.Spectate
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete

/-!
# Arithmetic wiring with a spectator

Prepend a neutral spectator of rank one; a wire `A` collects predicates
on `H ⊗ A`. They have cylinder operations as usual, but rectangles can
have distorted rank owing to the shared `H`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

/-- A shared neutral spectator of rank one. -/
structure Spectator (R : Arith) where
  obj : R.Bundle
  rank : obj.rank = 1
  neutral : obj.Neutral

namespace Spectator

variable {C : Ac.{0}} [Tensor C] {R : Arith}
variable (H : Spectator R) (F : TFun C R.B)

theorem mass : R.wireSys.mass H.obj.gen = 1 :=
  (WireSys.mass_ofCategory ..).trans H.rank

/-- Wires with this spectator. -/
abbrev wire : WireSys C :=
  (R.wireSys.spectate _ H.mass).pull (F.seq R.genT)

/-- Broadcast cuts (left cylinder). -/
def broadcast : (R.wireOver F).Emb (H.wire F) :=
  (R.wireSys.spectateEmb _ H.mass).pull _

theorem broadcast_app {A} (p : (R.wireOver F).pred A) :
    H.broadcast F p = R.wireSys.ten.lcyl H.obj.gen p := rfl

theorem mass_wire (A : C) :
    (H.wire F).mass A = Bundle.rank (F A) :=
  ((H.broadcast F).mass_eq _).symm.trans (WireSys.mass_ofCategory ..)

variable {X Y : C}

theorem wire_map (f : Mor X Y) (p : (H.wire F).pred X) :
    (H.wire F).map f p = R.wireSys.map (H.obj.gen ◁ₐ R.gen.map (F.map f)) p := rfl

theorem wire_pre (f : Mor X Y) (p : (H.wire F).pred Y) :
    (H.wire F).pre f p = R.wireSys.pre (H.obj.gen ◁ₐ R.gen.map (F.map f)) p := rfl

private theorem seq_gen_mul (X Y : C) :
    ((F.seq R.genT).mul X Y).hom = R.gen.map (F.mul X Y).hom :=
  Mor.aid_seq _

theorem wire_cyl (Y : C) (p : (H.wire F).pred X) :
    (H.wire F).ten.cyl Y p =
      R.wireSys.map (H.obj.gen ◁ₐ R.gen.map (F.mul X Y).hom)
        (R.wireSys.ten.cyl12 (R.gen (F Y)) p) := by
  rw [← seq_gen_mul]
  rfl

theorem wire_lcyl (X : C) (p : (H.wire F).pred Y) :
    (H.wire F).ten.lcyl X p =
      R.wireSys.map (H.obj.gen ◁ₐ R.gen.map (F.mul X Y).hom)
        (R.wireSys.ten.cyl13 (R.gen (F X)) p) := by
  rw [← seq_gen_mul]
  exact (R.wireSys.spectate _ H.mass).pull_lcyl (F.seq R.genT) X p

end Spectator
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
