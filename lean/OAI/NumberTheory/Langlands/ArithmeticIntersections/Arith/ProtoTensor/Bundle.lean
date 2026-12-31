module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeTensor
public import OAI.NumberTheory.Langlands.ProtoAdd.Bundle
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-!
# Tensor category of segments

Lift the structure of the generic tensor category through the faithful generic fiber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor

open CategoryTheory.Langlands

open scoped Ac

variable {g : Gen} (P : ProtoTensor g)

/-- Tensor on the segment category. Use as a local instance only in proofs with
fixed system: remember the category itself does *not* determine this structure. -/
@[instance_reducible]
def bundleTensor : Tensor P.env.B where
  tObj x y := P.env.obj (P.tens (P.env.sym x) (P.env.sym y))
  tMap f g := P.env.arrow (P.intg_tens (P.env.intg f) (P.env.intg g))
  tMap_aid x y := P.env.ext (tMap_aid x.1 y.1)
  tMap_seq f k g h := P.env.ext (tMap_seq f.val k.val g.val h.val)
  add_tMap f k g := P.env.ext (add_tMap f.val k.val g.val)
  tMap_add f k g := P.env.ext (tMap_add f.val k.val g.val)
  tAssoc x y z := P.env.iso (P.respects_tAssoc x.2 y.2 z.2)
  tAssoc_nat f g h := P.env.ext (tAssoc_nat f.val g.val h.val)
  tPentagon w x y z := P.env.ext (tPentagon w.1 x.1 y.1 z.1)
  tBraid x y := P.env.iso (P.respects_braid x.2 y.2)
  tBraid_nat f g := P.env.ext (tBraid_nat f.val g.val)
  tSymmetry x y := P.env.ext (tSymmetry x.1 y.1)
  tHexagon x y z := P.env.ext (tHexagon x.1 y.1 z.1)
  tUnit := P.env.obj P.one
  tLUnit x := P.env.iso (P.respects_lunit x.2)
  tRUnit x := P.env.iso (P.respects_runit x.2)
  tLUnit_nat f := P.env.ext (tLUnit_nat f.val)
  tRUnit_nat f := P.env.ext (tRUnit_nat f.val)
  tTriangle x y := P.env.ext (tTriangle x.1 y.1)

attribute [local instance] bundleTensor

/-- Strict monoidal generic fiber. -/
@[instance_reducible]
def fiberT : TFun P.env.B g.G where
  toAF := P.env.gen
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat _ _ := StrictTFun.mul_nat rfl
  assoc _ _ _ := StrictTFun.assoc rfl
  braid _ _ := StrictTFun.braid rfl
  lunit _ := StrictTFun.lunit rfl
  runit _ := StrictTFun.runit rfl

theorem weight_tensor (x y : P.env.B) :
    P.env.weight (x ⊗ₒ y) =
      g.rank (P.env.gen x) * P.env.weight y + P.env.weight x * g.rank (P.env.gen y) :=
  P.deg_tens x.2 y.2

variable {x y z : P.env.B} {i : Mor x y} {p : Mor y z}

theorem ses_wr (h : P.env.SES i p) (w : P.env.B) :
    P.env.SES (i ▷ₐ w) (p ▷ₐ w) := by
  have e := tRight_exact w.1 h.short
  exact ⟨⟨e.monic, P.strict_wr w.2 h.sm.strict⟩, ⟨e.epic, P.strict_wr w.2 h.se.strict⟩, e.exact⟩

theorem ses_wl (w : P.env.B) (h : P.env.SES i p) :
    P.env.SES (w ◁ₐ i) (w ◁ₐ p) := by
  have e := tLeft_exact w.1 h.short
  exact ⟨⟨e.monic, P.strict_wl w.2 h.sm.strict⟩, ⟨e.epic, P.strict_wl w.2 h.se.strict⟩, e.exact⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ProtoTensor
