module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Cue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Live
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner.Advance

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

open ArithmeticIntersections Arith

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]

abbrev mirrorN (R : Arith) [R.NeutralTensor] :=
  R.nSub.restrictT R.ratClass.inclT

@[instance_reducible]
def mirrorGen : TI ((mirrorN R).seq R.ratClass.genT) R.nGenT where
  app _ := .refl _
  natural f := by change R.nGen.map f ≫ₐ aid _ = aid _ ≫ₐ R.nGen.map f; simp
  mul X Y := by
    let x := R.nGen X
    let y := R.nGen Y
    change ((aid (x ⊗ₒ y)) ≫ₐ aid _) ≫ₐ aid _ = (aid x ⊗ₐ aid y) ≫ₐ aid _
    simp
  unit := by change (aid (tUnit R.G) ≫ₐ aid _) ≫ₐ aid _ = aid _; simp

@[instance_reducible]
def mirrorMove {d : Map R S} (h : d.Strong) :
    TI (h.neutral.seq (mirrorN S)) ((mirrorN R).seq d.ratT) where
  app X := d.bundleRatTI.app (R.nIncl X)
  natural f := d.bundleRatTI.natural (R.nIncl.map f)
  mul X Y := d.bundleRatTI.mul (R.nIncl X) (R.nIncl Y)
  unit := d.bundleRatTI.unit

@[instance_reducible]
def mirrorView : TI (R.nObjT.seq R.toRatT) (mirrorN R) where
  app X := (R.ofN X).toRatIso
  natural {X Y} f := Bundle.toRatIso_natural (A := R.ofN X) (B := R.ofN Y) f
  mul X Y := by
    apply rat_faithful
    let x := R.ofN X
    let y := R.ofN Y
    let i := R.ηT.mul x.obj y.obj
    change (i.hom ≫ₐ R.η.map (aid _)) ≫ₐ i.inv ≫ₐ x.iso.hom ⊗ₐ y.iso.hom =
      (x.iso.hom ⊗ₐ y.iso.hom) ≫ₐ aid _
    simp
  unit := by
    apply rat_faithful
    change (R.ηT.unit.hom ≫ₐ R.η.map (aid _)) ≫ₐ R.ηT.unit.inv = aid _
    simp

namespace Corner

variable {N M : Ac.{0}} [Tensor N] [Tensor M] {m : TFun N M}
  {d : Map R S} (c : Corner R m) (h : d.Strong) {U V : N}

abbrev mirror : TFun N R.RatCat := c.wire.seq (mirrorN _)

@[instance_reducible] def glass : WireSquare c.mirror c.wireGen :=
  ⟨_,(mirrorGen.pre c.wire).copyEnds (TFun.seq_assoc ..).symm rfl, R.rat_scales⟩

theorem glass_iso (U) : c.glass.iso.app U = .refl _ := rfl

@[instance_reducible] def move : Arm c.mirror (c.advance h).mirror :=
  ⟨_,(((mirrorMove h).pre c.wire).copyEnds
    (TFun.seq_assoc ..).symm (TFun.seq_assoc ..).symm).symm⟩

@[instance_reducible] def view : Arm c.mirror c.rat :=
  (WireSquare.byIso (((mirrorView.pre c.wire).copyEnds
    (TFun.seq_assoc ..).symm rfl).symm)).arm

theorem move_cast (f : Mor (c.mirror U) (c.mirror V)) :
    (c.move h).cast f = d.ratT.map f := by
  change aid _ ≫ₐ d.ratT.map f ≫ₐ aid _ = _
  simp

theorem view_code {g : Mor (m U) (m V)} {f : Mor (c.mirror U) (c.mirror V)}
    (e : R.ratClass.gen.map f = c.gen g) :
    R.ratClass.gen.map (c.view.cast f) = c.code g := by
  rw [code, ←e]; rfl

abbrev shine : Arm c.mirror (c.advance h).rat :=
  (c.move h).seq (c.advance h).view

theorem shine_code {g : Mor (m U) (m V)} {f : Mor (c.mirror U) (c.mirror V)}
    (e : R.ratClass.gen.map f = c.gen g) :
    S.ratClass.gen.map ((c.shine h).cast f) = (c.advance h).code g := by
  rw [shine,Arm.seq_cast]
  apply view_code
  rw [advance_gen,←e,move_cast]; rfl

end Corner
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
