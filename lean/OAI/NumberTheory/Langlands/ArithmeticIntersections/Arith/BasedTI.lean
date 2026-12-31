module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.FunctorStrict
public import OAI.NumberTheory.Langlands.TransformationBasic
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Based comparisons on generic and coherent wires

`m.cAI`, `m.gAI` for a `BasedAddMap`; `m.cTI`, `m.gTI` for a `BasedTMap`. Also
constructors for based maps from AI/TI on coherent wires.

The components are exactly `m.ciso`, `m.giso`. For cTI this is essentially
a change of packaging (bundle arrows *are* arrows on underlying objects);
for gTI we need the compatibility with generic fiber.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R S : Arith}

theorem AddMap.bundleAF_gen (m : AddMap R S) :
    m.bundleAF.seq S.gen = R.gen.seq m.g :=
  AF.hext (fun _ => rfl) fun {X Y} f => heq_of_eq (m.bundle_map X Y f)

namespace TMap

variable (m : TMap R S)

theorem bundleT_obj :
    m.bundleT.seq S.objT = R.objT.seq m.cT := by
  refine TFun.hext (fun _ => rfl) (fun _ => .rfl)
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · let f := (m.tc.mul (R.obj X) (R.obj Y)).hom
    change aid _ ≫ₐ f = f ≫ₐ m.c.map (aid _)
    simp
  · change aid _ ≫ₐ m.tc.unit.hom = m.tc.unit.hom ≫ₐ m.c.map (aid _)
    simp

theorem bundleT_gen :
    m.bundleT.seq S.genT = R.genT.seq m.gT := by
  refine TFun.hext (fun _ => rfl)
    (fun {X Y} f => heq_of_eq (m.bundle_map X Y f))
    (fun X Y => heq_of_eq (IsoA.ext ?_)) (heq_of_eq (IsoA.ext ?_))
  · change aid _ ≫ₐ _ = (m.tg.mul (R.gen X) (R.gen Y)).hom ≫ₐ m.g.map (aid _)
    rw [Mor.aid_seq, AF.map_aid, Mor.seq_aid]
    exact m.mul_hom X Y
  · change aid _ ≫ₐ _ = m.tg.unit.hom ≫ₐ m.g.map (aid _)
    rw [Mor.aid_seq, AF.map_aid, Mor.seq_aid]
    exact m.unit_hom

end TMap

section

variable {F : AF C R.B} {F' : AF C S.B}

namespace BasedAddMap

variable (m : BasedAddMap F F')

/-- Natural comparison with components `m.ciso`. -/
def cAI : AI ((F.seq R.obj).seq m.c) (F'.seq S.obj) :=
  m.iso.post S.obj

/-- Natural comparison with components `m.giso`. -/
def gAI : AI ((F.seq R.gen).seq m.g) (F'.seq S.gen) :=
  (m.iso.post S.gen).copyEnds (show F.seq _ = F.seq _ from
    congrArg F.seq m.bundleAF_gen) rfl

@[simp] theorem cAI_app (X : C) : m.cAI.app X = m.ciso X := rfl

@[simp] theorem gAI_app (X : C) : m.gAI.app X = m.giso X := rfl

end BasedAddMap

/-- Constructor from comparison on coherent side. -/
@[instance_reducible]
def AddMap.basedC (m : AddMap R S)
    (i : AI ((F.seq R.obj).seq m.c) (F'.seq S.obj)) :
    BasedAddMap F F' where
  toAddMap := m
  iso := {
    app X := isoObj (i.app X)
    natural f := i.natural f
  }

end

variable [Tensor C]
variable {F : TFun C R.B} {F' : TFun C S.B}

namespace BasedTMap

variable (m : BasedTMap F F')

/-- Tensor comparison with components `m.ciso`. -/
def cTI : TI ((F.seq R.objT).seq m.cT) (F'.seq S.objT) :=
  (m.tiso.post S.objT).copyEnds
    (by rw [TFun.seq_assoc, TFun.seq_assoc, TMap.bundleT_obj]) rfl

/-- Tensor comparison with components `m.giso`. -/
def gTI : TI ((F.seq R.genT).seq m.gT) (F'.seq S.genT) :=
  (m.tiso.post S.genT).copyEnds
    (by rw [TFun.seq_assoc, TFun.seq_assoc, TMap.bundleT_gen]) rfl

@[simp] theorem cTI_toAI : m.cTI.toAI = m.cAI := rfl

@[simp] theorem gTI_toAI : m.gTI.toAI = m.gAI := rfl

end BasedTMap

/-- Forgetful to coherent objects reflects tensor comparisons. -/
@[instance_reducible]
def reflectObjTI {A B : TFun C R.B}
    (i : TI (A.seq R.objT) (B.seq R.objT)) : TI A B where
  app X := isoObj (i.app X)
  natural f := i.natural f
  mul X Y := by
    have h := i.mul X Y
    change (aid _ ≫ₐ _) ≫ₐ _ = _ ≫ₐ aid _ ≫ₐ _ at h
    rw [Mor.aid_seq, Mor.aid_seq] at h
    exact h
  unit := by
    have h := i.unit
    change (aid _ ≫ₐ _) ≫ₐ _ = aid _ ≫ₐ _ at h
    rw [Mor.aid_seq, Mor.aid_seq] at h
    exact h

/-- Constructor from tensor comparison on coherent side. -/
@[instance_reducible]
def TMap.basedC (m : TMap R S)
    (i : TI ((F.seq R.objT).seq m.cT) (F'.seq S.objT)) :
    BasedTMap F F' :=
  m.based (reflectObjTI (i.copyEnds
    (by rw [TFun.seq_assoc, TFun.seq_assoc, m.bundleT_obj]) rfl))

/-- Constructor from tensor comparison on coherent side. -/
@[instance_reducible]
def Map.basedC (m : Map R S)
    (i : TI ((F.seq R.objT).seq m.cT) (F'.seq S.objT)) :
    BasedMap F F' where
  toBasedTMap := m.toTMap.basedC i
  rank_eq := m.rank_eq
  deg_eq := m.deg_eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
