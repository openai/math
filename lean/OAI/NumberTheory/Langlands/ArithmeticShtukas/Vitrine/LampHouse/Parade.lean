module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse.Play
public import OAI.NumberTheory.Langlands.Low.Dock.KnobLabel
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Dial
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Entering from a label
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse

open CategoryTheory.Langlands

open scoped Ac WindowOp
open LatticeModifications Low WireSys Place Amplifier

section morphism

variable {S T : Store} {J : ChartBook S} {E : ChartBook T}
  {N M R : Ac} [Tensor N] [Tensor M] [Tensor R]
  {K : PackOn J N} {L : PackOn E M} {ρ : S.Hom T}
  {p : J.Morphism E ρ} {G : TFun N M}

def out (t : K.Transport L p G) (F : TFun M R) :
    K.Transport (L.after F) p (G.seq F) where
  bat i := F.iso (t.bat i)
  join h := by
    change ((F.mul ..).hom ≫ₐ F.map _) ≫ₐ F.map _ =
      F.map _ ⊗ₐ F.map _ ≫ₐ ((F.mul ..).hom ≫ₐ F.map _) ≫ₐ F.map _
    rw [Mor.seq_assoc, ← F.map_seq, t.join, Mor.seq_assoc, raₐ% F.mul_nat]
    rw [← F.map_seq, ← F.map_seq]
  ren h := by
    change F.map _ ≫ₐ F.map _ = F.map _ ≫ₐ F.map _
    rw [← F.map_seq, t.ren, F.map_seq]

theorem adapter_out (t : K.Transport L p G) (F : TFun M R) (i) (X) :
    (adapter (out t F) i X).hom = (F.mul ..).hom ≫ₐ F.map (adapter t i X).hom := by
  change F.map _ ▷ₐ _ ≫ₐ (F.mul ..).hom ≫ₐ F.map _ = _
  rw [raₐ% F.mul_nat_right, ← F.map_seq]
  rfl

def reverse (t : K.Transport L p G) : K.op.Transport L.op p G.op where
  bat i := (t.bat i).symm.op
  join h := PackOn.back ((L.join _).trans (t.bat _))
    (((t.bat _).tensor (t.bat _)).trans ((G.mul ..).trans (G.iso (K.join h)))) (t.join h)
  ren h := PackOn.back ((L.ren _).trans (t.bat _)) ((t.bat _).trans (G.iso (K.ren h))) (t.ren h)

theorem adapter_reverse (t : K.Transport L p G) (i) (X : N) :
    (adapter (reverse t) i X.op).hom = (adapter t i X).inv.op := rfl

end morphism

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N] {a : Podium B}
  {D : Dock a.A a.R.F}
attribute [local instance] Podium.minusQ

variable (L : LampHouse D) (V : D.Burst)
variable {S : Store.{0}} {book : ChartBook S} {K : PackOn book B.N}
  {l : D.Label a.emb K}

/-- The burst exhibits the label. -/
structure Route (V : D.Burst) (l : D.Label a.emb K) where
  slot : book.Morphism V.D l.ρ
  move : K.Transport V.K slot a.emb
  pull {d} (hd : 0 < d) : (V.amp hd).IsPull move (l.amp hd)

variable (r : Route V l) (h : D.Fits a.R.door) (f : a.R.Full) (t : Issuer a) (d : Width)

def openPlate :
    ((a.R.door.sub d.property).sys.pull a.emb).op.Emb
      ((L.lens d).pull a.wire).sys :=
  let s := (Low.port a.R.F d.property).sys
  ((((L.lens d).sys.seqPullEmb a.emb.op _).comp ((L.rotate d).pull a.emb.op)).comp
    (s.pullOp a.emb)).comp (((a.R.door.sub d.property).incl.pull a.emb).op)

omit [GenericKit] in
theorem plate_open {X} (p : (a.R.door.sub d.property).sys.pred (a.emb X)) :
    L.openPlate d (X := X.op) p = p.val.op :=
  L.rotate_toOp d _

omit [GenericKit] in
include f in
theorem openPlate_surj : (L.openPlate d).Surjective := by
  intro X x
  let p : (a.R.door.sub d.property).sys.pred (a.emb X.unop) :=
    ⟨Sb.unop x,f _ _⟩
  exact ⟨p, (L.plate_open d p).trans (Sb.op_unop x)⟩

local notation "J" => a.A.op.armorInner.incl

omit [GenericKit] in
theorem plate_adapt (i) {X : B.N} (p : Sb (win d (a.R.F (a.emb (K.bat i ⊗ₒ X))))) :
    (L.lens d).sys.map (adapter (out (reverse r.move) J) i X.op).inv p.op =
      Sb.op ((Low.port a.R.F d.property).sys.map (adapter r.move i X).inv p) := by
  have e : (adapter (out (reverse r.move) J) i X.op).hom =
      (J).map (adapter r.move i X).inv.op :=
    (adapter_out ..).trans (Mor.aid_seq _)
  refine ((L.lens d).sys.toPP.map_inv _ _).trans ?_
  rw [e]
  erw [← L.rotate_toOp d p, ← L.rotate_toOp d ((Low.port a.R.F d.property).sys.map _ _),
    WireSys.toOp_map]
  exact ((L.rotate d).app_pre ..).symm

def inlet (r : Route V l) (h : D.Fits a.R.door) (f : a.R.Full) (t : Issuer a) (d : Width) :
    Inlet ((L.film V).glass d) (t.shine (l.knob h) d) where
  emb := L.openPlate d
  onto x := L.openPlate_surj f d x
  slot := r.slot
  changes := out (reverse r.move) J
  embeds {X} x := by
    let p : (a.R.door.sub d.property).sys.pred (a.emb X.unop) := x
    change a.A.turnCut d ((l.amp d.property).base p.val) = ((L.film V).amp d).base (L.openPlate d (X := X) p)
    erw [film_base, L.plate_open d (X := X.unop) p]
    exact (congrArg _ (l.base d.property p.val)).trans (L.bulb_op d p.val).symm

  closes i {X} x := by
    let p : (a.R.door.sub d.property).sys.pred (a.emb (K.bat i ⊗ₒ X.unop)) := x
    erw [L.plate_open d p, L.plate_adapt V r d i p.val]
    exact (congrArg _ ((r.pull d.property).close i p.val)).trans
      (L.closes V d _ _).symm

theorem reads_toOp {X} (p : t.sys.pred X) :
    (L.inlet V r h f t d).reads.sp (t.sys.toOp X p) =
      (genRed d (t.bullet.onto X p)).op :=
  L.plate_open d ((t.pass d.property).sp p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine.LampHouse
