module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast
public import OAI.NumberTheory.Langlands.RXReflect
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
# The ether test

Here we consider readings at slot or point,
with an associated film (reading inked letters).
This gives a cut system and wash on cuts, too.
`assay_wash` shows this agreement:
we can wash through the cut system (glass)
used for angle comparisons, and thus have such
comparisons available for the film.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Cloud

open scoped Ac
open LatticeModifications

variable [Wires.ExtensionKit.{0,0}]
variable (A : Cloud)

theorem spread_eq [QLinear A.C] (w : {x : ℝ // 0 < x}) {X : A.N} (x) :
    A.spread w X x = (A.armorCompare w).sb (X := X) x :=
  (A.armorCompare_sb w x).symm

theorem spread_turnCut [A.Central] [Abel A.C.op] [QLinear A.op.C]
    (w : {x : ℝ // 0 < x}) {X} (x : Sb (A.W.eval w X)) :
    A.op.spread w X.op (A.turnCut w x) = x.op := by
  erw [spread_eq]
  exact A.armorCompare_turnCut w x

end OAI.NumberTheory.Langlands.Cloud

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} {p : Nat.Primes} [QLinear B.N]
variable {m : Actual B p} {t : Timbral m} (v : t.Valid)

namespace Timbral.Probe

variable {v} {a : Band (chart p)} {c : Cabin} {L : Lens}
variable (s : t.Probe v a c L) (w : Height)

local notation "D" => t.root a c

/-- The backdrop wire as evaluated by the probe. -/
abbrev test : AF B.N.op (L.heart w).C :=
  ((D).emb.op.toAF.seq s.F).seq (L.A.W.aperture w)

theorem map_test {X Y} (f : Mor X Y) :
    (s.test w).map f = (s.film w).sp ((D).armor.B.F.map ((D).wire.map f)) := by
  symm
  refine spot_eq (f := (D).armor.B.F.map ((D).wire.map f)) s.readout ?_
  exact s.readout.rel_map w ((D).emb.op.map f)

end Timbral.Probe

namespace RX

open Timbral

section

variable (m) (c : Cabin) (w : Height)

abbrev cabinCloud := c.V.brew fun _ => m.A
abbrev cabinEmb : TFun B.N (cabinCloud m c).N :=
  m.emb.seq (c.V.bconst m.A)

abbrev epArmor := letI := cabin_minusQ m c; (epLens m c).A.armor
abbrev epWire : TFun B.N.op (epArmor m c).B.N :=
  letI := cabin_minusQ m c
  (cabinEmb m c).op.seq (epLens m c).A.armorInner.incl

abbrev epFrame : AF B.N.op ((epLens m c).heart w).C :=
  (epWire m c).toAF.seq ((epArmor m c).eye w).eval

abbrev epVessel : Porthole (epFrame m c w) :=
  ((epArmor m c).port w).pull (epWire m c)

end

variable (n : Mark p) (c : Cabin) (b : Arm t.slots n.a c.V)

@[instance_reducible]
def vial : Lens :=
  match b with
  | .ep _ => epLens m c
  | .slot _ => t.slotLens c

@[instance_reducible]
def scent : t.Probe v n.a c (vial n c b) :=
  match b with
  | .ep z => t.epProbe v n.a c z
  | .slot s => t.nativeProbe v n.a c s

abbrev check := (scent v n c b).test n.w

@[instance_reducible]
def vessel : Porthole (check v n c b) :=
  match b with
  | .ep _ => epVessel m c n.w
  | .slot s =>
    letI : QLinear (t.poolRaw c).op.C := (t.slotLens c).qLinear
    (s.bank n.w).pull (cabinEmb m c).op

def assay : (glass t n c b).Emb (vessel v n c b).sys :=
  match b with
  | .ep _ =>
    letI := cabin_minusQ m c
    (cabinCloud m c).armorTurn n.w (cabinEmb m c)
  | .slot s =>
    letI : QLinear (t.poolRaw c).op.C := (t.slotLens c).qLinear
    ((s.flip n.w).pull (cabinEmb m c).op).comp
      ((Rig.slotPort s n.w.property).sys.pullOp (cabinEmb m c))

lemma vessel_W :
    (vessel v n c b).W = (scent v n c b).readout.scale := by
  cases b with
  | ep z =>
    exact ((epArmor m c).w n.w).trans (t.epProbe_scale v n.a c z).symm
  | slot s =>
    let : QLinear (t.poolRaw c).op.C := (t.slotLens c).qLinear
    exact (s.bank_W n.w).trans (((v.valid n.a).holds c.V).slot_scale s).symm

omit [Serre.Available] [Brew] [Blend] [GenericKit] in
private lemma wash_turn (d : Podium B) {A : Cloud}
    [A.Central] [Abel A.C.op] [QLinear A.op.C]
    {F : AF d.A.N A.N} (s : d.A.Spree A F) (h : s.Scalar)
    (w : Height) {X : B.N} (x : (shields d w).pred X.op) :
    A.turnCut w (s.sp (X := d.emb X) (unwind d w x)) =
      (s.op h).tintWash w (d.emb X).op x := by
  let := d.minusQ
  apply (A.op.spread w (F (d.emb X)).op).injective
  rw [spread_turnCut]
  erw [Spree.spread_tintWash, spread_eq]
  rfl

theorem assay_wash {X} (x : (shields (t.root n.a c) n.w).pred X) :
    assay v n c b ((wash v n c b).sp x) =
      (vessel v n c b).tag (((scent v n c b).film n.w).wash _ x) := by
  erw [wash_eq v n c b (X := X.unop)]
  cases b with
  | ep z =>
    let := cabin_minusQ m c
    exact wash_turn (t.root n.a c) (A := cabinCloud m c)
      (((t.slide n.a).rig c.V).ep z) (((v.valid n.a).holds c.V).ep_scalar z)
      n.w (X := X.unop) x
  | slot s =>
    let : QLinear (t.poolRaw c).op.C := (t.slotLens c).qLinear
    exact wash_turn (t.root n.a c) (A := t.poolRaw c)
      (((t.slide n.a).rig c.V).slot s) (((v.valid n.a).holds c.V).slot_scalar s)
      n.w (X := X.unop) x

/-- The constant predicate at a Cabin, in EP-year (armor) coordinates. -/
def ghost (m : Actual B p) (c : Cabin) (w : Height) {X}
    (x : (shields m.toPodium w).pred X) :
    (epVessel m c w).sys.pred X :=
  letI := cabin_minusQ m c
  (cabinCloud m c).turnCut w
    (c.V.bsub (fun _ => m.A) w (c.V.bconst m.A (m.emb X.unop))
      (fun _ => unwind _ _ x))

theorem assay_steam (z : n.a.Ends c.J) {X} (x : (shields m.toPodium n.w).pred X) :
    assay v n c (.ep z) (steam v n c (.ep z) x) =
      ghost m c n.w x := by
  erw [steam_ep v n c z (X := X.unop)]
  rfl

end RX
end OAI.NumberTheory.Langlands.ArithmeticShtukas
