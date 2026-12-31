module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Camera.Binder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mist.Permit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Adders

/-!
# The old exposure

A negative will specify an old packet family; it also gives
tickets relating it to a static packet pattern (depending
on old year). We get its air presentation to transport
by the `Foil` method.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
open scoped Ac
open Filter LatticeModifications Icarus Atlas Depot Supply

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet}
variable {T : I → Tray}
variable {P Q : I → Pattern B.N.op} {u t : I → Bead B.N.op}


abbrev Ground (x : Atlas F B U V) :=
  Coat.Air U (fun i => (x.source i).H)

abbrev sunrise (o : Ground x) : Mist.Beacon B.N.op U :=
  ⟨x.source,o⟩

abbrev rolls (x : Atlas F B U V) (T : I → Tray) (P : I → Pattern B.N.op) :
    Mist.Straws I B.N.op :=
  fun i => pocket x.g.costumer (T i) (P i)

structure Negative (x : Atlas F B U V) (P : I → Pattern B.N.op) where
  y (i : I) : Ticket (x.old.actor i) (P i)
  batch (i : I) : Pattern (x.old.actor i).B.N
  matchPkt : ∀ᶠ i in U.f, batch i = (y i).pkt

variable (o : Ground x) (z : Depot k n T) {i : I}

abbrev awake (h : z.good i) : Origin x i (T i) where
  jacket := (z.fuel i h).coat
  pen := Yard.whiteInk _
  still := ⟨fun _ => trivial, fun _ _ => ⟨trivial,trivial⟩, ⟨trivial,trivial⟩⟩
  store := {
    sum _ := biproData
    incl _ _ _ := trivial
    proj _ _ _ := trivial
  }

theorem awake_signed (h : z.good i) (f : Sale x u t) :
    (awake z h).Sign (selfie (awake z h))
      (returnSlip f (awake z h)) (z.crest f i) :=
  z.sign f _ h rfl ⟨trivial,trivial,ParcelNote.echo_hood ..⟩

abbrev spool (x : Atlas F B U V) (T : I → Tray) (P : I → Pattern B.N.op) (i) :=
  (x.source i).see (rolls x T P i)

namespace Negative
variable (p : Negative x P) (q : Negative x Q)

abbrev payload (i) :=
  Camera.seatRoom _ (x.old.recs i) (x.old.view i) (p.batch i)

abbrev payloadEra : (sunrise o).world :=
  Bulk.obj o p.payload

abbrev agrees (i) := p.batch i = (p.y i).pkt

abbrev bind (h : z.good i) (e : p.agrees i) :
    Sq (spool x T P i) (p.payload i) :=
  (awake z h).binder _ (p.y i) e

open Classical in
def raw (i) : Sb (bip (spool x T P i) (p.payload i)) :=
  if h : z.good i ∧ p.agrees i then (p.bind z h.1 h.2).rel else ⊥

theorem raw_eq (h : z.good i) (e : p.agrees i) :
    p.raw z i = (p.bind z h e).rel :=
  by unfold raw; rw [dite_eq_left ⟨h,e⟩]

abbrev expose : Mist.Print (sunrise o).plan
    ((sunrise o).send (rolls x T P)) (p.payloadEra o) where
  raw := p.raw z
  ae := by
    filter_upwards [z.ae,p.matchPkt] with i h e
    exact ⟨_,p.raw_eq z h e⟩

theorem exposed_rim (b : Bool) :
    ∀ᶠ i in U.f, ∃ w : Sq (spool x T P i) (p.payload i),
      (p.expose o z).raw i = w.rel ∧ hem w b = (z.paints i).cut (P i) b := by
  filter_upwards [z.ae,p.matchPkt] with i h e
  refine ⟨_,p.raw_eq z h e,?_⟩
  exact ((awake z h).binder_hem _ (p.y i) e (z.tint _ h rfl) b :)

abbrev Job :=
  ∀ i, Mor (p.payload i) (q.payload i)

abbrev wage (a : Job p q) :=
  (sunrise o).plan.map (p.payloadEra o) (q.payloadEra o) a

abbrev Accepts (i : I) (a : Mor (p.payload i) (q.payload i))
    (g : Mor (spool x T P i) (spool x T Q i)) :=
  ∀ (h : z.good i) e d, (p.bind z h e).Square (q.bind z h d) g a

abbrev Spool (x : Atlas F B U V) (T : I → Tray) (P Q : I → Pattern B.N.op) :=
  ∀ i, Mor (spool x T P i) (spool x T Q i)

theorem square (g : Spool x T P Q) (a : Job p q)
    (s : ∀ᶠ i in U.f, Accepts z p q i (a i) (g i)) :
    (p.expose o z).sq.Square (q.expose o z).sq
      (Mist.event (sunrise o) g) (wage o p q a) := by
  refine Mist.Print.square _ _ _ _ ?_
  filter_upwards [z.ae,p.matchPkt,q.matchPkt,s] with i h e d t
  exact ⟨_,_,p.raw_eq z h e,q.raw_eq z h d,t h e d⟩

end Negative
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Iodine
