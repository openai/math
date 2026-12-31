module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cargo
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Focus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Tint

/-!
# Annual seller requirement (angle PG, or projector-generator)

The seller receives a supported entry in the old active gear.
In each new D-station year he issues an ambient message: a peg for the source,
and a new entry (presented with its ambient lift). It is integral, dye-admitted and
bank-supported. Over this old year,
after any permitted arm reading, its graph cut is exactly the wake of the old graph
cut (which includes an ambient lift for the old entry). There is also an invariance
under reindexing the cabin.

The desired statement in this file is `Horizon`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply PIT Carrier

namespace Atlas

variable (x : Atlas F B U V)

abbrev now (i : I) := x.old.view i
abbrev focus (i : I) := row x.b i

abbrev aim {i e} {c} {a : x.Arms c} (θ : x.Wake i e a) :=
  Focus.aim θ (x.focus i)

/-- Carrier in the old year and a family of carriers with the same ambient spaces. -/
structure Span (n : x.Fleet) (i : I) (H : PIT.Grade → B.N.op) (c : Cabin) where
  src : Carrier (x.old.actor i) (x.old.recs i) H
  tgt (j : J) : Carrier (x.actor c (x.focus i j)) (n c (x.focus i j)) H

variable {x} {n : x.Fleet} {k : x.Voyages} {i : I} {s : x.Store i}
variable {H : PIT.Grade → B.N.op} {c : Cabin}

def Span.Meet (b : x.Span n i H c) {e} {a : x.Arms c} (θ : x.Wake i e a) :=
  b.src.Meets (x.now i) b.tgt (fun j => x.weight (x.focus i j))
    (x.aim θ) (fun j => x.wash e a (x.focus i j))

structure Order (n : x.Fleet) (s : x.Store i) where
  H : PIT.Grade → B.N.op
  src : Carrier (x.old.actor i) (x.old.recs i) H
  u : Atom B.N.op PIT.Grade
  w : Atom B.N.op PIT.Grade
  f : (x.old.actor i).entry (x.old.recs i) u w

abbrev dye (x : Atlas F B U V) (c) (j) :=
  x.t.medium x.valid (x.band j) c (x.weight j)

namespace Order

variable (o : Order n s)

abbrev box := chest o.H o.u o.w

abbrev Posts (c) (j) := Carrier (x.actor c j) (n c j) o.H

abbrev Mail (c) (j) := Carrier.Pair (x.actor c j) o.H o.u o.w

abbrev Line (c : Cabin) := (j : J) → o.Posts c (x.focus i j)

abbrev span (b : o.Line c) : x.Span n i o.H c := ⟨o.src,b⟩

/-- Range in the reading: project the specialization of the graph (NOT
specialize the range). -/
abbrev report (e : Bool) (a : x.Arms c) (j) (p : o.Mail c j) :
    (x.glass e a j).pred o.box :=
  (x.glass e a j).map bip.snd
    ((x.wash e a j).sp ((x.actor c j).range (x.weight j)
      ((x.actor c j).pair (aid _) p)))

/-- Transported flag of sent replies. -/
def Anchor {e} {a : x.Arms c} (θ : x.Wake i e a)
    (p : ∀ j, o.Mail c (x.focus i j)) : Prop :=
  (x.aim θ).rel (o.src.flag (x.now i) o.f) (fun j =>
    o.report e a _ (p j))

variable {o}

abbrev roofAt {j} (d : o.Posts c j) : (x.active c j).pred o.box :=
  Carrier.roof (x := x.actor c j) (x.weight j) d o.u o.w

structure Ready {j} (d : o.Posts c j) (p : o.Mail c j) : Prop where
  backed : d.Backed p
  ok : (x.dye c j).ok p
  money : bank (x.actor c j) p

end Order

section Move

variable (x) {c d : Cabin} (r : d.Reindex c) (j : J)

abbrev pull := (x.t.slide (x.band j)).incl r

def MovesCut {X : B.N.op} (p : (x.active c j).pred X) (q : (x.active d j).pred X) : Prop :=
  (x.pull r j).sub (X := x.t.Demb (x.band j) c X.unop)
      (RX.unwind (x.t.here (x.host c j)) (x.weight j) p) =
    RX.unwind (x.t.here (x.host d j)) (x.weight j) q

abbrev exposeMat (c) (j) {X Y} (p : (x.actor c j).Msg X Y) :=
  (x.t.actor (x.band j) c).op.W.coeff
    (X := (x.t.Demb (x.band j) c X.unop).op) (Y := (x.t.Demb (x.band j) c Y.unop).op)
    p (x.weight j)

def MovesMail {X Y} (p : (x.actor c j).Msg X Y) (q : (x.actor d j).Msg X Y) : Prop :=
  (x.pull r j).arr (X := x.t.Demb (x.band j) c Y.unop)
    (Y := x.t.Demb (x.band j) c X.unop) (c := (x.weight j).val) (d := (x.weight j).val) (x.exposeMat c j p).unop =
    (x.exposeMat d j q).unop

end Move

namespace Order

variable (k) (o : Order n s)

/--
Annual PG seller. The criterion `wins` is invariant under reindexing the cabin.
The anchoring applies when whole focused rows satisfy this criterion;
only the criterion matters for anchoring, not the original issue of the mail.
-/
structure Seller where
  wins {c : Cabin} {j} : o.Posts c j → o.Mail c j → Prop
  deliver (c : Cabin) (j) (d : o.Posts c j) :
    ∃ p, wins d p ∧ Ready d p
  move {c c' : Cabin} {j} (r : c'.Reindex c)
      {d : o.Posts c j} {d' : o.Posts c' j} {p : o.Mail c j} {p' : o.Mail c' j} :
    x.MovesCut (c := c) (d := c') r j (X := o.box)
      (roofAt d) (roofAt d') →
    x.MovesMail r j p p' → wins d p → wins d' p'
  anchors {c : Cabin} (b : o.Line c) (p : ∀ j, o.Mail c (x.focus i j)) :
    (∀ {e} {a : x.Arms c} {θ : x.Wake i e a}, Tracks k s θ → (o.span b).Meet θ) →
    (∀ᶠ j in (x.b.over i).f, wins (b j) (p j)) →
    ∀ {e} {a : x.Arms c} {θ : x.Wake i e a},
      x.green i e a → Tracks k s θ → o.Anchor θ p

end Order

structure Ports (x : Atlas F B U V) : Prop where
  staffed (c j) : (x.actor c j).Staffed
  sep (j) : Separable (x.band j) x.t.pod

end Atlas

open Atlas

class Horizon : Prop where
  sell {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
      {I J : Type} {U : UFrame I} {V : UFrame J} {x : Atlas F B U V}
      {k : x.Voyages} {n : x.Fleet} {i : I} {s : x.Store i}
      (o : Order n s) :
    x.Ports → Atlas.Open k n s → bank (x.old.actor i) o.f.arr →
      Nonempty (Order.Seller k o)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
