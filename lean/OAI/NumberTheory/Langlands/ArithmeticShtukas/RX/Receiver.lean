module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Mark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Menu
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Desk

/-!
A receiver kit and the painted lifts and sensors of its annual menus,
over the fixed wires of the backdrop.

* `Hatch`: positive generic (full-film) gate in each cabin.
* `Receiver`: certified hardware, works for any gates.
* `Receiver.paint`: lift to the D live window at the mark.
* `Receiver.menu`: menu testifies to the lifts. For each year one plate
  of raw D lifts per cabin; administered probes also see endpoints
  and slots.

The active cuts here are on the opposite side of the raw cloud.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
open scoped Ac
open LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}

variable {a : Band (chart p)} {C : Cabin}

abbrev port (t : Timbral d) (a : Band (chart p)) (C : Cabin) :=
  Wing (t.scene a C).act (t.Demb a C)

/-- One band's hatches on `G`. -/
abbrev Hatch (t : Timbral d) (G : WireSys B.N) (a : Band (chart p)) :=
  ∀ C, G.Spec (port t a C)

structure Receiver (t : Timbral d) (M : PackOn J B.N) where
  valid : t.Valid
  full : d.R.Full
  knob : d.R.door.Knob d.emb M
  firm : knob.Firm

abbrev house (t : Timbral d) (n : Mark p) (C : Cabin) :=
  (Day (t.Demb n.a C) n.w.property).op

abbrev land (d : Place.Actual B p) (n : Mark p) :=
  (Day d.emb n.w.property).op

namespace Receiver

variable (r : Receiver t M) (g : Console M.op G.op A)

def cabinKnob (a : Band (chart p)) (C : Cabin) :
    (t.scene a C).act.door.Knob (t.Demb a C) M :=
  (t.scene a C).knob ((r.valid.valid a).holds _) r.full r.firm

variable (n : Mark p) (f : Hatch t G n.a)

abbrev table := desk r.firm n.w.property

/-- Lift a cut from the full receiver source onto live D, at the width
and cabin of the test. -/
def paint (C : Cabin) : A.sys.Spec (house t n C) :=
  answerSpec (r.cabinKnob n.a C) g (f C) n.w.property

/-- Any arm, not necessarily allowed. -/
def test (C : Cabin) (b : Arm t.slots n.a C.V) : Test g (r.table n) :=
  tryArm r.firm g (r.valid.valid n.a) (t.scene n.a C) (f C) n.w.property r.full b

/-- All allowed sensors. -/
@[instance_reducible] def menu : Menu g (r.table n) where
  Arm := Look t.slots n
  ep b := b.End
  test b := r.test g n f b.cabin b.arm
  near b _ x y := by
    obtain ⟨u,hu⟩ := try_near r.firm g (r.valid.valid n.a) r.full
      (t.scene n.a b.cabin) (f b.cabin) n.w.property b.arm x y
    exact ⟨b.spin u, ⟨_,rfl⟩, hu⟩

end Receiver

section Comparison

variable (h : t.Valid) (n : Mark p) (C : Cabin) (b : Arm t.slots n.a C.V)

abbrev glass (t : Timbral d) (n : Mark p) (C : Cabin) (b : Arm t.slots n.a C.V) :=
  (b.curtain n.w.property d.emb).op

def rinse : (house t n C).Spec (glass t n C b) :=
  (b.tap ((h.valid n.a).holds C.V) n.w.property d.emb).op

def fill : (land d n).Emb (glass t n C b) :=
  ((h.valid n.a).tapPlug n.w.property b d.emb).op

end Comparison

namespace Receiver
variable (r : Receiver t M) (g : Console M.op G.op A)
variable (n : Mark p) (f : Hatch t G n.a) {X : B.N}

def showAt (b : Look t.slots n) : A.sys.Spec (glass t n b.cabin b.arm) :=
  (rinse r.valid n b.cabin b.arm).comp (r.paint g n f b.cabin)

theorem showAt_hot (b : Look t.slots n) (x : A.sys.pred X.op) :
    let T := (r.menu g n f).test b
    (r.showAt g n f b).sp x = T.obs.toOp X (T.hot x) := rfl

theorem dist_showAt (b : Look t.slots n) (x y : A.sys.pred X.op) :
    dist ((r.showAt g n f b).sp x) ((r.showAt g n f b).sp y) =
      dist (((r.menu g n f).test b).hot x) (((r.menu g n f).test b).hot y) :=
  ((r.menu g n f).test b).obs.dist_toOp ..

/-- The active reply of a seal. -/
abbrev reply (s : Seal G A (r.table n)) (x : A.sys.pred X.op) :
    (land d n).pred X.op :=
  (r.table n).sys.toOp X (s.hot x)

theorem dist_reply (b : Look t.slots n) (s : Seal G A (r.table n)) (x : A.sys.pred X.op) :
    dist ((r.showAt g n f b).sp x)
      (fill r.valid n b.cabin b.arm (r.reply n s x)) =
        dist (((r.menu g n f).test b).hot x) (((r.menu g n f).test b).link (s.hot x)) :=
  ((r.menu g n f).test b).obs.dist_toOp ..

end Receiver

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
