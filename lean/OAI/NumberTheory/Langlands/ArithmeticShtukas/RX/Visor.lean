module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Scan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Output

/-!
# Visor

Cooked cabin adapter: annual Armor dial after exposure.
Lift a generic stock cut to D active. Wash to each arm of the dial.
A response gives cuts in Actual Armor; at an end test the washed
lift is asymptotic to the steamed response. See Audit, Scan.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open LatticeModifications Filter _root_.Topology Display Showroom WireSys Low Diagonal

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {S : Store.{0}} {J : ChartBook S} {M : PackOn J B.N}
variable {G : WireSys B.N} {A : Stock B.N.op S}

/-- Timbral.root at the band in question. -/
abbrev seat (t : Timbral d) (n : Mark p) (C : Cabin) : Place.Podium B where
  A := t.actor n.a C
  R := (t.scene n.a C).act
  emb := t.Demb n.a C
  seed := (C.V.diagStore d.A.S).region d.seed
  test := (C.V.diagStore d.A.S).region d.test

variable (h : t.Valid) (r : Receiver t M) (g : Console M.op G.op A)
variable (n : Mark p) (f : Hatch t G n.a) (C : Cabin) (b : Arm t.slots n.a C.V)
variable {X : B.N.op}

/-- Lift a cut from G's active stock to D's active armor. -/
def Receiver.ink : A.sys.Spec (shields (seat t n C) n.w) :=
  (gird _ _).spec.comp (r.paint g n f C)

def Response.say {n} {P : WireSys B.N.op} (s : Response d P n)
    (x : P.pred X) : (shields d.toPodium n.w).pred X :=
  gird _ _ (s.get x)

def wash : (shields (seat t n C) n.w).Spec (glass t n C b) :=
  (rinse h n C b).comp (unfasten _ _).spec

def steam : (shields d.toPodium n.w).Emb (glass t n C b) :=
  (fill h n C b).comp (unfasten _ _)

theorem wash_ink (x : A.sys.pred X) :
    (wash h n C b).sp ((r.ink g n f C).sp x) = (r.signal g n f C b).sp x :=
  congrArg (rinse h n C b).sp (unfasten_gird (seat t n C) n.w _)

theorem steam_say {P : WireSys B.N.op} (s : Response d P n) (x : P.pred X) :
    steam h n C b (s.say x) = fill h n C b (s.get x) :=
  congrArg (fill h n C b).app (unfasten_gird d.toPodium n.w _)

namespace Receiver

local notation "D" => seat t n C

theorem ink_answer {Y : B.N} (x : A.sys.pred Y.op) :
    (r.ink g n f C).sp x =
      gird D n.w ((Day (D).emb n.w.property).toOp Y
        (answer (r.cabinKnob n.a C) g (f C) n.w.property x)) := by
  rw [answer, Equiv.apply_symm_apply]
  rfl

theorem ink_blank {Y : B.N} (x : G.pred Y) :
    (r.ink g n f C).sp (blank g x) =
      gird D n.w ((Day (D).emb n.w.property).toOp Y
        ((raise (D).R (D).emb n.w.property).sp ((f C).sp x))) := by
  rw [ink_answer, answer_blank]

/-- Transfer support through the actual knob's map of regions and
the diagonal region of the cabin store. -/
theorem ink_support {j} {x : A.sys.pred X} (hx : (A.ctrl.storage X).Supports j x) :
    (((D).armor.ctrl n.w).storage ((D).wire X)).Supports
      ((C.V.diagStore d.A.S).region (r.knob.ρ.region j))
      ((r.ink g n f C).sp x) := by
  let := (D).minusQ
  erw [r.ink_answer g n f C (Y := X.unop) x]
  exact (D).A.supports_turnCut n.w _ _
    (answer_support (r.cabinKnob n.a C) g (f C) n.w.property (X := X.unop) hx)

theorem ink_seed {j} {x : A.sys.pred X} (hx : (A.ctrl.storage X).Supports j x)
    (he : r.knob.ρ.region j = d.seed) :
    ((D).armor.ctrl n.w).Supports (X := (D).wire X) (D).seed ((r.ink g n f C).sp x) := by
  have := r.ink_support g n f C hx
  rw [he] at this
  exact this

/-- Answer a raw pickup. -/
def send (pickup : Pickup d.toPodium G) : Response d A.sys n where
  get := outcome d.toPodium n.w r.full r.knob g pickup

theorem say_send (pickup : Pickup d.toPodium G) (x : A.sys.pred X) :
    (r.send g n pickup).say x = output d.toPodium n.w r.full r.knob g pickup x :=
  rfl

end Receiver
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
