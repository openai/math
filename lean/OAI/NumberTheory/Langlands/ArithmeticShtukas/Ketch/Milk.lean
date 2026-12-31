module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Overcast

/-!
The single-old-year annulus comparison certificate.
Everything here lives at a fixed incoming Year. In particular `Supply`
is meant to be available locally; it does not require eligibility
of every arm unless the latter is actually invoked (`hears`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open scoped Ac
open LatticeModifications Filter Display Showroom WireSys Low Diagonal RX

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {B : Backdrop} [QLinear B.N]
variable {p : Nat.Primes} {d : Place.Actual B p} {t : Timbral d}
variable {I : Type} {G : WireSys B.N} {O : WireSys B.N.op}

/-- Old sticker: mark specialization at legacy. -/
structure Tin (G : WireSys B.N) (O : WireSys B.N.op) where
  seed {X} : O.pred X → Prop
  sticker {Y} : G.pred Y → O.pred Y.op

/-- Angle raw. -/
structure Cup (t : Timbral d) (G : WireSys B.N) where
  a : Band (chart p)
  z : Bool → a.End
  w : {x : ℝ // 0 < x}
  h : ℝ
  hatch : Hatch t G a

namespace Cup

variable (c : Cup t G)

abbrev mark (e : Bool) : Mark p := ⟨c.a,c.z e,c.w,c.h⟩

abbrev arms (C : Cabin) := Arm t.slots c.a C.V

abbrev chair := seat t (c.mark false)

abbrev frost (C) := shields (c.chair C) c.w

abbrev bath (C) := glass t (c.mark false) C

abbrev land := shields d.toPodium c.w

/-- Primitive sticker specialization. -/
def dial (C) {Y : B.N} (x : G.pred Y) : (c.frost C).pred Y.op :=
  let D := c.chair C
  gird D c.w ((Day D.emb c.w.property).toOp Y
     ((raise D.R D.emb c.w.property).sp ((c.hatch C).sp x)))

end Cup

/-- A lift (possibly angle dependent) from old active cuts,
for every cabin. -/
structure Milk (c : I → Cup t G) (O : WireSys B.N.op) where
  pour (C : Cabin) {X} (x : O.pred X) (i) : ((c i).frost C).pred X

abbrev Streams (c : I → Cup t G) (O : WireSys B.N.op) :=
  Bool → O.Junction (fun i => (c i).land)

namespace Milk

variable {c : I → Cup t G}
variable (m : Milk c O) (h : t.Valid) (U : UFrame I) (o : Tin G O)
variable (k : Streams c O) (C : Cabin)

abbrev Cooled (i : I) {X} (x : ((c i).frost C).pred X) : Prop :=
  let D := (c i).chair C
  (D.armor.ctrl (c i).w).Supports (X := D.wire X) D.seed x

/-- Witness for a family of reading arms. The witness is a
Junction after the reading; it hits poured lifts, old stickers,
and, in the EP case, streams. -/
structure Warm (e) (b : ∀ i, (c i).arms C)
    (θ : O.Junction (fun i => (c i).bath C (b i))) : Prop where
  valid : θ.Valid U
  lift {X} (x : O.pred X) :
    θ.rel x (fun i =>
      (wash h ((c i).mark e) C (b i)).sp (m.pour C x i))
  mark {Y} (x : G.pred Y) :
    θ.rel (o.sticker x) (fun i =>
      (wash h ((c i).mark e) C (b i)).sp ((c i).dial C x))
  epic (ep : ∀ i, Endpoint (b i)) {X} {x : O.pred X} {y} :
    (k e).rel x y →
    θ.rel x (fun i =>
      steam h ((c i).mark e) C (b i) (y i))

abbrev bottle {Y : B.N} (x : O.pred Y.op) (i) :=
  unwind ((c i).chair C) (c i).w (m.pour C x i)

/-- Milk supply law. At one incoming old Year. -/
structure Supply : Prop where
  seed (C : Cabin) {X} (x : O.pred X) (hx : o.seed x) (i) :
    Cooled C i (m.pour C x i)
  recore (C D : Cabin) (s : D.V.Reindex C.V)
    {Y : B.N} (x : O.pred Y.op) (i) :
    ((t.slide (c i).a).incl s).sub (X := t.Demb (c i).a C Y)
        (m.bottle C x i) =
      m.bottle D x i
  hears (C : Cabin) (e) (b : ∀ i, (c i).arms C)
    (hb : ∀ᶠ i in U.f, ((c i).mark e).Allows (b i)) :
    ∃ θ, m.Warm h U o k C e b θ

end Milk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
