module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Haven
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Local
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Tide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Dial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reader
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Feedback
public import OAI.NumberTheory.Langlands.Bound
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbor.Lower

/-!
# Cumulus era syntax

The angle frame and ambient diagonal parameters are in `Squall`.
Actual port syntax (`haven`) in `Agora.Haven`; vertical years (`v`, `drawer`),
diary and replay in `Cumulus.Dial`.

Here we fit the donor port with an RX dispatch (`dispatch`), decodable
after any angle index assignment. `read` is an actual-ward cruise and
`board` is the registration of a ferry to meet it. `reader` supplies
the interface to issue books to the era. `reply`: exact actual
armor answer underlying the dispatch.

As with all the movement syntax, these are total, only representing
intended links under eligibility conditions. See `Capsule`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Filter WireSys
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    {g : Config F}

variable [VelocityKit.{0}] [Reamp.{0}]

namespace Cumulus

variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

variable (e : Donor W.T.K) (he : e.p ∉ g.S₀) (ha : e.p ∉ S)

variable {I J K' : Type} {E : UFrame I} {R : UFrame J} {T : UFrame K'}

def head (k : J → (h.next hs).Packet → ℤ) (z : J → Cyc.Pt e.p) :
    Heading (W.gsys S (h.next hs)) (W.o e he).sys J :=
  letI := c.can
  ⟨fun j _ x => (W.mic e he S ha).r.demo (py h hs) (k j) x (z j)⟩

abbrev radio := radioConsole c.d.g

/-- The RX answer in actual armor coordinates. -/
def answer (k : (h.next hs).Packet → ℤ) (z : Cyc.Pt e.p) (w : SpanWidth)
    {X} (x : c.d.G.sys.pred X) :
    ((W.haven e he).ship.port w).sys.pred X :=
  letI := c.can
  W.answerV e he S ha c.radio (py h hs) k z w x

def speaker (k : (h.next hs).Packet → ℤ) (z : Cyc.Pt e.p) : c.d.Call (W.haven e he) :=
  { call := fun {w} hw {_} x =>
      (W.haven e he).ship.read ⟨w,hw⟩
        (c.answer e he ha k z ⟨w,hw⟩ x) }

/-- Outgoing dispatch. Although the book includes angle indices, these
are used only later, at decoding. -/
@[instance_reducible] def dispatch (B : Vice.Book (h.next hs) c.Ang e.p J) :
    c.d.Broadcast (W.haven e he) J where
  q j := B.t j
  head := c.head e he ha B.k B.z
  speaker j := c.speaker e he ha (B.k j) (B.z j)
  cross V := letI := c.can; (W.mic e he S ha).r.tide V (py h hs) B.k B.z

/-- View assignment at normalization (as used by actual years). -/
abbrev realView (w : J → Multiplier) (j : J) := Cloud.normalize (w j)

@[instance_reducible] def read (B : Vice.Book (h.next hs) c.Ang e.p J) (b : E.Branch R)
    (u : I → Multiplier) (w : J → Multiplier) :=
  (c.dispatch e he ha B).decode b B.ζ u (realView w)

@[instance_reducible] def reader : (W.Q e he).Reader c.v (h.next hs) c.Ang where
  move B b u w := (c.read e he ha B b u w).shift W.shop

variable {x : Ship W.store (W.gsys S (h.next hs)).op} {v : K' → x.View}
    {u : I → Multiplier} {a : T.Branch E}

@[instance_reducible] def board (B : Vice.Book (h.next hs) c.Ang e.p J)
    (f : Ferry x v c.d.vert u a) (b : E.Branch R) (w : J → Multiplier) :=
  (c.dispatch e he ha B).board f b B.ζ (realView w)

omit [VelocityKit]

variable (B : Vice.Book (h.next hs) c.Ang e.p J)

/-- Read the RX output as reply coordinates on dispatch. -/
theorem reply (j : J) (w : Multiplier) {X} (x : c.d.G.sys.pred X) :
    (c.dispatch e he ha B).reply j w x =
      c.answer e he ha (B.k j) (B.z j) w x :=
  ((W.haven e he).ship.read w).injective
    ((c.dispatch e he ha B).read_reply j w x)

/-- Decoding angle set separately; the dispatch itself ignored this
field of `B`. -/
theorem early (ζ : J → c.Ang) :
    c.dispatch e he ha (B.early ζ) = c.dispatch e he ha B := rfl

end Cumulus

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
