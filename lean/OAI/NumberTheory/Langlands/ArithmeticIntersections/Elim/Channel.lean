module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Screen
public import OAI.NumberTheory.Langlands.WireSys.WireRepetition

/-!
# Channel interface

Start with a screen (hub with spectator) and base seeds satisfying
the elimination hypotheses. On exit to a hub k (using its true wire
system), we gain a channel with the following interface. Centered
flags made of base levels transmit through this channel; so do their
cylinders and iso images on neutral wires, and positive scalings.
Additions holding among such flags are preserved. Even flag equations
are preserved which involve intermediate flags that are quiet but
not themselves directly linked.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {O : Arith} {s : Screen O}

abbrev Bases (s : Screen O) := ∀ {A : O.B}, s.W.pred A → Prop

structure Valid (P : Bases s) : Prop where
  smooth {A} {p : s.W.pred A} : P p → Smooth A
  lit {A} {p : s.W.pred A} : P p → s.Lit p
  flat {A} {p : s.W.pred A} : P p → s.W.Semiflat p
  independent {A B} {p : s.W.pred A} {q : s.W.pred B} :
    P p → P q → s.W.discrepancy p q = 0

structure Channel (s : Screen O) (P : Bases s) (k : Hub O) where
  link {A} : s.W.Silk A → k.wire.Silk A → Prop
  leads {A} : s.W.Silk A → k.wire.Silk A → Prop
  transmit {A} {x : s.W.Silk A} (m : x.mean = 0) (p : ∀ t, P (x.ge t)) : ∃ y, link x y
  white {A} {x : s.W.Silk A} {y} : link x y → k.White y
  law {A} {x : s.W.Silk A} {y} : link x y → y.law = x.law
  slide {A B} {x : s.W.Silk A} {y} (e : IsoA A B) (hB : Smooth B) :
    link x y → link (s.W.slide e x) (k.wire.slide e y)
  fstF {A B} {x : s.W.Silk A} {y} (hB : Smooth B) :
    link x y → link (s.W.fstF B x) (k.wire.fstF B y)
  sndF {A B} {x : s.W.Silk A} {y} (hB : Smooth B) :
    link x y → link (s.W.sndF B x) (k.wire.sndF B y)
  scale {A} {x : s.W.Silk A} {y} {r : ℝ} (hr : 0 < r) :
    link x y → link (x.scale r) (y.scale r)
  lead {A} {x : s.W.Silk A} {y} : link x y → leads x y
  unique {A} {x : s.W.Silk A} {y z} : leads x y → leads x z → y = z
  add {A} {x x' : s.W.Silk A} {y y'} : leads x y → leads x' y' →
    s.W.Quiet (x + x') → leads (x + x') (y + y')
  addEq {A} {x x' : s.W.Silk A} {y y' z} : link x y → link x' y' →
    link (x + x') z → z = y + y'

/-- A representation of the hub in the zone. -/
def Shown (Z : Zone O) (k : Hub O) : Prop :=
  ∃ s : Screen O, Z s.toHub ∧ Nonempty (Display k s.toHub s.H)

/-- Can transmit base seeds at screens in the zone. -/
def Channels (Z : Zone O) : Prop :=
  ∀ {s : Screen O} {P : Bases s}, Z s.toHub → Valid P →
    ∃ k, Shown Z k ∧ Nonempty (Channel s P k)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
