module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Lift
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Bend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Bonus

/-!
# Light credentials through a capsule
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections
open LatticeModifications Supply Costume Filter
open scoped Ac

open Vice

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N} {hs : h.size < g.d.N}
variable {I J : Type} {E : UFrame I} {V : UFrame J}

namespace Cumulus

variable (c : Cumulus W S h hs)

/-- Lift from the vertical ship directly into a vice. Its jump is literally
the reader's closing Shift. -/
abbrev hoist (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (off : d.p ∉ S)
    (B : Book (h.next hs) c.Ang d.p J)
    (b : E.Branch V) (u : I → Multiplier) (w : J → Multiplier) :
    Lift (py h hs) hd c.d.vert u b where
  k := B.k
  z := B.z
  w := wide w
  jump := (c.reader d hd off).close B b u w

structure Light : Prop extends c.Capsule where
  lights {I : Type} (E : UFrame I) {x} :
    c.d.Crew x → ∀ v, Lights x E v
  knot : Bend.Knot c.k
  direct {I J : Type} {E : UFrame I} {V : UFrame J}
      (d hd off) {B} {b : E.Branch V} {u w} :
    letI := c.can
    Book.Time B (px h hs) c.U b u w →
      (c.hoist d hd off B b u w).Landed off
  away {I : Type} (E : UFrame I) {x} :
    c.d.Crew x →
    letI := c.can
    ∀ (v : I → x.View) (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (off : d.p ∉ S),
      ∃ (J : Type) (V : UFrame J) (b : E.Branch V) (L : Lift (py h hs) hd x v b),
        L.Landed off

end Cumulus

def Illumination (W : Hanger g) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Capsule → c.Light

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
