module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Meadow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Trip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Season.Vase.Desk

/-!
# Lush lawn criterion

D pose kiosk movement for a full pricing leg:
if the leg is safe for **both** lease and guard and valuable
plates have full windows with tight gear reading,
we obtain `Lush` — at live plates the price window is Whole in the local
gear and the nav and stroke moves carry a License.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open PIT

section

variable {I D : Type} {M : Machine I} [Serre.Available.{0}]
variable {o : Office M D} {s : PIT.Station I} {x : Sheet M.N D}

/-- Ridge-Sq version of `../../LatticeModifications/PIT/Bowl` FullWindow.sub. -/
theorem pinhole (g : o.ClearGlass)
    (w : o.Tight s x) (h : o.FullWindow s x) :
    (o.ridgeSq s x).hi = ⊤ ∧ (o.ridgeSq s x).lo = ⊥ := by
  have ft (f : ∀ i, Sb (o.obj x.box i)) : Footed s.U o.ink f := by
    refine ⟨1,.of_forall fun i => ?_⟩
    have z : (o.ink i).depth _ = 0 := g.clear i (o.obj x.box i)
    rw [Film.foot, Film.force, z, Mor.zero_seq, Mor.range_zero]
    exact bot_le
  rw [Office.ridge_hi, Office.ridge_lo]
  constructor
  · refine Eq.trans ?_ ((ridge s.U o.ink).plan.sub_top (o.land s x))
    exact ridge.lift_eq (ft _) (ft _) <|
      (w.cut false).trans (h.hi.trans (Fuse.cut_top _ _).symm)
  · refine Eq.trans ?_ ((ridge s.U o.ink).plan.sub_bot (o.land s x))
    exact ridge.lift_eq (ft _) (ft _) <|
      (w.cut true).trans (h.lo.trans (Fuse.cut_bot _ _).symm)

end

open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}
abbrev lit (n : x.Fleet) (f : Face) (c) : SheetD n c → Prop :=
  Lit (mug n f c).old.st (mug n f c).old.head

structure Verdant (n : x.Fleet) (f : Face) (c : Cabin) : Prop where
  glass : (mug n f c).office.ClearGlass
  tight {p} : lit n f c p → (mug n f c).office.Tight (mug n f c).old.st p
  full {p} : lit n f c p → (mug n f c).office.FullWindow (mug n f c).old.st p

namespace Cache

variable {b : Tablet}
variable (z : Cache k n T) (f : Face)
variable (w : x.ways c) (d : Tablet.Book (x.ship n c) b)

abbrev consent (c) := (mug n f c).allow (z.raw c) x.valid

abbrev left : Cart.Leg (z.lawn f w) (z.lawn f w).seeds b.line where
  seed := .id _
  count := d.count
  allow := z.consent f c

variable {z f w d}
variable (g : Verdant n f c)
variable {p q : SheetD n c}

theorem litOn (hp : (z.left f w d).desk.On p) : lit n f c p :=
  ⟨⟨_,hp.marked⟩, hp.live⟩

include g

theorem whole (hp : lit n f c p) : z.Whole f p :=
  pinhole g.glass (g.tight hp) (g.full hp)

theorem lic {m}
    (hp : lit n f c p) (hq : lit n f c q) (allow : z.consent f c p q m) :
    (z.booth f c).License p q m :=
  ((g.tight hp).pass (d := (z.raw c).storage _ _) (g.tight hq)
    m false allow.1 allow.2).1

theorem lush (h : (z.left f w d).Safe) : z.Lush f w d where
  whole i a hi := whole g (litOn (h.ready i a hi))
  nav i {_ _} m hi hj := lic g
    (litOn (h.ready i _ hi)) (litOn (h.ready i _ hj)) (h.nav i m hi hj)
  stroke {i j} e a hi hj := lic g
    (litOn (h.ready i a hi)) (litOn (h.ready j a hj)) (h.stroke e a hi hj)

end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
