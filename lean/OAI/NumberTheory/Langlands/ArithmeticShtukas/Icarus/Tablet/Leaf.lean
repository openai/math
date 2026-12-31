module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Typecase
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Slate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Blueprint

/-!
# Column of a static slate

The ambient engravings use a hypothetical print t. When this agrees with the
actual price-stencil print, the annual placement agrees as well for the year's
gears.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open PIT Supply Cart _root_.CategoryTheory

/-- Fixed test stencil together with its static syntax. -/
structure Tablet where
  d : Design
  s : d.Almanac
  sound : s.Sound

namespace Tablet

variable {K : Ac.{0}} [Tensor K]
variable (b : Tablet) (E : Costumer K)

abbrev line := b.d.line

abbrev font (t : Print) : Bead K :=
  ⟨deg (b.d.mark t).word,E.aux t.value⁻¹⟩

abbrev lapel (t : Print) (a : b.line) : Lapel K :=
  ⟨.single (b.font E t), Press.row E t.tray (b.s.diag t a)⟩

section knot
variable {E} {S : Script} (t : Print)

abbrev lace (a : b.line) (x : Costume E S) (r : S.Record) :
    (b.lapel E t a).Wear x :=
  ⟨.wire _ _, Press.rowTicket x t.tray r _⟩

lemma ditto {S' : Script} (a : b.line) (x : Costume E S) (y : Costume E S') (r r') :
    (b.lace t a x r).Ditto (b.lace t a y r') :=
  ⟨fun _ => .pure _, Press.agreesRow _⟩

end knot

abbrev navInk [QLinear K] (t : Print) {a a' : b.line} (f : a ⟶ a') :=
  Press.engrave E t.tray (b.s.arrow t f)

abbrev stampInk [QLinear K] (t : Print) {a a' : b.line} (f : a ⟶ a') (g : Grade) :
    Engraving E t.tray ((b.lapel E t a).pearls g) ((b.lapel E t a').pearls g) :=
  (b.navInk E t f).wl _

variable {E} {I : Type} {S : Theme I} {U : UFrame I}

structure Book (y : Ketch.Deck E S U) (_b : Tablet) where
  year : I → Print

namespace Book
variable {b} {y : Ketch.Deck E S U} (h : Book y b)

abbrev issuer (y : Ketch.Deck E S U) (i : I) :=
  (y.actor i).issuer (y.recs i)

abbrev count : Abacus (Ferry y) Idle b.line :=
  b.d.anvil h.year (issuer y)

abbrev base := h.count.stamp.batch
abbrev strip (a : b.line) := (h.count.ruler.sheet a).box
abbrev plate (a) (u : Grain (Ferry y).N) :=
  (h.base.mul u.box).mul (h.strip a)

abbrev map {a a' : b.line} (f : a ⟶ a') := h.count.ruler.reel.map f
abbrev nav {a a' : b.line} (f : a ⟶ a') (u : Grain (Ferry y).N) :=
  (h.map f).wl (h.base.mul u.box)
abbrev stroke (a) {u v} (f : Shoot (Ferry y) u v) :
    MX (Ferry y) (h.plate a u) (h.plate a v) :=
  (f.mx.wl h.base).wr _

abbrev lace (y : Ketch.Deck E S U) (b : Tablet) (t : Print) (i) (a : b.line) :=
  b.lace t a (y.actor i) (y.recs i)

structure Leaf (t : Print) (i) : Prop where
  base (a) : h.base i = (lace y b t i a).lft.pkt
  strip (a) : h.strip a i = (lace y b t i a).rgt.pkt

lemma leaf {t : Print} {i} (p : h.year i = t) (q : y.tray i = t.tray) :
    h.Leaf t i := by
  subst t
  refine ⟨fun _ => rfl,fun a => ?_⟩
  exact (b.sound.obj _ (M := Ferry y) (issuer y) i a).symm.trans
    (Press.rowPkt q _).symm

abbrev wired (y : Ketch.Deck E S U) (k : Aglet I) : Grain (Ferry y).N :=
  k.bed fun i => (y.actor i).wire (tUnit _)

namespace Leaf
variable {h} {t i} (p : h.Leaf t i)
include p

lemma plateW (a) (k : Aglet I) :
    h.plate a (wired y k) i = ((lace y b t i a).atWire (k.grade i)).pkt :=
  congrArg₂ (fun L R => (Pkt.mul L ((wired y k).box i)).mul R) (p.base a) (p.strip a)

lemma plate (a) (k : Aglet I) :
    h.plate a (Point y k) i = ((lace y b t i a).atOne (k.grade i)).pkt :=
  congrArg₂ (fun L R => (Pkt.mul L ((Point y k).box i)).mul R) (p.base a) (p.strip a)

lemma strokeW (a) {k l : Aglet I} (f : Shoot (Ferry y) (wired y k) (wired y l)) :
    Carbon ((h.stroke a f).val i ()) ((lace y b t i a).wrap
      (u := pearl _ (k.grade i)) (t := pearl _ (l.grade i)) (f i)) :=
  ((Carbon.refl (f := f.mx.val i ())).wl (p.base a)).wr (p.strip a)

lemma stroke (a) {k l} (f : Slip y k l) :
    Carbon ((h.stroke a f).val i ()) ((lace y b t i a).wrapOne (f i)) :=
  ((Carbon.refl (f := f.mx.val i ())).wl (p.base a)).wr (p.strip a)

end Leaf

variable [QLinear K]

structure Gilt (t : Print) (i) (j : (y.actor i).Jacket (y.recs i) t.tray) : Prop where
  leaf : h.Leaf t i
  ink {a a' : b.line} (f : a ⟶ a') :
    Twins j (lace y b t i a).rgt (lace y b t i a').rgt (b.navInk E t f) ((h.map f).val i ())

section

omit [QLinear K] in
private lemma painted {i : I} (s : Smith (B := (y.actor i).B) ((y.actor i).gear (y.recs i)))
    {P : Set Tokens} {d d'} {f : Sketch P d d'} {A A'}
    {m : Mat ((y.actor i).gear (y.recs i)) (y.actor i).B.A A A'}
    (h : s.Paints f m) : Carbon m (s.paint f) := by cases h; exact .refl

variable [JacketKit] [Dust.ChartKit]

lemma gilt {t : Print} {i} (p : h.year i = t) (fits : b.d.Fits t)
    (c : Press.Cut (y.actor i) (y.recs i) t.tray)
    (j : (y.actor i).Jacket (y.recs i) t.tray) :
    h.Gilt t i j := by
  subst t
  refine ⟨h.leaf rfl c.tray, fun f => ⟨_,c.engrave j (fun _ v => v) (b.s.arrow _ f), ?_⟩⟩
  apply painted
  rw [Press.smith_eq _ _ _ c.tray]
  exact b.sound.map h.year (M := Ferry y) (issuer y) i () f fits

end

namespace Gilt
variable {h} {t i} {j} (z : h.Gilt t i j)
include z

variable {a a' : b.line} (f : a ⟶ a') (k : Aglet I)

lemma navW :
    Twins j ((lace y b t i a).atWire (k.grade i)) ((lace y b t i a').atWire (k.grade i))
      (b.stampInk E t f (k.grade i)) ((h.nav f (wired y k)).val i ()) := by
  obtain ⟨_,v,w⟩ := z.ink f
  refine ⟨_, v.wl _, ?_⟩
  exact w.wl (congrArg (fun L => Pkt.mul L ((wired y k).box i)) (z.leaf.base a))

lemma nav :
    Twins j ((lace y b t i a).atOne (k.grade i)) ((lace y b t i a').atOne (k.grade i))
      (b.stampInk E t f (k.grade i)) ((h.nav f (Point y k)).val i ()) := by
  obtain ⟨_,v,w⟩ := z.ink f
  refine ⟨_, v.wl _, ?_⟩
  exact w.wl (congrArg (fun L => Pkt.mul L ((Point y k).box i)) (z.leaf.base a))

end Gilt
end Book
end Tablet

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
