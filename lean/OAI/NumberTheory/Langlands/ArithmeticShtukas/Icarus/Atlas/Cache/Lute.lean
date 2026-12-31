module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Tally
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Cooper
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Meadow

/-!
# Unit EP ratio consonance on horizontal edges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}


namespace Cache

variable {z : Cache k n T} {f : Face} [Horizon]

structure Lute (z : Cache k n T) (f : Face) (c : Cabin) where
  b : Tablet
  m : z.Patron f
  h : z.Binding b c
  s : z.Estate f c
  e : Bool
  w : x.spin c
  ep : s.Royal e w
  y : Tablet.Book (x.stay c e) b

namespace Lute

variable (l : z.Lute f c)

abbrev way := x.epi l.e l.w
abbrev trail := l.s.tour l.e l.w

/-- D mark. -/
abbrev spot (i : x.Guest f) (t) (a) :=
  l.m.lawnmark l.way l.h i t a

variable (u : Window k f l.e) (b : Wick.Bleach (x.finish l.e) f)

/-- EP sheet -/
abbrev point (i : x.Guest f) (t) (a) :=
  l.y.count.plate (x.chime f c l.e) (u.pulse b c i t) a

abbrev Sold (i : x.Guest f) (t) (a) :=
  l.trail.Sold (l.spot i t a).right (l.point u b i t a)

variable {i j : x.Guest f}

abbrev old (g : Index i j) (t) (a) :=
  Patron.edgeO l.h (Patron.horO g t) a

abbrev denD (g : Index i j) (p : (l.m.pigeon c).paths g) (t) (a) :=
  l.m.edgeD l.way l.h (l.m.horD l.way ((l.m.pigeon c).den g p) t) a
abbrev numD (g : Index i j) (p : (l.m.pigeon c).paths g) (t) (a) :=
  l.m.edgeD l.way l.h (l.m.horD l.way ((l.m.pigeon c).num g p) t) a

abbrev denA (g : Index i j) (t) (a) :=
  l.y.count.stroke (x.chime f c l.e) (u.tollDen b c g t) a
abbrev numA (g : Index i j) (t) (a) :=
  l.y.count.stroke (x.chime f c l.e) (u.tollNum b c g t) a

abbrev D (i : x.Guest f) (t) (a) := (l.spot i t a).right
abbrev Fee (i j : x.Guest f) (t a) :=
  MX l.trail.engine (l.point u b i t a).box (l.point u b j t a).box
abbrev payD (i j : x.Guest f) (t a)
    (g : MX _ (l.D i t a).box (l.D j t a).box) :=
  l.ep.route.payD.map ((z.guest f l.way).map _ _ g)
abbrev payA (i j : x.Guest f) (t a) (g : l.Fee u b i j t a) :=
  (l.ep.route.payA l.ep.shop).map (l.trail.reader.map _ _ g)

variable {t : Idle} {a : l.b.line}

abbrev costD (i j : x.Guest f) (t a)
    (g : MX _ (l.D i t a).box (l.D j t a).box) :=
  (z.booth f c).License (l.D i t a) (l.D j t a) g

abbrev costA (i j : x.Guest f) (t a) (g : l.Fee u b i j t a) :=
  l.trail.aLease (l.point u b i t a) (l.point u b j t a) g

variable {l u b}
variable (α : l.Sold u b i t a) (β : l.Sold u b j t a)

abbrev seat : l.s.Seat l.e l.w :=
  ⟨l.spot i t a, l.point u b i t a, α⟩

abbrev zip := l.ep.zip (seat α)

variable (g : Index i j) (p : (l.m.pigeon c).paths g)
variable {r : z.Receipt l.way}

lemma viaD (hr : r.Pays) :
    r.Prize (m := l.spot i t a) (m' := l.spot j t a)
      (l.old g t a) (l.denD g p t a) (l.numD g p t a) :=
  Patron.prize (m := l.m) (h := l.h) (g := g) a t hr p.2

lemma viaA (hr : r.Also) (v : l.h.Across l.y) :
    Estate.PrizeA (u := seat α) (v := seat β) r
      (l.old g t a) (l.denA u b g t a) (l.numA u b g t a) :=
  hr.pg (l.h.row a) (edge g) (l.old g t a) (z.priceA (u.sale g).val) _ _
    (z.writtenA g _ (u.sale g).property)
    (l.h.oldStroke a _)
    (l.s.accents _ _ _ _ _ v α.wrapped β.wrapped)

structure Sound (l : z.Lute f c) : Prop where
  receipt : ∃ r : z.Receipt l.way, r.Pays ∧ r.Also
  across : l.h.Across l.y

lemma chord (h : l.Sound)
    (oi : z.Whole f (l.D i t a)) (oj : z.Whole f (l.D j t a))
    (dp : l.costD i i t a (l.denD g p t a)) (dn : l.costD i j t a (l.numD g p t a))
    (ap : l.costA u b i i t a (l.denA u b g t a)) (an : l.costA u b i j t a (l.numA u b g t a)) :
    Interlocks (zip α).hom (zip β).hom
      (l.payD i i t a (l.denD g p t a)) (l.payD i j t a (l.numD g p t a))
      (l.payA u b i i t a (l.denA u b g t a)) (l.payA u b i j t a (l.numA u b g t a)) := by
  obtain ⟨r,pays,also⟩ := h.receipt
  exact l.ep.link
    (u := seat α) (v := seat β) (o := l.old g t a)
    (q := l.denD g p t a) (d := l.numD g p t a)
    (p := l.denA u b g t a) (g := l.numA u b g t a)
    oi oj dp dn (viaD g p pays)
    ap an (viaA α β g also h.across)

end Lute
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
