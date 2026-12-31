module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Sheet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Gutter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Royal

/-!
# Bare Arena adapter for Ep
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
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

structure Estate (z : Cache k n T) (f : Face) (c : Cabin) where
  deck : Deck V
  seen : Bool → (x.rise c).Pages x.m → Prop
  raw {e r} : seen e r → (x.rise c).RawEp x.s x.polished (n c) r
  page (e) : seen e (x.finalPages c e)

namespace Estate

variable {z : Cache k n T} {f : Face} (s : z.Estate f c)

abbrev arena : Arena (x.rise c) x.t x.s V f Idle f where
  v := x.valid
  hp := x.polished
  deck := s.deck
  r := n c
  rd := z.raw c
  j := .bare
  H := (x.rise c).W₀
  vase := mug n f c
  seen := s.seen
  raw := s.raw
  glass _ := (x.rise c).jug x.s x.polished _ V f

variable (e : Bool) (w : x.spin c)

abbrev tour : s.arena.Trail where
  e := e
  n := x.finalPages c e
  seen := s.page e
  spin := w

abbrev Bed := Batch (s.tour e w).engine.N
abbrev score {u v : s.Bed e w} (p q : Batch s.arena.engine.N)
    (m : MX (s.tour e w).engine u v) : z.Actual e w p q :=
  (s.tour e w).reprise (m.resized _ _)

abbrev Clear {p q : Batch (ferryD n c).N}
    (m : MX (s.tour e w).engine ((s.tour e w).parrot p) ((s.tour e w).parrot q))
    (h : Mor (z.vault (x.epi e w) p) (z.vault (x.epi e w) q)) :=
  ∃ a, (s.tour e w).roll a = h ∧ (s.tour e w).SpindleA m a

lemma clear {p q : Batch (ferryD n c).N}
    {m : MX (s.tour e w).engine ((s.tour e w).parrot p) ((s.tour e w).parrot q)}
    {h : Mor (z.vault (x.epi e w) p) (z.vault (x.epi e w) q)} :
    z.ReadsA e w (p := p) (q := q) ((s.tour e w).reprise m) h →
      s.Clear e w (p := p) (q := q) m h :=
  fun a => a

omit [Wires.ExtensionKit] [Serre.Available] [Brew] [Blend] [GenericKit] in
lemma rebill_carbon {I : Type} (M : Machine I) (i : I) {a b} {x y}
    (f : M.TileArrow i a b) (h : a = x) (k : b = y) :
    Carbon (M.rebill i x y f) f := by
  subst x
  subst y
  rw [Machine.rebill_self]
  exact .refl

variable {s e w}

lemma scored {p q : Batch s.arena.engine.N} {u v : s.Bed e w}
    (m : MX (s.tour e w).engine u v)
    (h : (s.tour e w).passer.Wrapped p u)
    (k : (s.tour e w).passer.Wrapped q v) :
    ∀ᶠ j in V.f, ∀ i,
      Carbon ((s.score e w p q m) j i) (m.val ⟨j,i⟩ ()) :=
  ((s.tour e w).plump h |>.and ((s.tour e w).plump k)).mono fun j a i =>
    rebill_carbon (s.tour e w).engine ⟨j,i⟩ (m.val ⟨j,i⟩ ())
      (congrFun a.1 i) (congrFun a.2 i)

variable {b : Tablet} (r : z.Binding b c) (t : b.line)
variable (y : Tablet.Book (x.stay c e) b) {i j : Aglet I}

abbrev heard (i : Aglet I) := y.plate t (Binding.received x c e i)

abbrev accent {i j : Aglet I} (l : Slip (x.finish e) (x.onwards i) (x.onwards j)) :
    MX (Ferry (x.stay c e)) (heard t y i) (heard t y j) :=
  y.stroke t (transmit c l)

variable (s w)

abbrev carbon (l : Slip (x.finish e) (x.onwards i) (x.onwards j)) :=
  s.score e w ((r.row t).d i) ((r.row t).d j) (accent t y (i := i) (j := j) l)

lemma paw (l : Slip (x.finish e) (x.onwards i) (x.onwards j))
    (h : (s.tour e w).passer.Wrapped ((r.row t).d i) (heard t y i))
    (k : (s.tour e w).passer.Wrapped ((r.row t).d j) (heard t y j)) :
    r.Paw t y (v := i) (w := j) l (s.carbon w r t y (i := i) (j := j) l) :=
  scored (accent t y (i := i) (j := j) l) h k

lemma accents (a : APost x e i j) (g : r.Across y)
    (h : (s.tour e w).passer.Wrapped ((r.row t).d i) (heard t y i))
    (k : (s.tour e w).passer.Wrapped ((r.row t).d j) (heard t y j)) :
    z.WritesA e w (r.row t) a
      (s.carbon w r t y (i := i) (j := i) a.peg)
      (s.carbon w r t y (i := i) (j := j) a.num) :=
  r.strokesA t y g a
    (s.paw w r t y (i := i) (j := i) a.peg h h)
    (s.paw w r t y (i := i) (j := j) a.num h k)

end Estate
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
