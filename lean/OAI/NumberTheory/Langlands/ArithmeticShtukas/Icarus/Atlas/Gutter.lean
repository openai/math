module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Tablet.Leaf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Vault

/-!
# Slate for each position, and adhesion certificates used with the Era receipt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

namespace Atlas

open PIT Supply Place Display Alps
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}


open _root_.CategoryTheory Cart Tablet Tablet.Book

variable {c : Cabin} {e : Bool}
variable {b : Tablet}

abbrev afield (x : Atlas F B U V) (c) := (x.rise c).burst V

abbrev stay (x : Atlas F B U V) (c) (e : Bool) :
    Ketch.Deck x.g.costumer ((x.m.script x.S).theme _) (x.afield c) where
  actor i := (x.finish e).actor i.1
  view i := x.weight i.1
  recs := x.finalPages c e

abbrev prolong (x : Atlas F B U V) (c) (v : Aglet J) : Aglet (x.rise c).Rows :=
  relay Sigma.fst v

abbrev phrase (x : Atlas F B U V) (c) (v : Aglet I) :=
  x.prolong c (x.onwards v)

abbrev transmit (c) {v w : Aglet J} (p : Slip (x.finish e) v w) :
    Slip (x.stay c e) (x.prolong c v) (x.prolong c w) :=
  fun i => p i.1

namespace Cache
variable (z : Cache k n T)

/-- Common placement certificate. Across the branch we hypothesize an
old value q (besides the second tray T). Actual prints in all books may
differ if placements verified. -/
structure Binding (b : Tablet) (c : Cabin) where
  q : I → ℝ
  old : Book x.old b
  d : Book (x.ship n c) b
  oldOK : ∀ᶠ i in U.f, ∀ h : z.good i,
    old.Gilt ⟨T i,q i⟩ i (z.original h).jacket
  dOK : ∀ᶠ j in V.f,
    d.Gilt ⟨x.secondTray T j,q (x.b.base j)⟩ j (z.caps c j)

namespace Binding
variable {z} (r : z.Binding b c)

abbrev t (i : I) : Print := ⟨T i,r.q i⟩
abbrev t' (j) := r.t (x.b.base j)
abbrev received (x : Atlas F B U V) (c e) (v : Aglet I) :=
  Point (x.stay c e) (x.phrase c v)

variable (a : b.line)

/-- Slate attached to the price position. -/
def row : Slate n c where
  shape i := b.lapel x.g.costumer (r.t i) a
  wo i := b.lace _ a _ (x.old.recs i)
  wd j := b.lace _ a _ (n c j)
  o v := r.old.plate a (wired x.old v)
  d v := r.d.plate a (Point _ (x.onwards v))
  fitO v := (z.ae.and r.oldOK).mono fun _ h => (h.2 h.1).leaf.plateW a v
  fitD v := r.dOK.mono fun _ h => h.leaf.plate a (x.onwards v)

variable {v w : Aglet I}

lemma nav {a a' : b.line} (f : a ⟶ a') (v : Aglet I) :
    (r.row a).Matches (a := v) (b := v) (r.row a') z
      (r.old.nav f (wired x.old v)) (r.d.nav f (Point _ (x.onwards v))) :=
  ⟨fun i => b.stampInk x.g.costumer (r.t i) f (v.grade i),
    r.oldOK.mono fun _ h g => (h g).navW f v,
    r.dOK.mono fun _ h => h.nav f (x.onwards v)⟩

lemma oldStroke (f : x.Edge v w) :
    (r.row a).WritesOld f (r.old.stroke a (u := wired x.old v) (v := wired x.old w) f) :=
  (z.ae.and r.oldOK).mono fun _ h => (h.2 h.1).leaf.strokeW a _

lemma strokesD (f : DPost n c v w) :
    (r.row a).WritesD f (r.d.stroke a f.peg) (r.d.stroke a f.num) :=
  r.dOK.mono fun _ h => ⟨h.leaf.stroke a _,h.leaf.stroke a _⟩

section

variable (y : Book (x.stay c e) b)

/-- EP twin placement; must be uniform in the inner year. -/
def Across :=
  ∀ᶠ j in V.f, ∀ i, y.Leaf (r.t' j) ⟨j,i⟩

variable {s : x.spin c}

/-- `m` a recut of `p`'s stroke on echoed packets, AE. -/
def Paw (p : Slip (x.finish e) (x.onwards v) (x.onwards w))
    (m : z.Actual e s ((r.row a).d v) ((r.row a).d w)) :=
  ∀ᶠ j in V.f, ∀ i,
    Carbon (m j i) ((y.stroke a (transmit c p)).val ⟨j,i⟩ ())

lemma strokesA (h : r.Across y) (f : APost x e v w)
    {m : z.Actual e s ((r.row a).d v) ((r.row a).d v)}
    {g : z.Actual e s ((r.row a).d v) ((r.row a).d w)}
    (hm : r.Paw a y (v := v) (w := v) f.peg m)
    (hg : r.Paw a y (v := v) (w := w) f.num g) :
    z.WritesA e s (r.row a) f m g := by
  unfold Across Paw at *
  filter_upwards [h,hm,hg] with j h hm hg
  exact ⟨b.lace (r.t' j) a _ (x.pages e j), b.ditto ..,fun i =>
    ⟨(hm i).trans ((h i).stroke a (transmit c f.peg)),
      (hg i).trans ((h i).stroke a (transmit c f.num))⟩⟩

end

end Binding

section

/-- A way to start a binding (the d book may in particular use the
literal tray of `n c`). -/
def bind [JacketKit] [Dust.ChartKit] (o : Book x.old b) (d : Book (x.ship n c) b)
    (q : I → ℝ)
    (ok : ∀ᶠ i in U.f, o.year i = ⟨T i,q i⟩ ∧ b.d.Fits ⟨T i,q i⟩ ∧
      (x.old.actor i).Ready ∧ (x.old.recs i).Sound)
    (print : ∀ᶠ j in V.f, d.year j = ⟨x.secondTray T j,q (x.b.base j)⟩)
    (ready : ∀ᶠ j in V.f, (x.actor c j).Ready)
    (on : x.g.costumer.On) : z.Binding b c where
  q := q
  old := o
  d := d
  oldOK := ok.mono fun i h g =>
    o.gilt h.1 h.2.1 ⟨h.2.2.1,on,h.2.2.2,(z.fuel i g).tray⟩ _
  dOK := by
    have e : ∀ᶠ j in V.f, b.d.Fits ⟨x.secondTray T j,q (x.b.base j)⟩ := by
      rw [x.b.eventually_iff]
      filter_upwards [ok] with i h
      filter_upwards [x.b.back i] with j k
      subst i
      exact h.2.1
    filter_upwards [print,e,ready] with j h u v
    exact d.gilt h u ⟨v,on,z.sound c j,z.tray c j⟩ _

lemma Binding.across (r : z.Binding b c) (y : Book (x.stay c e) b)
    (h : ∀ᶠ j in V.f, ∀ i, y.year ⟨j,i⟩ = r.t' j) :
    r.Across y :=
  h.mono fun j h i => y.leaf (h i) (z.trayA e j)

end
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
