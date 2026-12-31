module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Prism
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Address
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Margin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Platform

/-!
# Zipping a path of plates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory Emission DG

section
variable {C : Ac} {X Y X' Y' : C}

abbrev cat (s : IsoA X X') : X ≅ X' := ⟨s.hom,s.inv,s.hom_inv,s.inv_hom⟩

lemma cat_iso {p : Mor X X} (h : p.IsIso) : @IsIso _ _ X X p :=
  ⟨by obtain ⟨g,u,v⟩ := h; exact ⟨g,u,v⟩⟩

def natural (f : Mor X Y) (s : IsoA X X') (t : IsoA Y Y') (g : Mor X' Y') :=
  f ≫ₐ t.hom = s.hom ≫ₐ g

def frame (f : Mor X Y) (s : IsoA X X') (t : IsoA Y Y') (p : Mor X' X') (g : Mor X' Y') :=
  p.IsIso ∧ (p ≫ₐ s.inv ≫ₐ f ≫ₐ t.hom = g)

lemma cat_frame {f : Mor X Y} {s : IsoA X X'} {t : IsoA Y Y'}
    {p : Mor X' X'} {g : Mor X' Y'} (a : frame f s t p g) :
    @IsIso _ _ X' X' p ∧ Fraction (X := X) (Y := Y) f (cat s) (cat t) p g :=
  ⟨cat_iso a.1,a.2⟩

end

open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

abbrev plot (x : Atlas F B U V) (f) :=
  (x.old.years.stage U).bill f x.old.recs

namespace Cache
variable (z : Cache k n T) (f : Face) (w : x.ways c)

abbrev lawn := ((z.raw c).platform x.valid V f (x.rise c).W₀ w).full

variable {b : Tablet}

structure Gentle (o : Tablet.Book x.old b) : Prop where
  live (i a) : (o.count.roll (x.plot f)).live i a →
    x.eyesO.Bounded (x.till f) (o.count.plate (x.plot f) i a).box

structure Lush (d : Tablet.Book (x.ship n c) b) : Prop where
  whole (i a) : (d.count.roll (z.lawn f w)).live i a →
    z.Whole f (d.count.plate (z.lawn f w) i a)
  nav (i) {a a' : b.line} (g : a ⟶ a') :
    (d.count.roll (z.lawn f w)).live i a →
    (d.count.roll (z.lawn f w)).live i a' →
    (z.booth f c).License (d.count.plate (z.lawn f w) i a)
      (d.count.plate (z.lawn f w) i a') (d.count.nav _ i g)
  stroke {i j} (e : (z.lawn f w).seeds.edge i j) (a) :
    (d.count.roll (z.lawn f w)).live i a →
    (d.count.roll (z.lawn f w)).live j a →
    (z.booth f c).License (d.count.plate (z.lawn f w) i a)
      (d.count.plate (z.lawn f w) j a) (d.count.stroke _ e a)

variable {z f} [Horizon]
namespace Patron
variable (m : z.Patron f)

abbrev oid (i : x.Guest f) (t : Idle) : (x.plot f).seeds.Obj :=
  (x.gate f).obj (i,t)

abbrev did (i : x.Guest f) (t : Idle) : (z.lawn f w).seeds.Obj :=
  (m.vertex c i,t)

variable (h : z.Binding b c)

abbrev oplate (i : x.Guest f) (t : Idle) (a) :=
  h.old.count.plate (x.plot f) (oid i t) a

abbrev dplate (i : x.Guest f) (t : Idle) (a) :=
  h.d.count.plate (z.lawn f w) (m.did w i t) a

abbrev lawnmark (i : x.Guest f) (t : Idle) (a : b.line) : Marked n c :=
  ⟨h.row a,i,(oplate h i t a).tag,(m.dplate w h i t a).tag⟩

abbrev navO {a a' : b.line} (i : x.Guest f) (t) (g : a ⟶ a') :=
  h.old.count.nav (x.plot f) (oid i t) g
abbrev navD {a a' : b.line} (i) (t) (g : a ⟶ a') :=
  h.d.count.nav (z.lawn f w) (m.did w i t) g
abbrev edgeO {i j : x.Guest f} {t t'} (e : (x.Ledger f).edge (i,t) (j,t')) (a) :=
  h.old.count.stroke (x.plot f) ((x.gate f).map e) a
abbrev edgeD {i j} {t t'} (e : (z.lawn f w).seeds.edge (m.did w i t) (m.did w j t')) (a) :=
  h.d.count.stroke (z.lawn f w) e a

def Near (i : x.Guest f) (t) (a) :=
  (h.old.count.roll (x.plot f)).live (oid i t) a ∧
  (h.d.count.roll (z.lawn f w)).live (m.did w i t) a

structure Day : Prop where
  gentle : Gentle f h.old
  lush : z.Lush f w h.d

variable {w} (s : clear x) (r : z.Receipt w)
variable {m h} {i j : x.Guest f} {t t' : Idle} {a a' : b.line}
variable (d : Day w (f := f) h)

include d

lemma Near.warm (q : m.Near w h i t a) :
    glow f (m.lawnmark w h i t a) :=
  d.gentle.live (oid i t) a q.1

lemma Near.rain (q : m.Near w h i t a) :
    z.Open f (m.lawnmark w h i t a) :=
  d.lush.whole (m.did w i t) a q.2

abbrev seat (q : m.Near w h i t a) :=
  r.cod s (q.warm d) (q.rain d)

variable {s r}

lemma glide {o : (m.lawnmark w h i t a).old (m.lawnmark w h j t' a')}
    {p : (m.lawnmark w h i t a).stamp (m.lawnmark w h j t' a')}
    (u : m.Near w h i t a) (v : m.Near w h j t' a')
    (sale : r.Pays)
    (license : z.license f p)
    (mark : (h.row a).Matches (a := i) (b := j) (h.row a') z o p) :
    natural (r.arrow s o) (seat s r d u) (seat s r d v) (z.ink f w p) :=
  r.beat s (u.warm d) (u.rain d) (v.warm d) (v.rain d) o sale license mark

variable (w h)

abbrev day.O (s : clear x) (r : z.Receipt w) (h : z.Binding b c) (f) :=
  ((h.old.count.roll (x.plot f)).pre (x.gate f)).post (r.money s).inRoll

abbrev day.D (f) :=
  h.d.count.roll (z.lawn f w)

variable {w h}


variable (s r) in
abbrev pulse (u : m.Near w h i t a) :
    (day.O w s r h f).obj (i,t) a ≅ (day.D w h f).obj (m.did w i t) a :=
  cat (seat s r d u)

abbrev verO (i : x.Guest f) (g : (mapKey f).edge t t') :
    (x.Ledger f).edge (i,t) (i,t') :=
  Graph.BoxEdge.vertical (G := x.den f) i g

abbrev verD (m : z.Patron f) (w : x.ways c)
    (i) (g : (mapKey f).edge t t') :
    (z.lawn f w).seeds.edge (m.did w i t) (m.did w i t') :=
  .vertical _ g

lemma nav_step (u : m.Near w h i t a) (v : m.Near w h i t a')
    (sale : r.Pays) (g : a ⟶ a') :
    (day.O w s r h f).map (i,t) g ≫ (pulse s r d v).hom =
      (pulse s r d u).hom ≫ (day.D w h f).map (m.did w i t) g :=
  glide (o := navO h i t g) (p := m.navD w h i t g) (s := s) d u v sale
    (d.lush.nav (m.did w i t) g u.2 v.2) (h.nav g i)

lemma ver_step (u : m.Near w h i t a) (v : m.Near w h i t' a)
    (sale : r.Pays) (g : (mapKey f).edge t t') :
    (day.O w s r h f).stroke (verO i g) a ≫ (pulse s r d v).hom =
      (pulse s r d u).hom ≫
      (day.D w h f).stroke (m.verD w i g) a :=
  glide (s := s) d u v
    (o := edgeO h (verO i g) a)
    (p := m.edgeD w h (m.verD w i g) a)
    sale (d.lush.stroke (m.verD w i g) a u.2 v.2) (h.hatchMatch a i)

abbrev horO (g : Index i j) (t) : (x.Ledger f).edge (i,t) (j,t) :=
  .horizontal g _

abbrev horD (m : z.Patron f) (w : x.ways c)
    (g : (z.grove f c).edge (m.vertex c i) (m.vertex c j)) (t) :
    (z.lawn f w).seeds.edge (m.did w i t) (m.did w j t) :=
  .horizontal g _

variable {g : Index i j} {p : DPost n c i j}

omit d in
lemma prize (a) (t) (sale : r.Pays) (b : m.accepts g p) :
    r.Prize (m := m.lawnmark w h i t a) (m' := m.lawnmark w h j t a)
      (edgeO h (horO g t) a)
      (m.edgeD w h (m.horD w (m.peg b) t) a)
      (m.edgeD w h (m.horD w (m.num b) t) a) :=
  sale.pg (h.row a) (edge g) (edgeO h (horO g t) a) p _ _
    (m.written b).2.2 (h.oldStroke a (edge g)) (h.strokesD a p)

lemma hor_step (u : m.Near w h i t a) (v : m.Near w h j t a)
    (sale : r.Pays) (b : m.accepts g p) :
    IsIso ((day.D w h f).stroke (m.horD w (m.peg b) t) a) ∧
      Fraction ((day.O w s r h f).stroke (horO g t) a)
        (pulse s r d u) (pulse s r d v)
        ((day.D w h f).stroke (m.horD w (m.peg b) t) a)
        ((day.D w h f).stroke (m.horD w (m.num b) t) a) :=
  cat_frame <| r.rhyme s (u.warm d) (u.rain d) (v.warm d) (v.rain d)
    (edgeO h (horO g t) a)
    (d.lush.stroke (m.horD w (m.peg b) t) a u.2 u.2)
    (d.lush.stroke (m.horD w (m.num b) t) a u.2 v.2)
    (prize a t sale b)

variable (m s r)

def stripes (sale : r.Pays) :
    Stripes (m.pigeon c) (day.O w s r h f) (day.D w h f) where
  iso {i t a} u := pulse s r d (m := m) (i := i) (t := t) (a := a) u
  nav {i t _ _} g u v :=
    nav_step (s := s) (m := m) (i := i) (t := t) d u v sale g
  ver {i _ _} g a u v :=
    ver_step (s := s) (m := m) (i := i) (a := a) d u v sale g
  hor g p t a u v :=
    hor_step (s := s) (m := m) (g := g) (t := t) (a := a) d u v sale p.2

end Patron
end Cache
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
