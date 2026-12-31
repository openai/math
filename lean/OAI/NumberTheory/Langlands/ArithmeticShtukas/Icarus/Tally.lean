module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Cache.Estate

/-!
# D-Era price voucher concordance (per eligible endpoint pair)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac


def Interlocks {C : Ac} {X Y U V : C} (m : Mor X U) (n : Mor Y V)
    (p : Mor X X) (g : Mor X Y) (k : Mor U U) (h : Mor U V) :=
  ∃ d a, p ≫ₐ d = g ∧ k ≫ₐ a = h ∧ d ≫ₐ n = m ≫ₐ a

open Porch
open PIT Supply Place Display Alps Coat

namespace Atlas
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {B : Backdrop} [QLinear B.N]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {x : Atlas F B U V} {k : x.Voyages} {n : x.Fleet} {T : I → Tray}
variable {c : Cabin}

namespace Cache.Estate
variable {z : Cache k n T} {f : Face} {e : Bool} {w : x.spin c}
variable {s : z.Estate f c}

structure Royal (s : z.Estate f c) (e : Bool) (w : x.spin c) where
  route : (s.tour e w).Route
  shop : (s.tour e w).Shop
  porcelain : s.arena.Porcelain

abbrev Coord (s : z.Estate f c) (e) (w) := Sheet (s.tour e w).engine.N Idle

structure Seat (s : z.Estate f c) (e) (w) where
  m : Marked n c
  a : s.Coord e w
  sold : (s.tour e w).Sold m.right a

namespace Seat
variable (u v : s.Seat e w)

abbrev objD := z.guest f (x.epi e w) |>.obj u.m.right
abbrev objA := (s.tour e w).reader.obj u.a
abbrev Fee := MX (s.tour e w).engine u.a.box v.a.box

variable {u v} (g : u.Fee v)

abbrev lease := (s.tour e w).aLease u.a v.a g
abbrev ink := (s.tour e w).reader.map u.a v.a g
abbrev score := s.score e w u.m.right.box v.m.right.box g

end Seat

variable {u v : s.Seat e w} {r : z.Receipt (x.epi e w)}
variable {g : u.Fee v} {p : u.Fee u} {o : u.m.old v.m}

def PrizeA (r : z.Receipt (x.epi e w)) (o : u.m.old v.m) (p : u.Fee u) (g : u.Fee v) :=
  ∃ (i : IsoA (z.vault (x.epi e w) u.m.right.box) (z.vault (x.epi e w) u.m.right.box)), ∃ j,
    z.ReadsA e w (Seat.score p) i.hom ∧ z.ReadsA e w (Seat.score g) (i.hom ≫ₐ j) ∧
    (r.under u.m).Square (r.under v.m) j (r.α.map (mapO o))

namespace Royal
variable (ρ : Royal s e w)

abbrev penD (m : Marked n c) :
    Voucher ρ.route.F (z.store f (x.epi e w) m)
      (ρ.route.payD ((z.guest f (x.epi e w)).obj m.right)) :=
  ρ.route.tallyD m.right

abbrev penA (u : s.Seat e w) :
    Voucher ρ.route.F (z.store f (x.epi e w) u.m) (ρ.route.payA ρ.shop u.objA) :=
  ρ.route.tallyA ρ.porcelain ρ.shop u.sold

abbrev writesD {m m' : Marked n c} (d : m.stamp m') :=
  ρ.route.payD.map (z.ink f (x.epi e w) d)

abbrev writesA (g : u.Fee v) :=
  (ρ.route.payA ρ.shop).map (Seat.ink g)

abbrev zip (u : s.Seat e w) :=
  (ρ.penD u.m).iso (ρ.penA u)

lemma dWrite {m m' : Marked n c} {d : m.stamp m'} {j} (l : z.license f d)
    (h : z.ReadsD (x.epi e w) d j) :
    (ρ.penD m).Shows (ρ.penD m') j (ρ.writesD d) :=
  Voucher.shows_native ρ.route.exactF (Cache.score l h)

lemma aWriteRaw {j} (l : Seat.lease g)
    (h : s.Clear e w (p := u.m.right.box) (q := v.m.right.box) (g.resized _ _) j) :
    (ρ.penA u).Shows (ρ.penA v) j (ρ.writesA g) := by
  obtain ⟨a,rfl,h⟩ := h
  exact ρ.route.receiptA ρ.porcelain ρ.shop u.sold v.sold (u := a) l h

lemma aWrite {j} (l : Seat.lease g)
    (h : z.ReadsA e w (Seat.score g) j) :
    (ρ.penA u).Shows (ρ.penA v) j (ρ.writesA g) :=
  ρ.aWriteRaw l (s.clear e w (p := u.m.right.box) (q := v.m.right.box) h)

lemma dBit {m m' : Marked n c} {o : m.old m'} {d : m.stamp m'} {p : m.stamp m}
    (l : z.license f p) (k : z.license f d) (h : r.Prize o p d) :
    Bit (r.under m) (r.under m') (ρ.penD m) (ρ.penD m')
      (r.α.map (mapO o)) (ρ.writesD p) (ρ.writesD d) := by
  obtain ⟨_,_,i,j,u⟩ := h
  exact ⟨_,_,ρ.dWrite l i,ρ.dWrite k j,u⟩

lemma aBit (l : Seat.lease p) (k : Seat.lease g) (h : PrizeA r o p g) :
    Bit (r.under u.m) (r.under v.m) (ρ.penA u) (ρ.penA v)
      (r.α.map (mapO o)) (ρ.writesA p) (ρ.writesA g) := by
  obtain ⟨_,_,i,j,u⟩ := h
  exact ⟨_,_,ρ.aWrite l i,ρ.aWrite k j,u⟩

lemma link {q : u.m.stamp u.m} {d : u.m.stamp v.m}
    (a : z.Open f u.m) (b : z.Open f v.m)
    (l : z.license f q) (k : z.license f d) (h : r.Prize o q d)
    (l' : Seat.lease p) (k' : Seat.lease g) (h' : PrizeA r o p g) :
    Interlocks (ρ.zip u).hom (ρ.zip v).hom
      (ρ.writesD q) (ρ.writesD d) (ρ.writesA p) (ρ.writesA g) :=
  Zip.concord (r.zip a) (r.zip b) (ρ.dBit l k h) (ρ.aBit l' k' h')

end Royal
end Cache.Estate
end Atlas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
