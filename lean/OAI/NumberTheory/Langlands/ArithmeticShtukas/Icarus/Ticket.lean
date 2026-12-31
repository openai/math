module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Chrome
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
public import OAI.NumberTheory.Langlands.LatticeModifications.Shank

/-!
# Packet geometry used to orient static navigation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open Filter LatticeModifications
open scoped Ac

open Supply PIT

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable {x : Costume E S} {r : S.Record} {T : Tray}
variable {X Y Z : K}

abbrev Bead (K : Ac.{0}) := Atom K Grade

abbrev Pattern (K : Ac.{0}) := Pkt K Grade

/-- Issue by labeling each slot. -/
structure Ticket (x : Costume E S) (P : Pattern K) where
  tab (t : P.idx) : Tab x (P.term t).aux

abbrev Tab.face (a : Tab x X) (g : Grade) : Bead x.B.N := ⟨g,a.aux⟩

abbrev Engraving (E : Costumer K) (T : Tray) := Mat (sky E T) (Active.id K)

namespace Ticket

variable {P Q R : Pattern K}

abbrev single {u : Bead K} (a : Tab x u.aux) : Ticket x (.single u) :=
  ⟨fun _ => a⟩

abbrev unit (x : Costume E S) : Ticket x (.unit ..) :=
  single (Tab.one x)

abbrev wire (x : Costume E S) (u : Bead K) : Ticket x (.single u) :=
  single (Tab.pure x _)

variable (p : Ticket x P) (q : Ticket x Q)

abbrev pair : Ticket x (P.mul Q) :=
  ⟨fun t => (p.tab t.1).pair (q.tab t.2)⟩

abbrev pkt : Pattern x.B.N := ⟨P.idx, fun t => (p.tab t).face (P.term t).g⟩

abbrev line (r : S.Record) := Mat (x.gear r) x.B.A p.pkt q.pkt

abbrev belt (T : Tray) := Mat (x.backdrop T) x.B.A p.pkt q.pkt

abbrev stamp (f : Engraving E T P Q) : p.belt q T :=
  fun t s => (p.tab t).stamp (q.tab s) (f.at t s)

end Ticket

variable {P Q R : Pattern K}

def Match (j : x.Jacket r T) (p : Ticket x P) (q : Ticket x Q)
    (f : Engraving E T P Q) (m : p.line q r) : Prop :=
  ∀ t s, Chrome j (p.tab t) (q.tab s) (f.at t s) (m.at t s)

namespace Match

variable {j : x.Jacket r T} {p : Ticket x P} {q : Ticket x Q}
    {f : Engraving E T P Q} {m : p.line q r} (h : Match j p q f m)
include h

lemma wl (u : Ticket x R) : Match j (u.pair p) (u.pair q) (f.wl R) (m.wl u.pkt) := by
  rintro ⟨i,t⟩ ⟨k,s⟩
  by_cases e : i = k
  · subst k
    erw [Mat.wl_same, Mat.wl_same m u.pkt]
    exact ((h t s).whiskL (u.tab i)).regrade _
  · erw [Mat.wl_ne f R _ _ e, Mat.wl_ne m u.pkt _ _ e]
    exact Chrome.zero ..

end Match

/-- Wrapper around a bead: stamp on the left, navigation context on the right. -/
structure Lapel (K : Ac.{0}) where
  L : Pattern K
  R : Pattern K

namespace Lapel

open CategoryTheory.Langlands

variable (l : Lapel K)
abbrev pkt (u : Bead K) := (l.L.mul (.single u)).mul l.R
abbrev ids := Fidx.prod (Fidx.prod l.L.idx .one) l.R.idx

structure Wear (x : Costume E S) where
  lft : Ticket x l.L
  rgt : Ticket x l.R

namespace Wear
variable {l} (w : l.Wear x)
abbrev first (u : Bead K) := w.lft.pair (.wire x u)
abbrev onBead (u : Bead K) : Ticket x (l.pkt u) := (w.first u).pair w.rgt

variable {u t : Bead K} {G : Graded x.B.N Grade}
abbrev wrap (m : Ent G x.B.A (x.atom u) (x.atom t)) :
    Mat G x.B.A (w.onBead u).pkt (w.onBead t).pkt :=
  (Mat.wl (p := .single (x.atom u)) (q := .single (x.atom t)) w.lft.pkt (fun _ _ => m)).wr w.rgt.pkt

variable (m : Ent G x.B.A (x.atom u) (x.atom t))
abbrev lbead (z : l.ids) := w.lft.pkt.term z.1.1
abbrev rbead (z : l.ids) := w.rgt.pkt.term z.2

lemma diag (z : l.ids) :
    (w.wrap m).at z z = (m.wl (w.lbead z)).wr (w.rbead z) := by
  rcases z with ⟨⟨i,_⟩,s⟩
  unfold wrap
  erw [Mat.wr_same, Mat.wl_same]
  rfl

lemma off {y z : l.ids} (ne : y ≠ z) :
    (w.wrap m).at y z = 0 := by
  rcases y with ⟨⟨i,_⟩,s⟩
  rcases z with ⟨⟨a,_⟩,b⟩
  unfold wrap
  by_cases hs : s=b
  · subst b
    have hi : i ≠ a := by rintro rfl; exact ne rfl
    erw [Mat.wr_same, Mat.wl_ne _ w.lft.pkt _ _ hi, Ent.wr_zero]
  · erw [Mat.wr_ne _ w.rgt.pkt _ _ hs]

end Wear
end Lapel

/-! Recording represented lifts on packets. -/

def Masks (j : x.Jacket r T) (d : ink x) (p : Ticket x P) (q : Ticket x Q)
    (m : p.line q r) (a : p.belt q T) : Prop :=
  ∀ i k, j.coat.Rep (m.at i k) (a.at i k) ∧ d.ok (a.at i k).arr

lemma Match.masks {j : x.Jacket r T} {p : Ticket x P} {q : Ticket x Q}
    {f : Engraving E T P Q} {m : p.line q r} (h : Match j p q f m)
    {d : ink x} (s : Still x d) : Masks j d p q m (p.stamp q f) :=
  fun i k => ⟨h i k,
    ((p.tab i).traced ((q.tab k).bed T _) (f.at i k).arr).admits s⟩

lemma ok_regrade {G : Graded x.B.N Grade} {X Y}
    {d : ink x} {g k : Grade} (a : Car G x.B.A g X Y) (h : d.ok a.arr) (e : g=k) :
    d.ok (a.regrade e).arr := by subst k; exact h

lemma Lapel.Wear.masks {l : Lapel K} (w : l.Wear x)
    (j : x.Jacket r T) (d : j.coat.Ink x.B.A)
    {u t : Bead K}
    {m : x.entry r u t} {a : Ent (x.backdrop T) x.B.A (x.atom u) (x.atom t)}
    (rep : j.coat.Rep m a) (ok : d.ok a.arr) :
    Masks j d.toMedium (w.onBead u) (w.onBead t) (w.wrap m) (w.wrap a) := by
  intro i k
  by_cases e : (i : l.ids) = k
  · subst k
    rw [w.diag, w.diag]
    refine ⟨(((rep.whiskL _).regrade _).whiskR _).regrade _,?_⟩
    exact ok_regrade _ (d.whiskR (ok_regrade _ (d.whiskL ok _) _) _) _
  · rw [w.off _ e, w.off _ e]
    exact ⟨j.coat.zero, d.zero⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
