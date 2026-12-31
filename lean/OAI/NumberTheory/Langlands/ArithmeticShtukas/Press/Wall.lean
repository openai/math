module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Basic
public import OAI.NumberTheory.Langlands.Stock.Exterior
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Wallpaper moves

An exterior product on a stock acts on any plate with a staff and
a composition operation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Press

open Filter
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {W : Stock K S} {Y : Type}
  {P : Plate K Y}

open Fock Stock

variable {L : Type} {p : Print W P L} (s : Staff W P) (c : P.Chain)

/-- Pair a wire arrow on the left. -/
def Staff.send (q : Tandem S) {A B} (f : W.arr A B) {u v} (e : P.edge u v) :
    P.edge (u.lay A) (v.lay B) :=
  c.seq (s.emit u.y (W.A.wr (W.stored.move q.l f) u.X))
    (s.lay B (s.move q.r e))

theorem Staff.Clear.send [Preorder L] {s : Staff W P} {c : P.Chain}
    (h : s.Clear p) (hc : c.Clear p)
    (q : Tandem S) {A B} (f : W.arr A B) {u v} (e : P.edge u v) :
    ∀ᶠ i in atTop,
      p.stroke (s.send c q f e) i ≫ₐ W.F.map (p.flat B v i).hom =
        W.F.map (p.flat A u i).hom ≫ₐ W.join q f (p.stroke e i) := by
  unfold Staff.send
  let g := W.A.wr (W.stored.move q.l f) u.X
  filter_upwards [h.move q.r e, h.lay B (s.move q.r e), h.emit u.y g,
    hc (s.emit u.y g) (s.lay B (s.move q.r e))] with i hm hl he hq
  rw [hq, Mor.seq_assoc, hl, hm, he]
  rw [raₐ% W.A.wr_assoc]
  rfl

variable {tick : L → L → Type} (t : p.Clock tick)

@[instance_reducible]
def Print.Clock.wallpaper : Wallpaper W.wired P.edge tick where
  row u i := W.on (p.row u i)
  here e i := p.stroke e i
  line u _ _ r := W.on.map (t.row u r)

@[instance_reducible]
def Staff.wall (q : Tandem S) : t.wallpaper.Move (W.pair q) where
  dest a u := u.lay (W.off a)
  send f := s.send c q (W.realize.map f)
  cmp a u i := W.on.map (p.flat (W.off a) u i).inv

/-- Transpose an equality of squares with changed vertical identifications. -/
private theorem flip {C : Ac} {A B A' B' : C} (d : IsoA A A') (e : IsoA B B')
    (f : Mor A B) (g : Mor A' B') (h : f ≫ₐ e.hom = d.hom ≫ₐ g) :
    g ≫ₐ e.inv = d.inv ≫ₐ f := by
  apply e.hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, e.inv_hom, Mor.seq_aid, Mor.seq_assoc, h, raₐ% d.inv_hom]

private theorem line (q : Tandem S) (A) (u) {i j} (r : tick i j) :
    W.F.map (t.row (u.lay A) r) ≫ₐ W.F.map (p.flat A u j).hom =
      W.F.map (p.flat A u i).hom ≫ₐ
        W.join q (aid (W.F A)) (W.F.map (t.row u r)) := by
  rw [← W.F.map_aid, W.join_passive, ← W.F.map_seq, ← W.F.map_seq]
  apply congrArg
  simpa only [tMap_aid] using! tAssoc_nat (aid A) (aid u.X) (t.line u.y r)

variable [Preorder L] [Nonempty L] {s c}

theorem Staff.Clear.valid (h : s.Clear p) (hc : c.Clear p) (q : Tandem S) :
    (s.wall c t q).Valid where
  isIso a u := Eventually.of_forall fun i =>
    W.on.map_isIso (p.flat (W.off a) u i).inv_isIso
  line a u := by
    refine ⟨Classical.ofNonempty, ?_⟩
    intro i j _ _ r
    exact flip (W.F.iso (p.flat (W.off a) u i)) (W.F.iso (p.flat (W.off a) u j))
      _ _ (line t q (W.off a) u r)
  send {a b u v} f e := by
    filter_upwards [h.send hc q (W.realize.map f) e] with i hi
    exact flip (W.F.iso (p.flat (W.off a) u i)) (W.F.iso (p.flat (W.off b) v i)) _ _ hi

private theorem pent (A B X Z : K) :
    (tAssoc (A ⊗ₒ B) X Z).inv ≫ₐ (tAssoc A B X).hom ▷ₐ Z =
    (tAssoc A B (X ⊗ₒ Z)).hom ≫ₐ A ◁ₐ (tAssoc B X Z).inv ≫ₐ
      (tAssoc A (B ⊗ₒ X) Z).inv := by
  apply (tAssoc A (B ⊗ₒ X) Z).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
  have h : (A ◁ₐ (tAssoc B X Z).hom).IsIso := (tLeft A).map_isIso (tAssoc B X Z).hom_isIso
  apply h.cancel_right.mp
  simp only [Mor.seq_assoc]
  rw [tPentagon, raₐ% (tAssoc (A ⊗ₒ B) X Z).inv_hom,
    ← wl_seq, (tAssoc B X Z).inv_hom, tMap_aid, Mor.seq_aid]

omit [Nonempty L] in
private theorem assoc (h : s.Clear p) (q : Tandem S) (A B : K) (u : Cell K Y) :
    ∃ e : P.edge (u.lay (A ⊗ₒ B)) ((u.lay B).lay A), ∀ᶠ i in atTop,
      W.F.map (p.flat (A ⊗ₒ B) u i).inv ≫ₐ p.stroke e i =
        W.F.map (tAssoc A B (p.row u i)).hom ≫ₐ
          W.join q (aid (W.F A)) (W.F.map (p.flat B u i).inv) ≫ₐ
          W.F.map (p.flat A (u.lay B) i).inv := by
  refine ⟨s.emit u.y (W.F.map (tAssoc A B u.X).hom), ?_⟩
  filter_upwards [h.emit u.y (W.F.map (tAssoc A B u.X).hom)] with i hi
  rw [hi, Active.wr_passive, ← W.F.map_aid, W.join_passive]
  simp only [← W.F.map_seq]
  exact congrArg W.F.map (pent A B u.X (p.page u.y i))

theorem Staff.Clear.compatible (h : s.Clear p) (hc : c.Clear p) (E : Exterior S) :
    Wallpaper.Compatible (W.exteriorSym E) (s.wall c t) where
  valid := h.valid t hc
  assoc _ _ _ q := fun a b u => assoc h (E.tag q) (W.off a) (W.off b) u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Press
