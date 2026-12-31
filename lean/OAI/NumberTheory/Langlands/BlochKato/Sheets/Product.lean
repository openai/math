module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stage

/-!
# Independent product of programs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory Topology Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q U : Part E}

lemma Stencil.Cross.avg {S T : Stencil E} (k : S.Cross T)
    (f : S.I → ℝ) (g : T.I → ℝ) :
    k.pair.avg (fun i => f i.1 + g i.2) = S.avg f + T.avg g :=
  (k.pair.avg_add _ _).trans (congrArg₂ (· + ·) (k.left.move f) (k.right.move g))

variable (w : P.Connect Q U) {H : Set (PhasePair G p)}

lemma Mappe.product_original (a : Mappe P (Nib B)) (b : Mappe Q (Nib B))
    (z : PhasePair G p) (s : m.Index) :
    (Mappe.product w a b).original z s =
      Mappe.product w (a.original z s) (b.original z s) :=
  mark (fun _ => Nib.add ..)

lemma Mappe.product_mean (a : Mappe P ℝ) (b : Mappe Q ℝ) :
    (Mappe.product w a b).mean = a.mean + b.mean :=
  (w.cross a.ok b.ok).avg ..

namespace Stage

variable (a : Stage B p m P) (b : Stage B p m Q)

def product : Stage B p m U where
  d := Mappe.product w a.d b.d
  h z i := a.h z i.1 + b.h z i.2
  c z i := a.c z i.1 + b.c z i.2

lemma product_diff (z i) :
    (product w a b).diff z i = a.diff z i.1 + b.diff z i.2 :=
  add_sub_add_comm ..

lemma product_val (z s i) :
    ((product w a b).color z s).val i = (a.color z s).val i.1 + (b.color z s).val i.2 := by
  dsimp only [color]
  erw [product_diff, Pi.add_apply]
  dsimp only [product,Mappe.product]
  rw [Nib.add,add_sub_add_comm]

lemma product_color (z s) :
    (product w a b).color z s = Mappe.product w (a.color z s) (b.color z s) :=
  mark (product_val w a b z s)

lemma product_price (z) (c : ∀ s, b.S.avg (fun i => b.h z i s) = 0) :
    Tale.price (product w a b).h z = Tale.price a.h z + Tale.price b.h z := by
  change (w.cross a.d.ok b.d.ok).pair.avg
    (fun i => ‖tune m (a.h z i.1 + b.h z i.2)‖^2) = _
  erw [w.avg_pair a.d.ok b.d.ok]
  simp only [map_add, Stencil.center_add c, Stencil.avg_add, Stencil.avg_const]
  rfl

variable {a b}

lemma Valid.product (v : a.Valid H) (u : b.Valid H) :
    (product w a b).Valid H where
  const l := congrArg₂ (· + ·) (v.const l.1) (u.const l.2)
  mono z hz _ _ l := by
    rw [product_diff, product_diff]
    exact add_le_add (v.mono z hz l.1) (u.mono z hz l.2)
  light i s := (v.light i.1 s).add (u.light i.2 s)
  cash i s := (v.cash i.1 s).add (u.cash i.2 s)

variable {a' : Stage B p m P} {b' : Stage B p m Q}

def pairDoor (d : a.Door a') (e : b.Door b') : (product w a b).Door (product w a' b') where
  wall := product w d.wall e.wall
  left := d.left.pair e.left (w.cross a.d.ok b.d.ok) (w.cross d.wall.d.ok e.wall.d.ok)
  right := d.right.pair e.right (w.cross a'.d.ok b'.d.ok) (w.cross d.wall.d.ok e.wall.d.ok)

set_option backward.isDefEq.respectTransparency.types false in
lemma Door.Valid.product {d : a.Door a'} {e : b.Door b'} {r}
    (v : d.Valid H r) (u : e.Valid H r) :
    (pairDoor w d e).Valid H r where
  wall := v.wall.product w u.wall
  enlarge i := add_le_add (v.enlarge i.1) (u.enlarge i.2)
  new j := congrArg₂ (· + ·) (v.new j.1) (u.new j.2)
  old z hz i := congrArg₂ (· + ·) (v.old z hz i.1) (u.old z hz i.2)
  reach z hz i s := by
    dsimp only [pairDoor]
    rw [product_val,product_val]
    exact add_le_add (v.reach z hz i.1 s) (u.reach z hz i.2 s)
  exact z hz j := congrArg₂ (· + ·) (v.exact z hz j.1) (u.exact z hz j.2)
  shrink z hz j := add_le_add (v.shrink z hz j.1) (u.shrink z hz j.2)
  stop z hz j s l := congrArg₂ (· + ·) (v.stop z hz j.1 s l) (u.stop z hz j.2 s l)
  linear z hz j := (v.linear z hz j.1).add (u.linear z hz j.2)

end Stage

lemma Tale.Runs.product {a : Tale B p m P} {b : Tale B p m Q}
    (x : a.Runs H) (y : b.Runs H) :
    (product w a b).Runs H := by
  obtain ⟨A,v⟩ := x
  obtain ⟨C,u⟩ := y
  let k := w.cross A.first.d.ok C.first.d.ok
  exact ⟨⟨fun s => Stage.product w (A.up s) (C.up s)⟩, {
    valid s := (v.valid s).product w (u.valid s)
    door r :=
      let ⟨_,vd⟩ := v.door r
      let ⟨_,ud⟩ := u.door r
      ⟨_,vd.product w ud⟩
    start := congrArg₂ (Mappe.product w) v.start u.start
    color z hz s := (Stage.product_color w _ _ _ _).trans
      (congrArg₂ (Mappe.product w) (v.color z hz s) (u.color z hz s))
    twice z hz := (Stage.product_price w A.last C.last z (u.center z hz)).trans
      (congrArg₂ (· + ·) (v.twice z hz) (u.twice z hz))
    split := k.split v.split u.split
    init z hz i := (congrArg₂ (· + ·) (v.init z hz i.1) (u.init z hz i.2)).trans (zero_add 0)
    center z hz s := ((w.cross A.last.d.ok C.last.d.ok).avg _ _).trans
      ((congrArg₂ (· + ·) (v.center z hz s) (u.center z hz s)).trans (zero_add 0))
    mean z hz s := by
      simp only [Tale.product,Mappe.product_original,Mappe.product_mean,v.mean z hz,u.mean z hz]
  }⟩

end OAI.NumberTheory.Langlands.BlochKato.Sheets
