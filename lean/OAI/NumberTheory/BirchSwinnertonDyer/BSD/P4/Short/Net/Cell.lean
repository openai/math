module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Shelf
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Brush

/-!
# Cells on the grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Short.Net
open P2 SharedCat Log

variable {α I : Type} [Finite I] [LinearOrder I] {b : Budget α} {N : Net b}
variable (R : Realization) [R.World] (B : α × ℕ → AxBlock ℝ I)
variable {x y z x' y' : N.Weft I} {ps qs rs : N.Ps I}

/-- A globally acting coefficient operation. -/
structure Simple {I : Type} {a b : Wrd I} (f : WOp a b) : Prop where
  avail : f.Avail
  glob : f.Single .glob
  cost : f.cost ≤ 0

/-- A base word with action at every link. -/
structure Pattern (N : Net b) (I : Type) where
  word : α × ℕ → Wrd I
  actor (e : N.Link) (i : e.tgt.index × ℕ) :
    Brush ∅ (word (e.tgt.rr i)) (word (e.tgt.rr i))

abbrev Pattern.act (w : N.Pattern I) (e : N.Link) (i) := (w.actor e i).op

omit [Finite I] [LinearOrder I] in
lemma Pattern.simple (w : N.Pattern I) (e : N.Link) (i) : Simple (w.act e i) :=
  ⟨(w.actor e i).avail,
    fun k hk => .inl (by simpa [BrushKey] using (w.actor e i).keys k hk),
    (w.actor e i).cost.le⟩

abbrev Pattern.atPt (w : N.Pattern I) (i : N.Pt) := i.pre w.word


theorem Pattern.vote (w : N.Pattern I) (x : N.Weft I) (ps : N.Ps I)
    (e : N.Link) :
    Vote R (e.tgt.pre B) (e.tgt.see ps) (e.turn (x e.src)) (x e.tgt)
      (w:=w.atPt e.tgt) (u:=w.atPt e.tgt) (w.act e) := by
  refine ⟨fun s => ?_⟩
  have h := w.simple e s.i
  exact ⟨(h.glob.admits_glob (h.avail.ready _)).heard,
    (add_le_of_nonpos_right (map_nonpos _ h.cost)).trans
      ((plate s).monotone (x.le e))⟩

def cell (w : N.Pattern I) (x : N.Weft I) (ps : N.Ps I) :
    N.Gallery R B :=
  pack
    (fun i => seat R (i.pre B) (w.atPt i) (x i) (i.see ps))
    (fun e => (w.vote R B x ps e).arrow)

theorem visit_cell (w : N.Pattern I) (x : N.Weft I) (ps : N.Ps I) (i : N.Pt) :
    (visit i).obj (cell R B w x ps) =
      seat R (i.pre B) (w.atPt i) (x i) (i.see ps) := rfl


/-- Vertical arrows. -/
structure Ride (x : N.Weft I) (ps : N.Ps I) (y : N.Weft I) (qs : N.Ps I) : Prop where
  atPt (i : N.Pt) : Step R (i.pre B) (x i) (i.see ps) (y i) (i.see qs)

variable {R B}

namespace Ride

theorem via (h : Ride R B x ps y qs) (e : N.Link) :
    Step R (e.tgt.pre B) (e.turn (x e.src)) (e.tgt.see ps)
      (e.turn (y e.src)) (e.tgt.see qs) :=
  ⟨(Twist.reindexHom e.ss e.lift.lin).monotone' (h.atPt e.src).le,
    fun s => (h.atPt e.src).on (s.over _ _ e.ss)⟩

theorem inc (h : ∀ i, x i ≤ y i) : Ride R B x ps y ps :=
  ⟨fun i => .inc (h i)⟩

theorem sub (h : ps ⊆ qs) : Ride R B x ps x qs :=
  ⟨fun _ => .sub (List.map_subset _ h)⟩

theorem trans (h : Ride R B x ps y qs) (k : Ride R B y qs z rs) :
    Ride R B x ps z rs :=
  ⟨fun i => (h.atPt i).trans (k.atPt i)⟩

def arrow (h : Ride R B x ps y qs) (w : N.Pattern I) :
    cell R B w x ps ⟶ cell R B w y qs :=
  wrap
    (fun i => (h.atPt i).arrow (w.atPt i))
    (fun e => (w.vote R B x ps e).step (w.vote R B y qs e) (h.via e) (h.atPt e.tgt))


theorem visit_arrow (h : Ride R B x ps y qs) (w : N.Pattern I) (i : N.Pt) :
    (visit i).map (h.arrow w) = (h.atPt i).arrow (w.atPt i) := rfl

@[simp] theorem arrow_id (h : Ride R B x ps x ps) (w : N.Pattern I) :
    h.arrow w = 𝟙 _ :=
  Graph.Rep.hom_ext fun i => (h.atPt i).arrow_id (w.atPt i)

@[reassoc (attr := simp)]
theorem arrow_trans (h : Ride R B x ps y qs) (k : Ride R B y qs z rs) (w : N.Pattern I) :
    h.arrow w ≫ k.arrow w = (h.trans k).arrow w :=
  Graph.Rep.hom_ext fun i => (h.atPt i).arrow_trans (k.atPt i) (w.atPt i)

end Ride

/-- Reindex votes of a static operation along a link. -/
theorem viaVote {w u : N.Pattern I} (e : N.Link) (x y : N.Weft I)
    (f : ∀ i, WOp (w.word i) (u.word i))
    (h : Vote R (e.src.pre B) (e.src.see ps) (x e.src) (y e.src)
      (w:=w.atPt e.src) (u:=u.atPt e.src) (fun i => f (e.src.rr i))) :
    Vote R (e.tgt.pre B) (e.tgt.see ps) (e.turn (x e.src)) (e.turn (y e.src))
      (w:=w.atPt e.tgt) (u:=u.atPt e.tgt) (fun i => f (e.tgt.rr i)) :=
  ⟨fun s => h.on (s.over _ _ e.ss)⟩


variable (R B)

/-- Horizontal arrows. `compatible` will be verified via matrix tests. -/
structure Pass (ps : N.Ps I) (w u : N.Pattern I) (x y : N.Weft I)
    (f : ∀ i, WOp (w.word i) (u.word i)) : Prop where
  atPt (i : N.Pt) :
    Vote R (i.pre B) (i.see ps) (x i) (y i)
      (w:=w.atPt i) (u:=u.atPt i) (fun j => f (i.rr j))
  compatible (e : N.Link) :
    (viaVote e x y f (atPt e.src)).arrow ≫ (u.vote R B y ps e).arrow =
      (w.vote R B x ps e).arrow ≫ (atPt e.tgt).arrow

variable {R B}

namespace Pass
variable {w u : N.Pattern I} {f : ∀ i, WOp (w.word i) (u.word i)}

def arrow (h : Pass R B ps w u x y f) :
    cell R B w x ps ⟶ cell R B u y ps :=
  wrap (fun i => (h.atPt i).arrow) (fun e => h.compatible e)

theorem visit_arrow (h : Pass R B ps w u x y f) (i : N.Pt) :
    (visit i).map h.arrow = (h.atPt i).arrow := rfl

@[reassoc]
theorem ride (hp : Pass R B ps w u x y f) (hq : Pass R B qs w u x' y' f)
    (h : Ride R B x ps x' qs) (k : Ride R B y ps y' qs) :
    h.arrow w ≫ hq.arrow = hp.arrow ≫ k.arrow u :=
  Graph.Rep.hom_ext fun i =>
    (hp.atPt i).step (hq.atPt i) (h.atPt i) (k.atPt i)

end Pass
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
