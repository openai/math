module
public import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Face
public import OAI.NumberTheory.BSD.RADCOM.C06.Loop.Path
public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Shell
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar

/-!
# Skeleton for loop traces

* `Deck κ` supplies a fresh `Tile` of any kind (κ).
* `Pattern`: list of tiles disjoint-support.
* `Skeleton`: polynomial system on patterns.
* `Move`: trace step through an edge (just kind, or a tile).
* `trace`: value on lists of moves through kinds.
  On a skeleton this is well-defined by drawing disjoint, and is
  an `IsTrace` — proved in later files.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Ori
open Eul Loop

class Shapes (κ : Type*) where
  shape : κ → Shape

open Shapes

/-- Supply of fresh tiles of any kind. -/
class Deck (κ : Type*) extends Shapes κ where
  Seats : κ → Type
  face (k : κ) : Seats k → Face
  shape_face (k i) : (face k i).shape = shape k
  fresh (k : κ) (s : Finset ℕ) : ∃ i, Disjoint (face k i).supp s

/-- Tile = kind placed at one seat. -/
structure Tile (κ : Type*) [Deck κ] where
  kind : κ
  seat : Deck.Seats kind

variable {κ : Type*}

section
variable [Deck κ]

instance : Shapes (Tile κ) where
  shape x := shape x.kind

namespace Tile

@[simp] lemma shape_eq (x : Tile κ) : shape x = shape x.kind := rfl

def face (x : Tile κ) : Face := Deck.face x.kind x.seat
abbrev supp (x : Tile κ) : Finset ℕ := x.face.supp

lemma shape_face (x : Tile κ) : x.face.shape = shape x.kind :=
  Deck.shape_face ..

@[simp] lemma color_a (x : Tile κ) : color x.face.a = (shape x.kind).src :=
  congrArg Shape.src x.shape_face

@[simp] lemma color_b (x : Tile κ) : color x.face.b = (shape x.kind).tgt :=
  congrArg Shape.tgt x.shape_face

lemma fresh (k : κ) (s : Finset ℕ) :
    ∃ x : Tile κ, x.kind = k ∧ Disjoint x.supp s := by
  obtain ⟨i,hi⟩ := Deck.fresh k s
  exact ⟨⟨k,i⟩,rfl,hi⟩

end Tile

/-- Combined footprint. -/
def foot : List (Tile κ) → Finset ℕ
  | [] => ∅
  | x :: l => x.supp ∪ foot l

/-- A list of tiles disjoint-support. -/
def Pattern (l : List (Tile κ)) : Prop :=
  l.Pairwise (fun x y => Disjoint x.supp y.supp)

@[simp] lemma foot_nil : foot ([] : List (Tile κ)) = ∅ := rfl

@[simp] lemma foot_cons (x : Tile κ) (l) : foot (x::l) = x.supp ∪ foot l := rfl

@[simp] lemma foot_append (l m : List (Tile κ)) : foot (l ++ m) = foot l ∪ foot m := by
  induction l <;> simp_all [Finset.union_assoc]

lemma mem_foot {l : List (Tile κ)} {i} : i ∈ foot l ↔ ∃ x ∈ l, i ∈ x.supp := by
  induction l <;> simp_all

section
variable {l m : List (Tile κ)}

lemma foot_perm (p : l.Perm m) : foot l = foot m := by
  ext; simp [mem_foot,p.mem_iff]

lemma supp_subset {x : Tile κ} (h : x ∈ l) : x.supp ⊆ foot l :=
  fun _ hi => mem_foot.mpr ⟨x,h,hi⟩

lemma disjoint_foot_left {s} : Disjoint (foot l) s ↔ ∀ x ∈ l, Disjoint x.supp s := by
  induction l <;> simp_all

lemma disjoint_foot_right {s} : Disjoint s (foot l) ↔ ∀ x ∈ l, Disjoint s x.supp := by
  induction l <;> simp_all

@[simp] lemma pattern_nil : Pattern ([] : List (Tile κ)) := by simp [Pattern]

@[simp] lemma pattern_cons {x} :
    Pattern (x::l) ↔ Disjoint x.supp (foot l) ∧ Pattern l := by
  rw [disjoint_foot_right]; exact List.pairwise_cons

lemma pattern_append :
    Pattern (l ++ m) ↔ Pattern l ∧ Pattern m ∧ Disjoint (foot l) (foot m) := by
  rw [disjoint_foot_left]; simp only [disjoint_foot_right]
  exact List.pairwise_append

lemma Pattern.perm (p : l.Perm m) (h : Pattern l) : Pattern m := by
  unfold Pattern at *
  rw [← p.pairwise_iff]
  · exact h
  · exact fun d => d.symm

end

abbrev Page (κ : Type*) [Deck κ] := List (Tile κ) → Poly (HMat ℕ)

/-- Polynomial system on patterns. -/
structure Skeleton (P : Page κ) : Prop where
  shell {l} : Pattern l → (P l).Shell (foot l)
  sunny {l} : Pattern l → (P l).Sunny 0
  perm {l m} : Pattern l → l.Perm m → P l = P m
  change {e f l} : Pattern (e::l) → Pattern (f::l) → Disjoint e.supp f.supp →
    e.kind = f.kind →
    ∃ σ : Equiv.Perm ℕ, e.face.Maps f.face σ ∧
      (∀ x ∈ l, x.face.Maps x.face σ) ∧
      (∀ W, P (f::l) (W.ren σ) = P (e::l) W)
  split {l m} : Pattern (l++m) → ∀ {U V : HMat ℕ}, U.On (foot l) → V.On (foot m) →
    P (l++m) (U+V) = P l U * P m V
  diag (x : Tile κ) (s t : ℝ) : P [x] (x.face.diag s t) = s+t

end

/-- Mark and phase. -/
inductive Pick
  | a | b | ia | ib
  deriving DecidableEq

namespace Pick

instance : Fintype Pick :=
  ⟨{.a,.b,.ia,.ib}, by intro x; cases x <;> simp⟩

@[simp]
def axis (p : Pick) (e : Face) : ℕ :=
  match p with
  | .a | .ia => e.a
  | .b | .ib => e.b

@[simp]
def col (p : Pick) (s : Shape) : Color :=
  match p with
  | .a | .ia => s.src
  | .b | .ib => s.tgt

@[simp]
def phased : Pick → Bool
  | .a | .b => false
  | .ia | .ib => true

lemma axis_color (p : Pick) (e : Face) : color (p.axis e) = p.col e.shape := by
  cases p <;> rfl

lemma axis_mem (p : Pick) (e : Face) : p.axis e ∈ e.supp := by cases p <;> simp

/-- Multiply row by i on left. -/
abbrev _root_.OAI.NumberTheory.BSD.RADCOM.Ori.turn (x : QRow ℕ) : QRow ℕ := QMat.scalar qi * x

/-- Row picked, phase disabled for E. -/
def row (p : Pick) (e : Face) : QRow ℕ :=
  if p.phased ∧ color (p.axis e) = .M then turn (.unitRow (p.axis e))
  else .unitRow (p.axis e)

@[simp] lemma row_a (e) : a.row e = .unitRow e.a := by simp [row]
@[simp] lemma row_b (e) : b.row e = .unitRow e.b := by simp [row]
lemma row_ia {e : Face} (h : color e.a = .M) : ia.row e = turn (.unitRow e.a) := by
  simp [row,h]
lemma row_ib {e : Face} (h : color e.b = .M) : ib.row e = turn (.unitRow e.b) := by
  simp [row,h]

end Pick

/-- One step through an edge. -/
structure Move (κ : Type*) where
  edge : κ
  pin : Pick
  pout : Pick

open Moves

instance [Countable κ] : Countable (Move κ) :=
  Function.Injective.countable (f := fun x => (x.edge,x.pin,x.pout))
    (by intro x y h; cases x; cases y; cases h; rfl)

namespace Move

section
variable [Shapes κ]

instance : Moves (Move κ) where
  src m := m.pin.col (shape m.edge)
  tgt m := m.pout.col (shape m.edge)
  rv m := ⟨m.edge, m.pout, m.pin⟩
  rv_rv _ := rfl
  src_rv _ := rfl
  tgt_rv _ := rfl

@[simp] lemma edge_rv (m : Move κ) : (rv m).edge = m.edge := rfl
@[simp] lemma pin_rv (m : Move κ) : (rv m).pin = m.pout := rfl
@[simp] lemma pout_rv (m : Move κ) : (rv m).pout = m.pin := rfl

@[simp] lemma src_mk (k : κ) (i o) : src (mk k i o) = i.col (shape k) := rfl
@[simp] lemma tgt_mk (k : κ) (i o) : tgt (mk k i o) = o.col (shape k) := rfl

end

def map {κ' : Type*} (f : κ → κ') (m : Move κ) : Move κ' :=
  ⟨f m.edge,m.pin,m.pout⟩

end Move

/-- Forward step. -/
abbrev fwd (k : κ) : Move κ := ⟨k,.a,.b⟩

/-- i via input mark. -/
abbrev istep (k : κ) : Move κ := ⟨k,.a,.ia⟩

variable [Deck κ]

abbrev Mark (κ : Type*) [Deck κ] := Move (Tile κ)

namespace Move

/-- Forget placement. -/
def blue (m : Mark κ) : Move κ := m.map Tile.kind

@[simp] lemma blue_mk (e : Tile κ) (i o) : blue (mk e i o) = mk e.kind i o := rfl

@[simp] lemma blue_rv (m : Mark κ) : (rv m).blue = rv m.blue := rfl
@[simp] lemma src_blue (m : Mark κ) : src m.blue = src m := rfl
@[simp] lemma tgt_blue (m : Mark κ) : tgt m.blue = tgt m := rfl

def inRow (m : Mark κ) := m.pin.row m.edge.face
def outRow (m : Mark κ) := m.pout.row m.edge.face

@[simp] lemma inRow_mk (e : Tile κ) (i o) : inRow (mk e i o) = i.row e.face := rfl
@[simp] lemma outRow_mk (e : Tile κ) (i o) : outRow (mk e i o) = o.row e.face := rfl

@[simp] lemma inRow_rv (m : Mark κ) : (rv m).inRow = m.outRow := rfl
@[simp] lemma outRow_rv (m : Mark κ) : (rv m).outRow = m.inRow := rfl

end Move

/-- Step order as for Loop.Walk: last step first.
So this gives exposed output row of walk. -/
def upper : List (Mark κ) → QRow ℕ
  | [] => 0
  | x :: _ => x.outRow

def lower (l : List (Mark κ)) : QRow ℕ := upper (rev l)

/-- Internal brackets of path. -/
def thread : List (Mark κ) → DiffOp (HMat ℕ)
  | [] => 1
  | x :: l => if l.isEmpty then 1 else bra x.inRow (upper l) * thread l

/-- Cyclic brackets of path. -/
def necklace (l : List (Mark κ)) : DiffOp (HMat ℕ) :=
  bra (lower l) (upper l) * thread l

abbrev tiles (l : List (Mark κ)) : List (Tile κ) :=
  l.map Move.edge

abbrev blue (l : List (Mark κ)) : List (Move κ) :=
  l.map Move.blue

/-- Trace read on list of marked steps. -/
def readout (P : Page κ) (l : List (Mark κ)) : ℝ :=
  if l.isEmpty then 2 else -((necklace l • P (tiles l)) 0)

/-- Arbitrary marking of steps. -/
def draw (u : List (Move κ)) : List (Mark κ) :=
  Classical.epsilon fun l => blue l = u ∧ Pattern (tiles l)

/-- Trace on loops (formula defined also on non-loops). -/
def trace (P : Page κ) (u : List (Move κ)) : ℝ :=
  readout P (draw u)

/-- Well-defined trace on blueprint steps, satisfying skein. -/
structure Traced (P : Page κ) : Prop extends IsTrace (trace P) where
  read {l} : Pattern (tiles l) → trace P (blue l) = readout P l

example (P : Page κ) (x y z : Mark κ) :
    readout P [x,y,z] =
    -(((bra z.inRow x.outRow * (bra x.inRow y.outRow * (bra y.inRow z.outRow * 1))) •
      P [x.edge,y.edge,z.edge]) 0) := rfl

end OAI.NumberTheory.BSD.RADCOM.Ori
