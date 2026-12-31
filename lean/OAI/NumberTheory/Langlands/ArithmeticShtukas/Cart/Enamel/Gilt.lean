module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Frame

/-!
# Enamel compatibility for grids

Across an enamel rather than a lens,
requiring exact frame matching for *every* right index.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT
open scoped Ac

variable {I : Type} {B : Bench} {B' : I → Bench}
variable {R : Graded B.N Grade} {R' : ∀ i, Graded (B' i).N Grade}

namespace Enamel

open Supply Probe

variable (C : Enamel R R')

structure RackPair (J : Type) where
  ped : B.N
  ped' : ∀ i, (B' i).N
  pedCross : C.Cross ped ped'
  word : J → Tokens
  grab (w : Finset J) : Car R B.A (deg (w.biUnion word)) ped ped
  grab' (i : I) (w : Finset J) : Car (R' i) (B' i).A (deg (w.biUnion word)) (ped' i) (ped' i)
  grabRel (w : Finset J) : C.Mate pedCross pedCross (grab w) (fun i => grab' i w)

structure GridPair (n : ℕ) where
  k : ℕ
  rack : RackPair C (Keys (n+1) k)
  anchor : Tokens
  aux : B.N
  aux' : ∀ i, (B' i).N
  auxCross : C.Cross aux aux'

variable {C}

namespace RackPair

variable {J : Type} (p : RackPair C J)

@[instance_reducible] def left : Rack.Frame R J := ⟨p.ped, p.word, p.grab⟩

@[instance_reducible] def right (i : I) : Rack.Frame (R' i) J :=
  ⟨p.ped' i, p.word, p.grab' i⟩

@[instance_reducible]
def pos (w : Finset J) : C.Atom :=
  ⟨deg (w.biUnion p.word), p.ped, p.ped', p.pedCross⟩

theorem take (w g) :
    C.Mate p.pedCross p.pedCross (p.left.take w g) (fun i => (p.right i).take w g) := by
  unfold Rack.Frame.take
  dsimp only [left, right]
  by_cases e : deg (w.biUnion p.word) = g
  · simp only [dite_eq_left e]
    exact (p.grabRel w).regrade e
  · simp only [dite_eq_right e]
    exact C.zero ..

theorem walk [DecidableEq J] (w v) :
    C.EntMate (p.pos w) (p.pos v) (p.left.walk w v) (fun i => (p.right i).walk w v) :=
  p.take _ _

end RackPair

namespace GridPair

variable {n : ℕ} (p : GridPair C n)

@[instance_reducible] def left : Grid.Frame R n :=
  ⟨p.k, p.rack.left, p.anchor, p.aux⟩

@[instance_reducible] def right (i : I) : Grid.Frame (R' i) n :=
  ⟨p.k, p.rack.right i, p.anchor, p.aux' i⟩

@[instance_reducible]
def peg : C.Atom := ⟨deg p.anchor, p.aux, p.aux', p.auxCross⟩

@[instance_reducible]
def pkt (t : ℚ) : C.Pkt :=
  ⟨Grid.Box.idx n p.k t, fun u => p.peg.mul (p.rack.pos (Grid.Box.keys n _ t u))⟩

theorem path (t s v) :
    C.MatMate (p.pkt t) (p.pkt s) (p.left.path t s v) (fun i => (p.right i).path t s v) := by
  intro a b
  dsimp only [Mat.at, Grid.Frame.path, left, right]
  by_cases h : Grid.Box.Shifts n p.k (t := t) (s := s) v a b
  · simp only [ite_eq_left h]
    exact (p.rack.walk (Grid.Box.keys n _ t a) (Grid.Box.keys n _ s b)).wl p.peg
  · simp only [ite_eq_right h]
    exact .zero _ _

end GridPair

variable (C) {n : ℕ} {σ : Type} {d : σ → ℕ}

inductive GridMate : Grid.Frame R n → (∀ i, Grid.Frame (R' i) n) → Prop
  | mk (p : GridPair C n) : GridMate p.left p.right

structure AtlasMate (F : Atlas.Frame R d) (F' : ∀ i, Atlas.Frame (R' i) d) : Prop where
  origin : C.Wrapped F.origin (fun i => (F' i).origin)
  axis (a : σ) : C.GridMate (F.axis a) (fun i => (F' i).axis a)

variable {C} {G : Grid.Frame R n} {G' : ∀ i, Grid.Frame (R' i) n}

lemma GridMate.pkt (h : C.GridMate G G') (t) :
    C.Wrapped (G.pkt t) (fun i => (G' i).pkt t) := by
  obtain ⟨p⟩ := h
  exact .mk (p.pkt t)

lemma GridMate.path (h : C.GridMate G G') (t s v) :
    C.Matched (G.path t s v) (fun i => (G' i).path t s v) := by
  obtain ⟨p⟩ := h
  exact .mk (p.path t s v)

namespace AtlasMate

variable {F : Atlas.Frame R d} {F' : ∀ i, Atlas.Frame (R' i) d}
variable (h : C.AtlasMate F F') {x y : σ → ℚ}
include h

lemma pktList (l : List σ) (x) :
    C.Wrapped (F.pktList l x) (fun i => (F' i).pktList l x) := by
  induction l with
  | nil => exact h.origin
  | cons a _ ih => exact ih.mul ((h.axis a).pkt (x a))

lemma crossList (m : Monom d x y) (l : List σ) :
    C.Matched (F.crossList m l) (fun i => (F' i).crossList m l) := by
  induction l with
  | nil =>
    simp only [Atlas.Frame.crossList]
    exact Matched.id h.origin
  | cons a l ih =>
    simp only [Atlas.Frame.crossList]
    exact (ih.wr ((h.axis a).pkt (x a))).seq
      (((h.axis a).path (x a) (y a) (m.pow a)).wl (h.pktList l y))

open _root_.CategoryTheory

variable [Finite σ]

lemma pkt (x) : C.Wrapped (F.pkt x) (fun i => (F' i).pkt x) := h.pktList _ _

lemma cross (m : Monom d x y) : C.Matched (F.cross m) (fun i => (F' i).cross m) :=
  h.crossList m _

lemma arrow (f : bundle d x ⟶ bundle d y) :
    C.Matched (F.arrow f) (fun i => (F' i).arrow f) := by
  induction f using Line.induction with
  | zero => simp only [map_zero]; exact .zero (h.pkt x) (h.pkt y)
  | add _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
  | smul c _ h₁ => simp only [map_smul]; exact h₁.smul c
  | edge m => simp only [Atlas.Frame.arrow_edge]; exact h.cross m

end AtlasMate

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
