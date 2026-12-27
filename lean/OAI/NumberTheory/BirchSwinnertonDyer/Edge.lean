module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Radial.Bounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombSlot
import Mathlib.Tactic.FinCases

/-!
# Edges and triangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

variable {I J K : Type}

namespace BSD.P3.Radial.Edge

/-- As a pair of vertices. -/
def emb (e : Edge I) : Bool ↪ I :=
  ⟨fun b => if b then e.j else e.i, by
    rintro (_|_) (_|_) h
    · rfl
    · exact (e.ne h).elim
    · exact (e.ne.symm h).elim
    · rfl⟩

@[simp] lemma emb_false (e : Edge I) : e.emb false = e.i := rfl
@[simp] lemma emb_true (e : Edge I) : e.emb true = e.j := rfl

def map (e : Edge I) (a : I ↪ J) : Edge J := ⟨a e.i, a e.j, a.injective.ne e.ne⟩

@[simp] lemma map_i (e : Edge I) (a : I ↪ J) : (e.map a).i = a e.i := rfl
@[simp] lemma map_j (e : Edge I) (a : I ↪ J) : (e.map a).j = a e.j := rfl

@[simp] lemma map_map (e : Edge I) (a : I ↪ J) (b : J ↪ K) :
    (e.map a).map b = e.map (a.trans b) := rfl

@[simp] lemma map_refl (e : Edge I) : e.map (.refl _) = e := rfl

@[simp] lemma map_rev (e : Edge I) (a : I ↪ J) :
    e.rev.map a = (e.map a).rev := rfl

@[simp] lemma emb_map (e : Edge I) (a : I ↪ J) :
    (e.map a).emb = e.emb.trans a := by ext (_|_) <;> rfl

@[simp] lemma away_map (e : Edge I) (a : I ↪ J) (k : I) :
    (e.map a).Away (a k) ↔ e.Away k := by simp [Away]

@[simp] lemma apart_map (e f : Edge I) (a : I ↪ J) :
    (e.map a).Apart (f.map a) ↔ e.Apart f := by simp [Apart]

lemma away_iff (e : Edge I) (k) : e.Away k ↔ k ∉ Set.range e.emb := by
  simp [Away]

lemma apart_iff (e f : Edge I) :
    e.Apart f ↔ Disjoint (Set.range e.emb) (Set.range f.emb) := by
  rw [disjoint_comm, Set.disjoint_left]
  simp [Apart, away_iff]

end BSD.P3.Radial.Edge

namespace BSDSpec.Timepiece.Comb

open BSD.P3.Radial

/-- Two distinct vertices make an edge. -/
def edge (e : Bool ↪ I) : Edge I :=
  ⟨e false, e true, e.injective.ne (by decide)⟩

@[simp] lemma edge_i (e : Bool ↪ I) : (edge e).i = e false := rfl
@[simp] lemma edge_j (e : Bool ↪ I) : (edge e).j = e true := rfl

@[simp] lemma edge_emb (e : Edge I) : edge e.emb = e := rfl
@[simp] lemma emb_edge (e : Bool ↪ I) : (edge e).emb = e := by ext (_|_) <;> rfl

@[simp] lemma yx_yx : yx.trans yx = .refl _ := by ext (_|_) <;> rfl

lemma rev_edge (e : Bool ↪ I) : (edge e).rev = edge (yx.trans e) := rfl
lemma map_edge (e : Bool ↪ I) (a : I ↪ J) : (edge e).map a = edge (e.trans a) := rfl
lemma emb_rev (e : Edge I) : e.rev.emb = yx.trans e.emb := by ext (_|_) <;> rfl

/-- Path x —e→ y —f→ z with composite edge g. -/
structure Spans (e f g : Edge I) : Prop where
  start : e.i = g.i
  middle : e.j = f.i
  stop : f.j = g.j

lemma spans_xyz : Spans (edge xy) (edge yz) (edge xz) := ⟨rfl, rfl, rfl⟩

namespace Spans

variable {e f g : Edge I}

lemma map (h : Spans e f g) (a : I ↪ J) :
    Spans (e.map a) (f.map a) (g.map a) :=
  ⟨congrArg a h.start, congrArg a h.middle, congrArg a h.stop⟩

lemma rev (h : Spans e f g) : Spans f.rev e.rev g.rev :=
  ⟨h.stop, h.middle.symm, h.start⟩

lemma left (h : Spans e f g) : Spans g f.rev e :=
  ⟨h.start.symm, h.stop.symm, h.middle.symm⟩

lemma right (h : Spans e f g) : Spans e.rev g f :=
  ⟨h.middle, h.start, h.stop.symm⟩

lemma away (h : Spans e f g) : f.Away e.i :=
  ⟨by rw [← h.middle]; exact e.ne, by rw [h.start, h.stop]; exact g.ne⟩

lemma away' (h : Spans e f g) : e.Away f.j :=
  Edge.rev_away.mp h.rev.away

def emb (h : Spans e f g) : Tri ↪ I :=
  ⟨fun i => if i = 0 then e.i else if i = 1 then f.i else f.j, by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h.away.1, h.away.1.symm, h.away.2, h.away.2.symm, f.ne, f.ne.symm]⟩

@[simp] lemma xy_emb (h : Spans e f g) : xy.trans h.emb = e.emb := by
  ext (_|_)
  · rfl
  · exact h.middle.symm

@[simp] lemma yz_emb (h : Spans e f g) : yz.trans h.emb = f.emb := by ext (_|_) <;> rfl

@[simp] lemma xz_emb (h : Spans e f g) : xz.trans h.emb = g.emb := by
  ext (_|_)
  · exact h.start
  · exact h.stop

end Spans

lemma spans_tri (t : Tri ↪ I) :
    Spans (edge (xy.trans t)) (edge (yz.trans t)) (edge (xz.trans t)) :=
  spans_xyz.map t

end BSDSpec.Timepiece.Comb

end OAI.NumberTheory.BirchSwinnertonDyer
