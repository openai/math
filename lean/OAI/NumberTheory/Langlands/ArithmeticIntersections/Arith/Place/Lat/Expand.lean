module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithmeticWindow
public import OAI.NumberTheory.Langlands.ArrayBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatPeek
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormBip

/-!
# Expand a lattice to array shapes

Characterized by coordinate integrality. Existence by window expansion.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat

open scoped Ac
open Packet Mat

variable {R : Arith} {v : R.Place} {A B C : R.Bundle}

@[expose] def Admits (x : v.Lat A) (y : v.Lat B) (f : Mor A.inB B.inB) : Prop :=
  x.form.Integral y.form (R.gen.map (X := A.inB) (Y := B.inB) f)

variable {x x' : v.Lat A} {y : v.Lat B} {z : v.Lat C}
    {f f' : Mor A.inB B.inB} {g : Mor B.inB C.inB}

theorem Admits.seq (hf : x.Admits y f) (hg : y.Admits z g) :
    x.Admits z (f ≫ₐ g) := by
  rw [Admits, AF.map_seq]
  exact Form.Integral.seq hf hg

theorem admits_aid : x.Admits x' (aid _) ↔ x ≤ x' := by
  rw [Admits, AF.map_aid]
  exact (Form.le_iff ..).symm

theorem Admits.add (hf : x.Admits y f) (hg : x.Admits y f') :
    x.Admits y (f + f') := by
  rw [Admits, AF.map_add]
  exact Form.Integral.add hf hg

theorem admits_zero : x.Admits y 0 := by
  rw [Admits, AF.map_zero]
  apply Form.integral_zero

theorem admits_sum {ι : Type} [Fintype ι] (fs : ι → Mor A.inB B.inB)
    (h : ∀ i, x.Admits y (fs i)) :
    x.Admits y (∑ i, fs i) :=
  Finset.sum_induction fs (x.Admits y) (fun _ _ => Admits.add)
    admits_zero (fun i _ => h i)

theorem grow_admits {a b : ℝ}
    (p : (v.redPP a b).pred A.inB) (q : (v.redPP a b).pred B.inB) :
    (v.grow a b A p).Admits (v.grow a b B q) f ↔
      (v.redPP a b).map f p ≤ q :=
  v.integral_grow_iff a b A B (R.obj.map f) p q

variable {d : Mat}

/-- The array lattice is the coordinate sum. -/
structure Expands (x : v.Lat A) (y : v.Lat (A.array d)) : Prop where
  pr (i : Idx d) : y.Admits x (A.arrays.map (Mat.pr i))
  iota (i : Idx d) : x.Admits y (A.arrays.map (Mat.iota i))

theorem Expands.le {y y' : v.Lat (A.array d)}
    (h : x.Expands y) (h' : x'.Expands y') (hl : x ≤ x') : y ≤ y' := by
  refine admits_aid.mp ?_
  refine (Mat.total A.arrays d) ▸ ?_
  apply admits_sum
  intro i
  have hi := ((h.pr i).seq (admits_aid.mpr hl)).seq (h'.iota i)
  erw [Mor.seq_aid] at hi
  exact hi

theorem Expands.unique {y y' : v.Lat (A.array d)}
    (h : x.Expands y) (h' : x.Expands y') : y = y' :=
  le_antisymm (h.le h' le_rfl) (h'.le h le_rfl)

variable {a b : ℝ}

theorem grows_expand (d : Mat) (p : (v.pane a b A).pred one) :
    (v.grow a b A p).Expands (d := d)
      (v.grow a b (A.array d) ((v.pane a b A).block (byCoord d) (fun _ => p))) where
  pr i := (grow_admits _ _).mpr
    ((v.pane a b A).map_proj_block_le (byCoord d) (fun _ => p) i)
  iota i := (grow_admits _ _).mpr
    ((v.pane a b A).map_incl_le_block (byCoord d) (fun _ => p) i)

theorem exists_expands (x : v.Lat A) (d : Mat) : ∃ y : v.Lat (A.array d), x.Expands y := by
  obtain ⟨a,b,h⟩ := x.exists_between
  rw [← h.grow_peek]
  exact ⟨_, grows_expand d _⟩

def expand (x : v.Lat A) (d : Mat) : v.Lat (A.array d) :=
  (x.exists_expands d).choose

theorem expands (x : v.Lat A) (d : Mat) : x.Expands (x.expand d) :=
  (x.exists_expands d).choose_spec

theorem expand_mono (d : Mat) (h : x ≤ x') : x.expand d ≤ x'.expand d :=
  (x.expands d).le (x'.expands d) h

theorem expand_grow (d : Mat) (p : (v.pane a b A).pred one) :
    (v.grow a b A p).expand d =
      v.grow a b (A.array d) ((v.pane a b A).block (byCoord d) (fun _ => p)) :=
  (expands _ _).unique (grows_expand d p)

theorem Between.expand_grow (h : x.Between a b) (d : Mat) :
    x.expand d =
      v.grow a b (A.array d) ((v.pane a b A).block (byCoord d) (fun _ => x.peek a b)) := by
  exact (congrArg (fun z => z.expand d) h.grow_peek.symm).trans (Lat.expand_grow d _)

theorem Between.expand (h : x.Between a b) (d : Mat) :
    (x.expand d).Between a b := by
  rw [h.expand_grow d]
  exact between_grow h.le _

@[simp] theorem expand_scalar (d : Mat) :
    (v.scalarLat A b).expand d = v.scalarLat _ b := by
  have h := (between_scalar (A := A) (v := v) (a := b) le_rfl le_rfl).expand d
  exact le_antisymm h.hi h.lo

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
