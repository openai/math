module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Wire

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

/-- A forest of horizontal cubes: leaf data f fixes the terminal values.
Along the horizontal-cube trees, j is the low-order-bit-first leaf address. -/
structure Frame (f : I → ℕˢ → V.Pt) (x : Peg I → V.Pt) : Prop where
  legal : Legal x
  fixed (p) : ¬ hot p → x p = f (ifst p) (spot p).j

/-- ε-optimizer. -/
structure Fit [Compact I] (f : I → ℕˢ → V.Pt) (x : Peg I → V.Pt)
    (ε : topS.R) : Prop extends Frame f x where
  bound {y} (hy : Frame f y) : bill x ≤ bill y + ε

/-- The compactness input for picking a graph optimizer.
Legal families over a menu of options, to allow comparing optimized costs. -/
class Forge (V : A.Obj) : Prop where
  solve {I P : Obj.{0}} [Compact I] [Testable P]
    (f : P → I → ℕˢ → V.Pt) (lf : Legal f) :
    ∃ x : P → Peg I → V.Pt, Legal x ∧ ∀ c : P, Fit (f c) (x c) 0

/-- Return values of not just root bakes but all subtrees. -/
def map (f : I → ℕˢ → V.Pt) (p : Peg I) :=
  node short (f (ifst p)) (spot p).k (spot p).j

variable [Oven V] {f : I → ℕˢ → V.Pt}

@[legal] theorem legal_map : Legal (map (V:=V) (I:=I)) := by unfold map; legal

theorem map_frame (lf : Legal f) : Frame f (map f) := by
  refine ⟨by legal,fun p hp => ?_⟩
  rw [map,eq_of_le_of_not_lt (spot p).le hp,node_leaf]

theorem map_step (lf : Legal f) (p : Peg I) (h : hot p) :
    map f p = (map f (west p)).seg (map f (east p)) (1/2) := by
  have n := node_binary short_full (f:=f (ifst p)) (by legal)
  unfold map west east
  rw [n.step h (spot p).lt]
  obtain ⟨a,b,c,d⟩ := (spot p).coords h
  rw [show ∀ r, spot (ipair (ifst p) r) = r from by intro; rw [spot,isnd_ipair]]
  rw [show ∀ r, spot (ipair (ifst p) r) = r from by intro; rw [spot,isnd_ipair],
    ifst_ipair,ifst_ipair,a,b,c,d]

/-- Horizontally small excursions from z. -/
def Close (z : V.Pt) (f : I → ℕˢ → V.Pt) :=
  ∀ i, ∀ j < 2^short, (f i j).d z ≤ cQ 938

theorem Close.map_bound {z : V.Pt} (h : Close z f) (lf : Legal f)
    (p : Peg I) : (map f p).d z ≤ cQ 938 := by
  have d := (spot p).le
  have a : short - (spot p).k ≤ full :=
    le_trans (by standardize; omega) short_full
  unfold map node
  rw [← bake_const a z]
  apply d_bake a (by legal) (by legal)
  intro j hj; apply h

  simpa only [show (spot p).k+(short-(spot p).k)=short by standardize with d; omega]
    using join_lt (spot p).lt hj

theorem Close.fit_bill [Compact I] {z : V.Pt} (h : Close z f) (lf : Legal f)
    {x} (hx : Fit f x 0) : bill x ≤ cQ 960 := by
  refine le_trans (hx.bound (map_frame lf)) ?_
  rw [add_zero]
  apply bill_cap (by legal); intro p q
  exact le_trans (d_triangle _ z _) (by
    rw [d_comm z]
    exact le_trans (add_le_add (h.map_bound lf p) (h.map_bound lf q)) (by rtrop))
