module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Banks
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
A joint kinetic lemma, used in both orientations:

* To bound a kernel J inside a rectangle, g(x,y) is its part invisible to a
  pane read, ordered by reverse inclusion; the numerical value is visible length.
* On a cavity quotient with additional test-two-face denominators killed,
  g(x,y) is the image of the rectangle with left increments bounded by x,y
  (and critical right increments); value its length.

The common structure: g respects disjoint sums as joins separately, and is
maximal in an argument when its mass reaches a specified width. Rectangular
cost bound for g. Zero at a test. Use probes with near-full-width jaws,
in two layers. This captures the opposite-lattice intuition without working
out all rectangle axioms on the opposite lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]

abbrev Left := Side (P := P) false

inductive Spray (H : P → Prop) : P → Prop
  | tip {x} : Left x → H x → Spray H x
  | pair {x y} : Apart x y → Spray H x → Spray H y → Spray H (x+y)

theorem Spray.left [IsOrderedAddMonoid P] {H} {x : P} (s : Spray H x) : Left x := by
  induction s with
  | tip l _ => exact l
  | pair _ _ _ l r => exact l.add r

/-- Probes for near-full transfer cost a on the first axis, as many
second-axis probes as needed. Can force first-axis cuts to avoid an obstacle. -/
def Fires (test : P → P → Prop) (a : ℝ) : Prop :=
  0 < a ∧ ∀ δ, 0 < δ → δ ≤ a → ∀ p, Left p → ∀ t, 0 ≤ t →
    ∃ Y, mass Y = t ∧
      Spray (fun y => ∃ x, Left x ∧ mass x = a-δ ∧ Apart x p ∧ test x y) Y

variable {L : Type*} [SemilatticeSup L]

structure Kinetic (test : P → P → Prop) (r s c : ℝ)
    (g : P → P → L) (value : L → ℝ) : Prop where
  vm : Monotone value
  splitL {x y z : P} : Left x → Left y → Left z → Apart x z →
    g (x+z) y = g x y ⊔ g z y
  splitR {x y z : P} : Left x → Left y → Left z → Apart y z →
    g x (y+z) = g x y ⊔ g x z ∧ value (g x (y+z)) ≤ value (g x y) + value (g x z)
  maxL {x y z : P} : Left x → Left y → Left z → r ≤ mass z → g x y ≤ g z y
  maxR {x y z : P} : Left x → Left y → Left z → s ≤ mass z → g x y ≤ g x z
  cost {x y : P} : Left x → Left y → value (g x y) ≤ mass x * mass y * c
  zero {x y z w : P} : Left x → Left y → Left z → Left w → test x y → g x y ≤ g z w

variable [IsOrderedAddMonoid P]
variable {test : P → P → Prop} {r s c : ℝ} {g : P → P → L} {value : L → ℝ}

namespace Kinetic

variable (k : Kinetic test r s c g value)
include k

private theorem cost_spray {a : ℝ} {Y : P}
    {p : P}
    (sY : Spray (fun y => ∃ x, Left x ∧ mass x = a ∧ Apart x p ∧ test x y) Y)
    {w} (hw : Left w) :
    value (g w Y) ≤ max (r-a) 0 * mass Y * c := by
  induction sY with
  | @tip y hy t =>
    obtain ⟨x,hx,e,_,test⟩ := t
    obtain ⟨z,hz,d,ez⟩ := fresh_side false hx.nn (le_max_right (r-a) 0)
    have hh : g w y ≤ g z y := by
      refine (k.maxL hw hy (hx.add hz) ?_).trans ?_
      · rw [map_add,e,ez]; linarith [le_max_left (r-a) 0]
      rw [k.splitL hx hy hz d]
      exact sup_le (k.zero hx hy hz hy test) le_rfl
    rw [← ez]
    exact (k.vm hh).trans (k.cost hz hy)
  | pair d a b l r =>
    rw [map_add,mul_add,add_mul]
    exact (k.splitR hw a.left b.left d).2.trans (add_le_add l r)

private theorem vanish {b : ℝ} {X Y : P} (hy : Left Y) (fit : s ≤ b + mass Y)
    (sX : Spray (fun x => ∃ y, Left y ∧ mass y = b ∧ Apart y Y ∧ test x y) X)
    {w} (hw : Left w) : g X w ≤ g X Y := by
  induction sX with
  | tip hx t =>
    obtain ⟨y,ly,e,d,test⟩ := t
    refine (k.maxR hx hw (ly.add hy) (by rwa [map_add,e])).trans ?_
    rw [(k.splitR hx ly hy d).1]
    exact sup_le (k.zero hx ly hx hy test) le_rfl
  | pair d a b l r =>
    rw [k.splitL a.left hw b.left d,k.splitL a.left hy b.left d]
    exact sup_le_sup l r

open Filter Topology in
theorem bound {a b : ℝ} (fa : Fires test a) (fb : Fires (Function.swap test) b)
    {u v} (hu : Left u) (hv : Left v) :
    value (g u v) ≤ max (r-a) 0 * max (s-b) 0 * c := by
  let f (δ : ℝ) := max (r-(a-δ)) 0 * max (s-(b-δ)) 0 * c
  suffices value (g u v) ≤ f 0 by simpa [f]
  have cont : Continuous f := by unfold f; fun_prop
  refine ge_of_tendsto (cont.continuousWithinAt (x := 0) (s := Set.Ioi 0)) ?_
  filter_upwards [Ioc_mem_nhdsGT fa.1,Ioc_mem_nhdsGT fb.1] with δ da db
  obtain ⟨Y,ey,right⟩ := fa.2 δ da.1 da.2 _ (side_zero false) _ (le_max_right (s-(b-δ)) 0)
  obtain ⟨X,ex,left⟩ := fb.2 δ db.1 db.2 Y right.left _ (le_max_right r 0)
  have less := (k.maxL hu hv left.left (by rw [ex]; exact le_max_left ..)).trans
    (k.vanish right.left (by rw [ey]; linarith [le_max_left (s-(b-δ)) 0]) left hv)
  exact (k.vm less).trans (by unfold f; rw [← ey]; exact k.cost_spray right left.left)

end Kinetic
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
