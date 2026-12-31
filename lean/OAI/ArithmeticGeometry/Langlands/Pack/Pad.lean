module

public import OAI.ArithmeticGeometry.Langlands.Pack.Box
public import OAI.ArithmeticGeometry.Langlands.Pack.Prime
public import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Layered arithmetic pads

Pad data are ordinary finite, with **no bounded-effectivity
requirement**; only their norm, cardinality, precision etc. are bounded. In
Paper 7 a machine implementing the geometric lemma must arrange any advice
it needs before taking its final nonstandard extension.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands

/-- Finite layered word pad, used as a shift in a low-slot column. `depth`
is the fine mesh log-depth available, `margin` a slack log parameter. -/
structure Pad (K : Type) where
  layers : ℕ
  digits : ℕ
  radix : ℕ
  shift : (Fin layers → Fin digits → Fin radix) → K
  depth : ℝ
  margin : ℝ

variable {K : Type}

abbrev Pad.Row (a : Pad K) := Fin a.digits → Fin a.radix
abbrev Pad.Word (a : Pad K) := Fin a.layers → a.Row

def Pad.g (a : Pad K) : ℝ := Real.log a.radix

/-- Word entropy. -/
def Pad.size (a : Pad K) : ℝ := a.layers * a.digits * a.g

/-- Prefix through `k` layers. -/
def Pad.same (a : Pad K) (k : ℕ) (x y : a.Word) : Prop :=
  ∀ i : Fin a.layers, i.val < k → x i = y i

abbrev PhaseBase (K : Type) [AddMonoid K] := K →+ AddCircle (1 : ℝ)

def cell {p : ℕ} (i : Fin p) : AddCircle (1 : ℝ) :=
  ((i.val : ℝ) / p : ℝ)

variable [NormedField K]

/-- Precision allowed in simulated cell phase. -/
def Pad.tol (a : Pad K) : ℝ := Real.exp (-(2*a.g + a.margin))

structure Pad.Valid (a : Pad K) : Prop where
  layers : 0 < a.layers
  digits : 0 < a.digits
  radix : a.radix.Prime
  margin : 0 < a.margin
  depth : 4*(a.margin + a.size) ≤ a.depth
  shift : ∀ x, ‖a.shift x‖ ≤ Real.exp (-a.margin)

namespace Pad

/-- Probe vector at a high slot fits cost budget. -/
def permits (a : Pad K) (t : Fin a.digits → K) : Prop :=
  ∀ j, ‖t j‖ ≤ Real.exp (a.depth / 2)

/-- At the comparison scalar c the probe reads row k. -/
def reads (a : Pad K) (base : PhaseBase K) (c : K)
    (t : Fin a.digits → K) (k : Fin a.layers) : Prop :=
  ∃ e : Equiv.Perm a.Row, ∀ x y : a.Word, a.same k x y →
    ∀ j, dist (base (t j * (c * (a.shift x - a.shift y))))
      (cell (e (x k) j) - cell (e (y k) j)) ≤ a.tol

/-- At c the probe stops after k rows. -/
def stops (a : Pad K) (base : PhaseBase K) (c : K)
    (t : Fin a.digits → K) (k : ℕ) : Prop :=
  ∀ x y : a.Word, a.same k x y →
    ∀ j, dist (base (t j * (c * (a.shift x - a.shift y)))) 0 ≤ a.tol

/-- Synthesis-compatible negative shift. -/
def linear (a : Pad K) : Prop :=
  ∃ c : Fin a.layers → Fin a.digits → K,
    (∀ i j, ‖c i j‖ ≤ Real.exp (-8*a.g)) ∧
    ∀ x : a.Word, a.shift x = ∑ i, ∑ j, c i j * (x i j).val

end Pad

open Filter

/-- Asymptotic pad conditions common to both cases. Time is T. -/
structure Tested {I : Type} (U : UFrame I) (T : I → ℝ) (a : I → Pad K) : Prop where
  big : Huge (U.cls T)
  valid : ∀ᶠ i in U.f, (a i).Valid
  layer_count : Subpower (U.cls T).exp (U.cls (fun i ↦ ((a i).layers : ℝ)))
  margin : U.cls T ≺ₙ U.cls (fun i ↦ (a i).margin)

/-- Finite-budget regime: number field sweep. No far box required. The bound
`r` is fixed to give a center lower bound uniform when choosing N. -/
structure Shallow {I : Type} (U : UFrame I) (T : I → ℝ) (a : I → Pad K) (r : ℝ) : Prop
    extends Tested U T a where
  dims : ∀ᶠ i in U.f, (a i).digits = 1 ∧ (a i).depth ≤ r * (a i).size
  depth : Subpower (U.cls T).exp (U.cls (fun i ↦ (a i).depth))

/-- Deep regime: function field sweep or packing. Depth/size at most exp(O(T)).
This definition deliberately leaves the far frequency a separate parameter. -/
structure Deep {I : Type} (U : UFrame I) (T : I → ℝ) (a : I → Pad K) : Prop
    extends Tested U T a where
  linear : ∀ᶠ i in U.f, (a i).linear
  depth : Moderate (U.cls T).exp (U.cls (fun i ↦ (a i).depth / (a i).size))
  scale : PowerGap (U.cls T).exp (U.cls (fun i ↦ (a i).g))
  quiet : Moderate (U.cls (fun i ↦ (a i).g)) (U.cls (fun i ↦ (a i).depth))

/-- A far comparator for a deep pad is available. The negative
shift itself lands in the box. Every prime up to S is allowed.
`S/T` may grow extremely slowly. -/
def Far {I : Type} (U : UFrame I) (T : I → ℝ)
    (a : I → Pad K) (s : Seq K) (r : ℝ) : Prop :=
  ∃ (S cost : I → ℝ) (B : I → Box K),
    Huge (U.cls S) ∧ U.cls T ≺ₙ U.cls S ∧
    Negligible (U.cls T).exp (U.cls (fun i ↦ (B i).err / (B i).m)) ∧
    U.cls cost ≺ₙ U.cls (fun i ↦ (B i).m) ∧
    ∀ᶠ i in U.f, (B i).Valid ∧
      (a i).size ≤ (B i).m ∧ (B i).m ≤ r * (a i).size ∧ 4 * (B i).m ≤ (a i).depth ∧
      (∀ x, (a i).shift x ∈ (B i).pts) ∧
      ∀ p ∈ band 0 (S i), (B i).Small (a i).depth (cost i) (s p 1) (B i).carrier

end OAI.ArithmeticGeometry.Langlands.Pack
