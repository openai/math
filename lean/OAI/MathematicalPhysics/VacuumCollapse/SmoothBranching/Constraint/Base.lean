module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Basic types for supported constraint correction

`Pair` is used both for ordinary metric & second form fields and for the
cofactor & momentum variables of Zd1. We work with raw functions; positivity
and symmetry are predicates. In `PairBall k`, the Sobolev order of the
second member of the pair is k and the order of the first is k+1.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint

set_option autoImplicit false
noncomputable section

open scoped Matrix.Norms.Elementwise
open PDE

abbrev Pair := V 3 → Mat 3 3 × Mat 3 3

abbrev Source := V 3 → ℝ × V 3

def fst (v : Pair) (x : V 3) : Mat 3 3 := (v x).1

def snd (v : Pair) (x : V 3) : Mat 3 3 := (v x).2

def IsSymm (v : Pair) : Prop :=
  ∀ x, (v x).1.IsSymm ∧ (v x).2.IsSymm

def Valid (v : Pair) : Prop :=
  IsSymm v ∧ ∀ x, (v x).1.PosDef

def PairBall (k : ℕ) (v : Pair) (b : ℝ) : Prop :=
  HBall (k + 1) (fst v) b ∧ HBall k (snd v) b

/-- Constant-coefficient leading part of the modified constraints, acting on H,K pairs. -/
def L (v : Pair) : Source := fun x =>
  (∑ i, ∑ j, pd i (pd j (fst v)) x i j, fun i => ∑ j, pd j (snd v) x i j)

/-! ## Elementary facts -/

variable {v w : Pair} {k : ℕ} {a b : ℝ}

namespace PairBall

theorem nonneg (h : PairBall k v a) : 0 ≤ a := h.1.nonneg

theorem mono (h : PairBall k v a) (hab : a ≤ b) : PairBall k v b :=
  ⟨h.1.mono hab, h.2.mono hab⟩

theorem lower (h : PairBall k v a) {j : ℕ} (hj : j ≤ k) : PairBall j v a :=
  ⟨h.1.lower (Nat.succ_le_succ hj), h.2.lower hj⟩

theorem periodic (h : PairBall k v a) : IsPeriodic v :=
  h.1.periodic.prodMk h.2.periodic

theorem continuous (h : PairBall k v a) : Continuous v :=
  h.1.continuous.prodMk h.2.continuous

end PairBall

namespace IsSymm

theorem zero : IsSymm 0 := fun _ => ⟨Matrix.isSymm_zero, Matrix.isSymm_zero⟩

theorem add (hv : IsSymm v) (hw : IsSymm w) : IsSymm (v + w) :=
  fun x => ⟨(hv x).1.add (hw x).1, (hv x).2.add (hw x).2⟩

theorem sub (hv : IsSymm v) (hw : IsSymm w) : IsSymm (v - w) :=
  fun x => ⟨(hv x).1.sub (hw x).1, (hv x).2.sub (hw x).2⟩

theorem neg (hv : IsSymm v) : IsSymm (-v) :=
  fun x => ⟨(hv x).1.neg, (hv x).2.neg⟩

theorem smul (hv : IsSymm v) (c : ℝ) : IsSymm (c • v) :=
  fun x => ⟨(hv x).1.smul c, (hv x).2.smul c⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → Pair} (hg : ∀ i ∈ s, IsSymm (g i)) :
    IsSymm (∑ i ∈ s, g i) :=
  Finset.sum_induction g IsSymm (fun _ _ => add) zero hg

end IsSymm

theorem fst_add (v w : Pair) : fst (v + w) = fst v + fst w := rfl
theorem fst_sub (v w : Pair) : fst (v - w) = fst v - fst w := rfl
theorem fst_smul (c : ℝ) (v : Pair) : fst (c • v) = c • fst v := rfl

theorem fst_sum {ι : Type*} (s : Finset ι) (g : ι → Pair) :
    fst (∑ i ∈ s, g i) = ∑ i ∈ s, fst (g i) := by
  let π : Pair →+ (V 3 → Mat 3 3) := ⟨⟨fst, rfl⟩, fst_add⟩
  exact map_sum π g s

theorem snd_add (v w : Pair) : snd (v + w) = snd v + snd w := rfl
theorem snd_sub (v w : Pair) : snd (v - w) = snd v - snd w := rfl
theorem snd_smul (c : ℝ) (v : Pair) : snd (c • v) = c • snd v := rfl

theorem snd_sum {ι : Type*} (s : Finset ι) (g : ι → Pair) :
    snd (∑ i ∈ s, g i) = ∑ i ∈ s, snd (g i) := by
  let π : Pair →+ (V 3 → Mat 3 3) := ⟨⟨snd, rfl⟩, snd_add⟩
  exact map_sum π g s

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint
