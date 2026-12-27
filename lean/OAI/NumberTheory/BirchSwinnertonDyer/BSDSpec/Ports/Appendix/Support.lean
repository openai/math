module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Volumes.Haar


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix

open CategoryTheory Filter
open scoped ENNReal Topology
open BSDSpec Laurent Volumes

variable {P : Plaza} {L : Alphabet P}

/-! ### Volume language -/

/-- Basic fields of the alphabet; to use the same presentation of
reduced sheaves as on the volume side. -/
abbrev page (L : Alphabet P) : Display L.S where
  Δ := P.Δ
  limits := P.hasLimits
  colimits := P.hasColimits
  F := L.F
  full := L.full
  faithful := L.faithful
  reduced := L.reduced
  onto := L.onto
  lim := L.lim
  colim := L.colim
  entropy_zero := L.entropy_zero
  entropy_iso := L.entropy_iso
  entropy_exact := L.entropy_exact

variable {k : Type} [RCLike k] {B : Board L k}

abbrev space (X : B.C) : (page L).Δ := B.draw.obj X

abbrev spaceMap {X Y : B.C} (f : X ⟶ Y) : space X ⟶ space Y := B.draw.map f

/-- The balls, as section predicates. -/
abbrev balls (X : B.C) : Balls (space X) :=
  fun r _ => B.ball X r

/-! ### Finite supports -/

variable {W : Type} {X Y : W → B.C}

/-- Uniform decay of operator costs. -/
def Tight (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ t : ℝ, ∀ i, B.cost (f i) t ≤ ε

/-- Uniformly summable tails (omitting initial columns). -/
def Negligible (c : W → ℕ → ℝ≥0∞) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i (s : Finset ℕ),
    (∀ n ∈ s, N ≤ n) → ∑ n ∈ s, c i n ≤ ε

/-- Subspaces as candidates for finite supports,
including subexponential dimension bound. -/
structure Fence (Y : W → B.C) where
  obj (i : W) (n : ℕ) : B.C
  inc (i n) : obj i n ⟶ Y i
  isometry (i n) (r) : 0 < r →
    pull (spaceMap (inc i n)) (balls (Y i) r) = balls (obj i n) r
  bound :
    ∃ p : ℕ → ℝ, (∀ n, 0 ≤ p n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p n ≤ Real.exp (ε * 2^n)) ∧
      ∀ i n, B.rank (obj i n) ≤ ENNReal.ofReal (p n)

def Fence.subspace (A : Fence Y) (i) (n : ℕ) : Test (space (Y i)) :=
  push (spaceMap (A.inc i n)) (whole _)

/-- Outputs on the unit ball of the graph. -/
def output {X Y : B.C} (f : X ⟶ Y) : Test (space Y) :=
  push (spaceMap f) (balls X 1) ⊓ balls Y 1

/-- Finite support test (on unit graph balls). -/
def Fence.Catches (A : Fence Y) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ a : ℝ, Negligible fun i n =>
    cap (output (f i)) (plus (A.subspace i n) (balls (Y i) (Real.exp (a * 2^n))))

/-- Tightness + finite-support condition. -/
structure Tamed (f : ∀ i, X i ⟶ Y i) : Prop where
  tight : Tight f
  support : ∃ A : Fence Y, A.Catches f

/-! ### Torsion -/

/-- Tightness + finite-support condition on all blocks of the
perturbation of basic pairing. -/
def Tame {R : W → ZMod 2 → B.C} (F : ∀ i, Grid B (R i)) : Prop :=
  ∀ j, Tamed (fun i => (F i).a j) ∧
    Tamed (fun i => (F i).b j) ∧
    Tamed (fun i => (F i).c j) ∧
    Tamed (fun i => (F i).p j - 𝟙 _)

/-- Data for relative torsion. Values on acyclic grids, and log for
automorphisms; in both cases when deviation has finite support.
(Default values outside domains.) -/
structure Torsion (B : Board L k) where
  τ {R} (F : Grid B R) : ℝ
  L {X : B.C} (f : X ⟶ X) : ℝ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix
