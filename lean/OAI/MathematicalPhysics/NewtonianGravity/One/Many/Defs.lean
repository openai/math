module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import OAI.MathematicalPhysics.NewtonianGravity.Space
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs

/-!
# Long flights, iteration lemma: estimates interface

The dynamical part of Paper I, section K, abstracted to a return map close to Kepler plus
free motion. Put binary data (including the period), parameters, and velocities multiplied
by the signed period in `D`; put site positions and clock in `R`. The free step is then
a **linear shear**. We work in the units called encounter units in the paper.

* Input: `Model` (free, isolated-triple plus decoupled exterior, and full steps),
  `StepBounds` (analytic control according to site gaps), `Launch` and `Flight`
  (departure in outgoing cone; clearance for straight motion).
* `Estimates` is the main result. It gives analytic bounds for the isolated scattering
  data and for errors of straight prediction. A companion NC result evaluates long
  flights via blocks as in the paper.

All bounds are in terms of explicit inequalities, with a single (existential) large
cutoff `c`. The slowly shrinking clearance is allowed in the smaller range used in the
construction; we avoid needing sharp pairwise sums from the widest range of Lemma K.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Many

/-- Model for the return map. -/
structure Model (R D : Type) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (d : ℕ) (ι : Type) where
  /-- Site displacements in the free step. -/
  W : D →L[ℝ] R
  /-- Active pair gap (oriented Jacobi vector of the triple). -/
  active : R →L[ℝ] V d
  /-- All other site gaps. -/
  gap : ι → R →L[ℝ] V d
  /-- Isolated step: no forces involving the exterior. -/
  iso : R × D → R × D
  /-- Full return map. -/
  step : R × D → R × D

variable {R D : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {d : ℕ} {ι : Type}
  (M : Model R D d ι)

namespace Model

/-- Free step. -/
def free (z : R × D) : R × D := (z.1 + M.W z.2, z.2)

/-- Initial active gap. -/
def s (z : R × D) : ℝ := ‖M.active z.1‖

/-- Isolated asymptotic data. -/
def limit (z : R × D) : D :=
  limUnder atTop fun j : ℕ => (M.iso^[j] z).2

/-- Straight prediction based on isolated asymptotic data. -/
def straight (j : ℕ) (z : R × D) : R :=
  z.1 + (j : ℝ) • M.W (M.limit z)

end Model

/-- One-step analytic estimates. The isolated movement error has quadratic decay
in the active separation. Restoring exterior forces has quadratic cost in the
reciprocal exterior gaps.

We test the bounds on input families whose data stay analytically near the given
data center and whose gaps stay analytically near the given gap centers in
their respective scales; for the isolated step just the active gap matters.
The map is defined on full-dimensional neighborhoods (we use extended coordinates
off the physical submanifold). -/
structure StepBounds (K : Set D) (k : ℝ) : Prop where
  two_le : 2 ≤ k
  bound : ∀ b ∈ K, ‖b‖ ≤ k
  W : ‖M.W‖ ≤ 1
  active : ‖M.active‖ ≤ k
  gap : ∀ i, ‖M.gap i‖ ≤ k
  iso :
    ∀ {b : D}, b ∈ K → ∀ (a : V d), k ≤ ‖a‖ →
    ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      (z : U → R × D),
      ABound 1 (fun x => (z x).2 - b) 0 (1 / k) →
      ABound 1 (fun x => M.active (z x).1 - a) 0 (‖a‖ / k) →
      ABound 1 (fun x => M.iso (z x) - M.free (z x)) 0 (k / ‖a‖ ^ 2)
  step :
    ∀ {b : D}, b ∈ K → ∀ (a : V d), k ≤ ‖a‖ →
    ∀ (g : ι → V d) (h : ℝ), k ≤ h → (∀ i, h ≤ ‖g i‖) →
    ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      (z : U → R × D),
      ABound 1 (fun x => (z x).2 - b) 0 (1 / k) →
      ABound 1 (fun x => M.active (z x).1 - a) 0 (‖a‖ / k) →
      (∀ i, ABound 1 (fun x => M.gap i (z x).1 - g i) 0 (‖g i‖ / k)) →
      ABound 1 (fun x => M.step (z x) - M.iso (z x)) 0 (k / h ^ 2)

/-- Launch data for the isolated flight. The initial free path must have clearance
growing linearly with the step count. -/
structure Launch (K : Set D) (k c : ℝ) (z : R × D) : Prop where
  data : z.2 ∈ K
  far : c ≤ M.s z
  clear : ∀ j : ℕ, (M.s z + j) / k ≤ ‖M.active (z.1 + (j : ℝ) • M.W z.2)‖

/-- Flight of `n` steps; `B` is the minimum required clearance from exterior sites. -/
structure Flight (K : Set D) (k c : ℝ) (n : ℕ) (B : ℝ) (z : R × D) : Prop
    extends Launch M K k c z where
  long : M.s z ≤ n
  pos : 0 < B
  le : B ≤ n
  large : (n : ℝ) ^ 3 ≤ B ^ 4
  initial : ∀ i, (n : ℝ) / k ≤ ‖M.gap i z.1‖
  predicted : ∀ j ≤ n, ∀ i, B ≤ ‖M.gap i (M.straight j z)‖

/-- Admissible parameter variation at a launch point. -/
structure Variation (c : ℝ) {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (r : ℝ) (u : U) (z : U → R × D) : Prop where
  pos : 0 < r
  data : ABound r (fun x => (z x).2 - (z u).2) u (1 / c)
  active : ABound r (fun x => M.active (z x).1 - M.active (z u).1) u (M.s (z u) / c)

/-- Error factor for positions. -/
def err (n : ℕ) (B : ℝ) : ℝ := Real.log n + (n : ℝ) ^ 2 / B ^ 2

/-- Estimates with cutoff `c`. Bounds at actual points control all intermediate
steps. Analytic bounds control variations at a launch point; for full flights the
tube shrinks by a factor `B/n`. -/
structure Bounds (K : Set D) (k c : ℝ) : Prop where
  limit : ∀ {z}, Launch M K k c z →
    Tendsto (fun j : ℕ => (M.iso^[j] z).2) atTop (𝓝 (M.limit z))
  isolated : ∀ {z}, Launch M K k c z → ∀ j : ℕ,
    ‖(M.iso^[j] z).2 - z.2‖ ≤ 1 / k ∧
    (M.s z + j) / (2 * k) ≤ ‖M.active (M.iso^[j] z).1‖
  full : ∀ {n B z}, Flight M K k c n B z → ∀ j ≤ n,
    ‖(M.step^[j] z).2 - z.2‖ ≤ 1 / k ∧
    (M.s z + j) / (2 * k) ≤ ‖M.active (M.step^[j] z).1‖ ∧
    (∀ i, B / 2 ≤ ‖M.gap i (M.step^[j] z).1‖) ∧
    ‖(M.step^[j] z).1 - M.straight j z‖ ≤ c * err n B
  analyticLimit :
    ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      {r : ℝ} {u : U} {z : U → R × D},
      Launch M K k c (z u) → Variation M c r u z →
      ABound r (fun x => M.limit (z x)) u c
  analytic :
    ∀ {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
      {r : ℝ} {u : U} {z : U → R × D} {n B},
      Flight M K k c n B (z u) → Variation M c r u z →
      (∀ i, ABound r (fun x => M.gap i (z x).1 - M.gap i (z u).1) u ((n : ℝ) / c)) →
      ABound (r * (B / n))
        (fun x => (M.step^[n] (z x)).2 - M.limit (z x)) u (c * (n / B ^ 2)) ∧
      ABound (r * (B / n))
        (fun x => (M.step^[n] (z x)).1 - M.straight n (z x)) u (c * err n B)

/-- Main estimate for the iteration. -/
def Estimates : Prop :=
  ∀ {R D : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {d : ℕ} {ι : Type} [Fintype ι] (M : Model R D d ι) {K : Set D} {k : ℝ},
    StepBounds M K k →
    ∀ᶠ c in atTop, Bounds M K k c

/-! ### Parallel evaluation -/

open NC

variable [Coord R] [Coord D]

/-- Computational input: free data and one-step algorithms. -/
structure StepNC (K : Set D) (k : ℝ) : Prop where
  W : NCOn M.W Set.univ
  active : NCOn M.active Set.univ
  gap (i : ι) : NCOn (M.gap i) Set.univ
  iso : NCOn M.iso {z | (∃ b ∈ K, dist z.2 b ≤ 1 / k) ∧ k ≤ M.s z}
  step : NCOn M.step
    {z | (∃ b ∈ K, dist z.2 b ≤ 1 / k) ∧ k ≤ M.s z ∧ ∀ i, k ≤ ‖M.gap i z.1‖}

/-- Endpoint evaluation for flights whose length is given in binary. -/
def RunsFlight (K : Set D) (k c : ℝ) : Prop :=
  ∀ ⦃α : Type⦄ ⦃A : Ctx α⦄ ⦃z : α → R × D⦄ ⦃n : α → ℕ⦄,
    RunsR .nc A z → Runs .nc A n →
    (∀ᶠ a in A.l, ∃ B, Flight M K k c (n a) B (z a)) →
    RunsR .nc A (fun a => M.step^[n a] (z a))

/-- Main computational result. -/
def Algorithm : Prop :=
  ∀ {R D : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [Coord R] [Coord D]
    {d : ℕ} {ι : Type} [Fintype ι] (M : Model R D d ι) {K : Set D} {k : ℝ},
    StepBounds M K k → StepNC M K k →
    ∀ᶠ c in atTop, RunsFlight M K k c

end OAI.MathematicalPhysics.NewtonianGravity.One.Many
