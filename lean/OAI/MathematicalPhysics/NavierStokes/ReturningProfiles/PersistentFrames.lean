module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ReturnHistory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Event
public import OAI.Analysis.Calculus.JetBounds.Definition

/-!
# Persistent frames in a history

Paper V §8 (including Theorem 8.3).

We keep a slot for each epoch, i.e. for births from lab time zero on.
The preloads are used by the construction, but not needed as observation slots.
Slot 0 has unbounded room. Its unit length (length of newest at lab time
zero) is one.

Mesh implementation: `Meter`, the tick grid [0,1] of one epoch,
is common to all histories. A plate is one (possibly degenerate)
step of this grid, in any epoch. We present clocks and motion laws in
increment form on the plates. This avoids infinite integrals or
point values at instantaneous actions. The formulas use fraction of
plate elapsed: the independent variable of a slot at age `a` on
plate `j` with parameter `u` is
```
  (t ↦ 1 + t / n²)^[a] ((1-u) edge_j + u edge_{j+1}).
```
Thus positive plates tile the synchronized interval [0,E), shared
endpoints. All our comparisons cover closed plates; for rates at
shared endpoints this includes incoming *and* outgoing.

* `Persistence.Good`: physical estimates (including persistent room
  boundary test and speed witness).
* `Persistence.LocksWith`: locking estimates. One can replace `Decays`
  here by a geometric majorant at every index, see
  `Decays.geometric_iff`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob

structure Meter where
  K : ℕ
  edge : ℕ → ℝ
  start : edge 0 = 0
  stop : edge K = 1
  order : ∀ j < K, edge j ≤ edge (j + 1)

/-- Plate of positive tick duration. -/
def Meter.live (g : Meter) (j : ℕ) : Prop :=
  j < g.K ∧ g.edge j < g.edge (j + 1)

/-- Rooms are given by closed balls. Centers at laboratory times. -/
structure Persistence (ν : ℝ) extends Plume ν where
  date : ℕ → ℕ → ℝ -- epoch, knot
  center : ℕ → ℝ → R3 -- slot, lab time
  radius : ℝ -- in slot units
  boost : ℕ → ℕ → ℕ → R3 -- slot, epoch, plate

variable {ν : ℝ}
namespace Persistence

variable (p : Persistence ν)

def epoch (e : ℕ) : Set ℝ := Icc (p.τ e) (p.τ (e+1))

/-- Laboratory time affine on each plate. -/
def when (e j : ℕ) (u : ℝ) : ℝ :=
  p.date e j + u * (p.date e (j+1) - p.date e j)

/-- Plate integral of dᵢ (so rate of clock in slot units is
`mass` divided by plate tick duration in slot clock). -/
def mass (i e j : ℕ) : ℝ := (p.date e (j+1) - p.date e j) / p.ℓ i ^ 2

def posn (i : ℕ) (t : ℝ) (y : R3) : R3 := p.center i t + p.ℓ i • p.U i y

/-- Child offset. -/
def child (i : ℕ) (t : ℝ) : R3 :=
  (p.ℓ i)⁻¹ • (p.U i)⁻¹ (p.center (i+1) t - p.center i t)

/-- Laboratory velocity in slot units. -/
def read (i : ℕ) (t : ℝ) (y : R3) : R3 :=
  p.ℓ i • (p.U i)⁻¹ (p.vel t (p.posn i t y))

def size (i : ℕ) : ℝ := p.radius * p.ℓ i

def room (i : ℕ) (t : ℝ) : Set R3 :=
  {x | i = 0 ∨ dist x (p.center i t) ≤ p.size i}

/-- Shell of slot i during epoch e ≥ i. -/
def shell (i e : ℕ) (t : ℝ) : Set R3 :=
  {x ∈ p.room i t | i < e → p.size (i+1) ≤ dist x (p.center (i+1) t)}

/-- Physical claims of Paper V §8 (including 8.1, 8.2). -/
structure Good (g : Meter) (n P : ℝ) extends p.toPlume.Good n P where
  length : p.ℓ 0 = 1
  start : p.τ 0 = 0
  duration (e) : p.duration e ∈ Icc (1/2) 2
  limit : Tendsto p.τ atTop (nhds p.T)
  site (z) : SingularSite p.T z p.vel ↔ z = p.z
  kinetic : ∀ t ∈ Ico 0 p.T, ‖(SobolevSolution.solution ν 1 p.f t).toL2‖ ≤ ‖p.f.toL2‖
  grad (e) : ∀ t ∈ p.epoch e, ∀ x, ‖fderiv ℝ (p.vel t) x‖ ≤ P / p.ℓ e ^ 2
  /-- A supplemental higher-order estimate. No uniformity of its
  coefficient required. -/
  decay : ∃ C > 0, ∀ t ∈ Ico 0 p.T, ∀ x, dist x p.z ≤ 1 →
    let r := Real.sqrt (2 * (p.T - t)) + dist x p.z
    JetBoundAt 3 1 r (p.vel t) x (C / r)
  -- clocks and motion
  zero (e) : p.date e 0 = p.τ e
  endpt (e) : p.date e g.K = p.τ (e+1)
  order (e) : ∀ j < g.K, p.date e j ≤ p.date e (j+1)
  live (e) : ∀ j < g.K, p.date e j < p.date e (j+1) ↔ g.live j
  init (i) : p.center i (p.τ i) = p.O i
  continuous (i) : Continuous (p.center i)
  cheap : ∀ i e j, i ≤ e → g.live j → ‖p.boost i e j‖ ≤ P
  march : ∀ i e j, i ≤ e → g.live j → ∀ t ∈ Icc (p.date e j) (p.date e (j+1)),
    p.center i t =
      p.center i (p.date e j) + ((t - p.date e j) / p.ℓ i) • p.U i (p.boost i e j)
  -- rooms
  width : p.radius ∈ Icc 1 (P/2)
  near : ∀ i > 0, ∀ t ∈ Ico (p.τ i) p.T, ∀ x ∈ p.room i t, dist x p.z ≤ P * p.ℓ i
  nest (i) : ∀ t ∈ Ico (p.τ (i+1)) p.T, ‖p.child i t‖ ≤ p.radius / 4
  /-- Shell bound, with margin at inner edge and no outer cutoff. -/
  layer : ∀ i e, i ≤ e → ∀ t ∈ p.epoch e, ∀ x,
    (i < e → p.size (i+1) / 10 ≤ dist x (p.center (i+1) t)) →
    p.ℓ i * ‖p.vel t x‖ + p.ℓ i ^ 2 * (‖curl (p.vel t) x‖ + ‖fderiv ℝ (p.vel t) x‖) ≤ P
  birth : ∀ i > 0, ∀ x ∈ p.room i (p.τ i), p.ℓ i ^ 2 * ‖curl (p.vel (p.τ i)) x‖ < 0.01
  lateral : ∀ i > 0, ∀ t ∈ Ico (p.τ i) p.T, ∀ x, dist x (p.center i t) = p.size i →
    p.ℓ i ^ 2 * ‖curl (p.vel t) x‖ < 0.01
  peak : ∀ i > 0, ∃ t ∈ Ico (p.τ i) (p.τ (i+1)), ∃ x ∈ p.room i t, P⁻¹ ≤ p.ℓ i * ‖p.vel t x‖

/-- Locking across all ages of a slot. Includes exponential estimates for
length ratio and rotation discrepancy via `Plume.LocksWith`. -/
structure LocksWith (q : Persistence ν) (g : Meter) (σ : ℕ) : Prop
    extends p.toPlume.LocksWith q.toPlume σ where
  /-- `L¹` discrepancy of dᵢ, on every finite prefix of epochs. -/
  clock : ∃ δ : ℕ → ℝ, Decays δ ∧ ∀ i > 0, ∀ k,
    ∑ e ∈ Finset.Ico i k, ∑ j ∈ Finset.range g.K,
      |p.mass i e j - q.mass (i+σ) (e+σ) j| ≤ δ i
  offset : ∃ δ : ℕ → ℝ, Decays δ ∧ ∀ i > 0, ∀ e > i, ∀ j, g.live j → ∀ u ∈ Icc 0 1,
    dist (p.child i (p.when e j u)) (q.child (i+σ) (q.when (e+σ) j u)) ≤ δ i
  impulse : ∃ δ : ℕ → ℝ, Decays δ ∧ ∀ i > 0, ∀ e ≥ i, ∀ j, g.live j →
    dist (p.boost i e j) (q.boost (i+σ) (e+σ) j) ≤ δ i
  layer : ∃ δ : ℕ → ℝ, Decays δ ∧ ∀ i > 0, ∀ e ≥ i, ∀ j, g.live j → ∀ u ∈ Icc 0 1, ∀ y,
    p.posn i (p.when e j u) y ∈ p.shell i e (p.when e j u) →
    dist (p.read i (p.when e j u) y) (q.read (i+σ) (q.when (e+σ) j u) y) ≤ δ i

end Persistence

/-- The synchronized family of physical histories, Theorem 8.3. -/
structure Annals (A : Set (Plume ν)) (n P : ℝ) where
  histories : Set (Persistence ν)
  grid : Meter
  projects : Persistence.toPlume '' histories = A
  starter : Starter A
  good : ∀ p ∈ histories, Persistence.Good p grid n P
  locks : ∀ p ∈ histories, ∀ q ∈ histories, ∀ σ ≤ 1, Persistence.LocksWith p q grid σ

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
end

/-!
# The cascade construction and its return

Paper V §§8–15.

`BoxTheory`: from the synchronized family to the profile results (§9).
See `Construction/Produce.lean` for actual existence at the desired powers
(§§8–9 combined).
`SagaTheory`: the small part needed for Theorem 1.5 as a corollary.

* Unit-viscosity states: as in `Story`, our choice of reference phase
  (elapsed zero) corresponds to s=0 in raw units.
* Weak norm is the level-set quasinorm with strict inequality.
-/

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open Set Filter _root_.MeasureTheory
open scoped Analysis.VectorCalculus.FastVector Analysis.HeatKernel.FastLp FastSpace ENNReal

def curlLevel (f : ℝ → R3 → R3) (s : ℝ) (x : R3) : ℝ :=
  ‖curl (f s) x‖ / 2

structure CurlTests (f : ℝ → R3 → R3) (D P : ℝ) : Prop where
  bounded (s) : BddAbove (range (curlLevel f s))
  continuous : Continuous (fun s => ⨆ x, curlLevel f s x)
  average (a : ℝ) : 1/4 < (∫ s in a..a+D, ⨆ x, curlLevel f s x) / D
  gap : ∀ z, ∀ z' ∈ connectedComponentIn {w : ℝ × R3 | 0.03 < curlLevel f w.1 w.2} z,
    |z.1 - z'.1| ≤ Real.log (100 * P) / 2

/-- Weak L³ level quasinorm. -/
def weakSize (f : R3 → R3) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ (_ : 0 < t),
    ENNReal.ofReal t * volume {x | t < ‖f x‖} ^ (1/3 : ℝ)

/-- One choice of `C_a`. -/
def sizeFee (a : ℝ≥0∞) : ℝ :=
  1 + (eLpNorm (fun x : R3 => (1 + ‖x‖)⁻¹) a volume).toReal

structure Sizes (p : ProfileClass) (Q V : ℝ) : Prop where
  strong : ∀ y ∈ p.poses, ∀ a : ℝ≥0∞, 3 < a →
    eLpNorm y.bcf a volume ∈
    Icc (ENNReal.ofReal (Q⁻¹ * V ^ (1 + 3 * a⁻¹.toReal)))
      (ENNReal.ofReal (sizeFee a * Q * V ^ (1 + 3 * a⁻¹.toReal)))
  weak : ∀ y ∈ p.poses,
    weakSize y.bcf ∈ Icc (ENNReal.ofReal (Q⁻¹ * V^2)) (ENNReal.ofReal (Q * V^2))

structure Epic (n P Q V : ℝ) (A : Set (Plume (V^2)⁻¹)) where
  four_le : 4 ≤ n
  starts : A.Nonempty
  story : Story A n P V -- §§9.1–3 and basin interior
  -- Proposition 9.4
  curl : CurlTests (rawState story.h) story.D P
  unit : CurlTests (fun s => (F s story.y).bcf) story.D P
  /-- Shift of the reference phase changes shape modulo rotations. -/
  shape : ∃ s, ∀ g : O3,
    rawState story.h s ≠ (fun x => g (rawState story.h 0 (g⁻¹ x))) ∧
    F s story.y ≠ rotate g story.y
  -- Proposition 9.5
  sizes : Sizes story.profile Q V
  escapes : ∀ y ∈ story.profile.poses, n ≤ ‖y‖

class BoxTheory : Prop where
  tell : ∃ L : ℝ, 0 < L ∧ ∀ n P Q V : ℝ, 4 ≤ n → n ≤ P → L ≤ P →
    P^100000 ≤ Q → Q ≤ V → ∀ {A}, Annals A n P → Nonempty (Epic n P Q V A)

class SagaTheory : Prop where
  large (C : ℝ) : ∃ p : ProfileClass, p.Moving ∧ (interior p.basin).Nonempty ∧
    ∀ y ∈ p.poses, C ≤ ‖y‖

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
