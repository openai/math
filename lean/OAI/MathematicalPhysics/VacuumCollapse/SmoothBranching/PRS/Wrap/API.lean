module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicLadder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Links

/-!
# Paths through ready stations

Wraps up the density and steering argument, including the nonlinear
passage to connected families through station neighborhoods.
Compare PRS I.C.6, I.E; the connections here need not follow a given family
with prescribed accuracy. See `Play` for the result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Render.Gas
open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-- A raw station, late enough for steering and density at the desired
orders. Top raw regularity budget `N` fixed first; rate test order
`n` may be arbitrarily larger still. -/
structure Ready (test : Pair.Test) (N n : ℕ) (B : Box) : Prop where
  high : B.High N
  extra : ∀ i, B.p.Small i n
  spread : |B.p.b false - B.p.b true| < 0.001
  long : ∀ i, B.p.c i ≠ -1
  live : B.p.Live
  late : ∃ i, B.p.AxisPass test i ∧ ∀ k : ℕ, 2 * B.p.b i ≠ k

structure Node (l n : ℕ) (y : Seed) : Prop where
  gas : Vacuum.MacroSeed l y
  lit : Vacuum.Lit y.1
  gentle : Damping.Gentle n y.1
  bare : Course.Bare n 1 y.1

structure Stirred (l n : ℕ) (y : Seed) : Prop extends Node l n y where
  course : Course n 1 y.1

abbrev Join (l : ℕ) (P : Seed → Prop) := (seedC (gasMode 2) l).Links P

/-- At every ready station we have "heads" – tips of arcs to the
station. They pass the full geometry test (`Stirred`), not just its
north-south-free version (`Node`), and heads over the two ends of a
continuous family can themselves be joined through the full test.
-/
structure Play (test : Pair.Test) (l N : ℕ) (Head : ℕ → Box → Seed → Prop) : Prop where
  station : ∀ n B, Ready test N n B →
    Node l n B.seed ∧
    Gas.light B.g (B.launch ^ 2) = B.root ^ 2 ∧
    (B.p.Distinguished test → ∀ σ : ℝ, 0 ≤ σ →
      Cone.Center.WeightedDense σ B.seed)
  exists_head : ∀ n B, Ready test N n B → ∃ y, Head n B y
  spoke : ∀ n B y, Head n B y →
    Stirred l n y ∧ Join l (Node l n) y B.seed
  mono : ∀ n m B y, n ≤ m → Head m B y → Head n B y
  path (n) (F : unitInterval → Box) : (∀ i, Ready test N n (F i)) →
    (∀ i, (seedC (gasMode 2) N).Tendsto (fun j => (F j).seed) (𝓝 i) (F i).seed) →
    ∀ x y, Head n (F 0) x → Head n (F 1) y → Join l (Stirred l n) x y

class API : Prop where
  play : ∀ l, ∀ᶠ N in atTop, ∀ test, Spec.Sound test → ∃ Head, Play test l N Head

variable {test : Pair.Test} {F : ℝ → Pair} {B : Pair → Box}

theorem ready (hf : Pair.Stair test F) (hb : Box.Maker B) (N n : ℕ) (hN : 2 ≤ N) :
    ∀ᶠ t in atTop, Ready test N n (B (F t)) := by
  have hs (k : ℕ) : ∀ᶠ t in atTop, ∀ i, (F t).Small i k :=
    eventually_all.mpr (fun i => (hf.slow i).eventually (eventually_gt_atTop _))
  have hc : ∀ᶠ t in atTop, ∀ i, (F t).c i ≠ -1 :=
    eventually_all.mpr fun i =>
      ((hf.long i).eventually (eventually_gt_atTop (-1))).mono (fun _ h => h.ne')
  filter_upwards [hs N, hs n, hc, eventually_gt_atTop 0, hf.late] with t h hs hc ht he
  refine ⟨hb.high (hf.valid _) hN h, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hb.pair]
  · exact hs
  · exact hf.spread t
  · exact hc
  · exact (hf.live t).mpr ht
  · exact he

variable {N n m : ℕ} {S : Box}

theorem Ready.of_le (h : Ready test N n S) (hm : m ≤ n) : Ready test N m S :=
  { h with extra := fun i => (h.extra i).mono hm }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Wrap
