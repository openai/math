module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# From an AF box to the calibrated news

ADc1, Zc6.1. We propagate the **round scale** and cut frame from the static
corner of a conformal box. The parameter is retarded time with the same
static convention on both sides. Thus on the incoming box we are in reversed
orientation; in either case a future null boundary in box time.

Definitions use the metric description in finite retarded time. In particular
the shear uses just a null second form at Scri itself, in the transported
calibration (no full Bondi chart required).

Only use these constructions with the appropriate box hypotheses and in their
valid range: through the top (all times if quiet); and angular argument
`x : V 3` nonzero. The physical meaning at the very early end (before the
first cut) is given simply by static continuation, shear and news zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Matrix Matrix.Norms.Elementwise

variable (b : Box)

/-- Retarded time of the static bend cut. -/
def early : ℝ :=
  -Static.Raw.star 1 (Static.Raw.areal 1 (10 * b.R))

/-- Generator position and scale at `early`. Indeed the conformal factor in
the box there differs from that of the standard round chart by the factor R (at the cut, as a ratio). -/
def rim (x : V 3) : V 4 × ℝ :=
  (tx 0 ((10 * b.R) • dir x), b.R⁻¹)

/-- Generator ODE started at the rim. Transport a scale factor c to
the round frame g_B = c²g, with
`∇Ω(log c) = -□Ω / 4` on Scri. Use as generator
`∇_B(c Ω)`, which there equals `c⁻¹∇Ω`. -/
def gen : Evolution (V 4 × ℝ) :=
  odeC fun z =>
    let p := z.2.1
    (z.2.2⁻¹ • Coord.gradUp b.c.g b.c.Ω p,
      -((b.c.g p)⁻¹ * Coord.hessian b.c.g b.c.Ω p).trace / 4)

/-- Calibrated cuts: position. -/
def cut (u : ℝ) (x : V 3) : V 4 :=
  (b.gen.flow b.early (b.rim x) u).1

/-- Calibrated cuts: scale. -/
def scale (u : ℝ) (x : V 3) : ℝ :=
  (b.gen.flow b.early (b.rim x) u).2

/-- Transport within the box through the specified retarded time. -/
def Runs (u : ℝ) (x : V 3) : Prop :=
  b.early ≤ u ∧ b.gen.Lives b.early (b.rim x) u ∧
    ∀ v ∈ Icc b.early u, b.cut v x ∈ b.K

/-- Hitting the top of the box (finite windows and folds). -/
def final (x : V 3) : ℝ :=
  Classical.epsilon fun u => b.Runs u x ∧ b.w (b.cut u x) = 0

/-- Horizon cut, for the fold. -/
def last (x : V 3) : ℝ :=
  Classical.epsilon fun u => b.Runs u x ∧ b.w (b.cut u x) = b.a

def IsTransverse (u : ℝ) (x : V 3) (v : V 4) : Prop :=
  let p := b.cut u x
  bil (b.c.g p) v v = 0 ∧
    (∀ i, bil (b.c.g p) v (pd i (b.cut u) x) = 0) ∧
    b.scale u x * fderiv ℝ b.c.Ω p v = 1

/-- Bondi transverse null normal L. Null and orthogonal to the cut,
with d(c Ω)(L) = 1. -/
def transverse (u : ℝ) (x : V 3) : V 4 :=
  Classical.epsilon (b.IsTransverse u x)

/-- Twice the null second form in the round gauge, trace free, evaluated
with extrinsic tensor slots at the unit sphere. Indeed the conformal
scale contributes its square to the null second form (for fixed L),
modulo trace terms. -/
def shear (z : V 4) : Mat 3 3 :=
  let u := z 0
  let x := dir (sp z)
  let B := Coord.second b.c.g (b.cut u) x (b.transverse u x)
  if u < b.early then 0 else
    (2 * b.scale u x ^ 2) • (B - (B.trace / 2) • (1 - Matrix.vecMulVec x x))

/-- Bondi news in static calibration. -/
def news : V 4 → Mat 3 3 := pd 0 b.shear

/-! ### Also: a time bound fixed from a quiet box

This number is used for incoming ray windows in singular experiments.
Catch rays from a compact part of the initial disk at Scri, with a strict
negative derivative of Ω there.
-/

def Catches (c : ℝ) : Prop :=
  ∃ lo > b.early, ∀ y : V 3, rad y ≤ 1 → ∀ v : V 4,
    v 0 = 1 → bil (b.c.g (tx 0 y)) v v = 0 →
      ∃ u x, lo < u ∧ |u| < c ∧ x ≠ 0 ∧
        ∃ γ t, 0 < t ∧ (Lor.ofSlice b.c.g).GeoOn γ (Icc 0 t) ∧
          γ 0 = ⟨tx 0 y, v⟩ ∧
          (∀ s ∈ Icc (0 : ℝ) t, (γ s).base ∈ b.K) ∧
          (γ t).base = b.cut u x ∧
          fderiv ℝ b.c.Ω (b.cut u x) (γ t).vec < 0

def catchBound : ℝ :=
  max 1 (Classical.epsilon b.Catches)

lemma catchBound_pos : 0 < b.catchBound :=
  lt_of_lt_of_le zero_lt_one (le_max_left ..)

/-! ### Calibration facts -/

open scoped ContDiff

/-- News and calibration validity. In particular every regular Scri point
of the box lies on one cut with unique angular label. -/
structure Calibration (k : ℕ∞ω) : Prop where
  onScri {u x} : x ≠ 0 → b.Runs u x →
    b.c.Ω (b.cut u x) = 0 ∧ fderiv ℝ b.c.Ω (b.cut u x) ≠ 0 ∧ 0 < b.scale u x
  cover {p} : p ∈ b.K → b.c.Ω p = 0 → fderiv ℝ b.c.Ω p ≠ 0 →
    ∃ u x, x ≠ 0 ∧ b.Runs u x ∧ b.cut u x = p
  unique {u x v y} : x ≠ 0 → b.Runs u x → y ≠ 0 → b.Runs v y →
    b.cut u x = b.cut v y → u = v ∧ dir x = dir y
  cut_cd {u x} : x ≠ 0 → b.Runs u x →
    ContDiffAt ℝ k (Function.uncurry b.cut) (u, x)
  round {u x} : rad x = 1 → b.Runs u x →
    b.scale u x ^ 2 • Coord.pullback (b.cut u) b.c.g x =
      (1 - Matrix.vecMulVec x x : Mat 3 3)
  transverse_iff {u x v} : rad x = 1 → b.Runs u x →
    (b.IsTransverse u x v ↔ v = b.transverse u x)
  regularity {u x} : x ≠ 0 → u < b.early ∨ b.Runs u x →
    ContDiffAt ℝ (k + 1) b.shear (tx u x) ∧ ContDiffAt ℝ k b.news (tx u x)
  news_stf {u x} : x ≠ 0 → u < b.early ∨ b.Runs u x →
    (b.news (tx u x)).IsSymm ∧ (b.news (tx u x)).trace = 0 ∧ b.news (tx u x) *ᵥ x = 0
  news_zero {u x} : x ≠ 0 → u ≤ b.early → b.news (tx u x) = 0

structure PastCalibration : Prop extends b.Calibration ∞ where
  runs {u x} : x ≠ 0 → b.early ≤ u → b.Runs u x
  news_cd {u x} : x ≠ 0 → ContDiffAt ℝ ∞ b.news (tx u x)
  catches : b.Catches b.catchBound

structure WindowCalibration (k : ℕ∞ω) : Prop extends b.Calibration k where
  final_cd {x} : x ≠ 0 → ContDiffAt ℝ k b.final x
  early_lt_final {x} : x ≠ 0 → b.early < b.final x
  runs_iff {u x} : x ≠ 0 → (b.Runs u x ↔ u ∈ Icc b.early (b.final x))
  top_iff {u x} : x ≠ 0 → b.Runs u x → (b.w (b.cut u x) = 0 ↔ u = b.final x)
  news_cd {u x} : x ≠ 0 → u ≤ b.final x → ContDiffAt ℝ k b.news (tx u x)

structure FoldCalibration (k : ℕ∞ω) : Prop extends b.WindowCalibration k where
  last_cd {x} : x ≠ 0 → ContDiffAt ℝ k b.last x
  last_between {x} : x ≠ 0 → b.last x ∈ Ioo b.early (b.final x)
  last_iff {u x} : x ≠ 0 → b.Runs u x → (b.w (b.cut u x) = b.a ↔ u = b.last x)
  pre_iff {u x} : x ≠ 0 → b.Runs u x → (b.a < b.w (b.cut u x) ↔ u < b.last x)

class NewsAPI : Prop where
  past_calibration {b : Box} {d} : b.Past d → b.PastCalibration
  window_calibration {b : Box} {d} : b.Future d → b.WindowCalibration ∞
  fold_calibration {b : Box} {k n : ℕ∞ω} {d sec} :
    b.Fold n d sec → k + 100 ≤ n → k ≤ ∞ → b.FoldCalibration k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box
