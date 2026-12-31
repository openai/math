module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.Center
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Polaris.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Column

/-!
# Primary scattering and spectral selection: interfaces

PRS I.C and SB Rb.

* `Spectral`: availability of a staircase with good spectral properties.
* `WheelAPI`: intermediate result on an analytic arc of primaries.
  Includes the scattering matrices, with the data needed for meromorphic
  continuation, as well as a large-frequency injectivity theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Sphere Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastInstances.Normed Tempo
open Polaris

variable {m : ℕ}

/-- Homogeneous solution (reduced equations) on the primary,
with center seed. -/
def Inbound (p : Pair) (i : Bool) (lam : ℂ) (n : ℕ)
    (seed : Seed m) (v : Column m) (P : Profile m) : Prop :=
  P.Starts (seed lam v) ∧
    ∀ y ∈ Ioo (-4) (p.c i), ReducedAt (p.rad i) lam n 0 P y

/-- What the spectral test implies in the strong regime:
prescribe horizon data (the metric and transverse gas), and
meet them exactly by a center-regular correction on the primary. -/
def Sound (test : Pair.Test) : Prop :=
  ∀ m, ∃ seed : Seed m, Seeds m seed ∧
    ∀ (p : Pair), p.Valid → ∀ (i : Bool) (lam : ℂ), 0 ≤ lam.re →
      test (p.half i) m lam → ∀ (n : ℕ), 6 ≤ n → p.Small i (n+2) →
        ∀ (u : Polar m) (b : BandData m), ContDiff ℝ n b →
          ∃ v P M, Inbound p i lam n seed v P ∧
            Trace (p.rad i) (p.c i) (𝓝[<] (p.c i)) P M b ∧ M.1 = u

class Spectral : Prop where
  stair : ∃ test, Sound test ∧ Seam.ColumnsGood test ∧ ∃ G, Pair.Stair test G

/-! ## Analytic arc interface -/

/-- Compatibility of the reduced and full equations on the
primary, for data respecting the center condition. -/
def FullCompact (p : Pair) (i : Bool) (lam : ℂ) (seed : Seed m) : Prop :=
  ∀ v P, Inbound p i lam 6 seed v P →
    ∀ y ∈ Ioo (-4) (p.c i), FullAt (p.rad i) lam 0 P y

abbrev wheel (m : ℕ) : Polaris.World where
  U := .of (Polar m)
  W := .of (Data m)
  D := .of (TF m)
  F := .of (Data m)
  G := .of (BandData m)

/-- Scattering matrix; input center column and turn gas, output
metric and transverse gas at the horizon. -/
abbrev Scatter (m : ℕ) :=
  (Column m × BandData m) →L[ℂ] Polar m × BandData m

structure Scatters (p : Pair) (i : Bool) (lam : ℂ) (seed : Seed m)
    (W : Scatter m) : Prop where
  /-- Outcomes for any classical profile with traces are given by W. -/
  captures : ∀ v P, Inbound p i lam 1 seed v P →
    ∀ (u : Polar m) (b : BandData m),
      Tendsto (fun y => (P.state y).1) (𝓝[<] (p.c i)) (𝓝 u) →
      (∀ e ∈ Icc (1.6 : ℝ) 1.9,
        Tendsto (fun y => P.gas y (Pair.zTr ((p.rad i).q y) e)) (𝓝[<] (p.c i)) (𝓝 (b e))) →
      ∃ turn, W (v,turn) = (u,b) ∧
        (v = 0 → turn = 0 → ∀ y ∈ Ioo (-4) (p.c i), P.IsAt y 0)
  /-- Strong realization in the other direction. -/
  realizes : ∀ n, 6 ≤ n → p.Small i (n+2) →
    ∀ v turn (u : Polar m) (b : BandData m), W (v,turn) = (u,b) → ContDiff ℝ n b →
      ∃ P M, Inbound p i lam n seed v P ∧
        Trace (p.rad i) (p.c i) (𝓝[<] (p.c i)) P M b ∧ M.1 = u
  congr : ∀ v v' turn, seed lam v = seed lam v' → W (v,turn) = W (v',turn)
  vacuum : ¬p.Live → Function.Injective ((wheel m).block W)

class WheelAPI : Prop where
  scattering : ∀ G i L, Pair.Arc G i L →
    ∀ m seed, Seeds m seed →
    (∀ a ∈ Icc 0 L, ∀ z : ℂ, 0 ≤ z.re → FullCompact (G a) i z seed) →
    ∃ W : ℝ → ℂ → Scatter m,
      Polaris.Schedule (m := wheel m) L (fun a => (G a).b i) W ∧
      (∀ a ∈ Icc 0 L, ∀ z : ℂ, 0 ≤ z.re → Scatters (G a) i z seed (W a z)) ∧
      ∃ K, ∀ a ∈ Icc 0 L, ∀ z : ℂ, 0 ≤ z.re → K < ‖z‖ →
        Function.Injective ((W a z).comp (wheel m).square)

/-- The compatibility result required for spectral testing.
Only concerns a homogeneous profile, strictly inside the horizon. -/
class Compatibility : Prop where
  compact : ∀ p : Pair, p.Valid → ∀ i (lam : ℂ), 0 ≤ lam.re →
    ∀ m seed, Seeds m seed → FullCompact p i lam seed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
