module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Issue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Plate

/-!
# Initial setup for controlled PEC sweeps

ADn3 and ADp. We prepare the reference solution and its gauge on a chamber,
and the data controls for a PEC experiment. We fix both the gauge (including
marking) and a scale change (to be undone on reading off spacetimes).

The control to slice-data map:
* continuous in high finite regularity;
* a local Lipschitz property at lit points, with smooth data and all
  orders if in smooth mode;
* triangular dependence for a family of masks;
* access to pulses at lit points across the interface, in the corresponding
  masks.

The pulse property here is a secant estimate for this map, in the PEC
state variables. It is formulated with two limits: taking short pulses,
and examining arbitrarily short secants for a given pulse. The control of
errors is qualitative but through neighborhoods (see `Paint`), and applies
even for secants with drifting base point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false
@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open Sweep CEFE
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open TopologicalSpace

structure Foundation (E : Type) [AddCommGroup E] [Module ℝ E] where
  plate : Gauge.Plate
  mother : V 4 → State
  scale : V 4 → ℝ
  U : Set E
  bottom : E → V 3 → State
  vent : Set (V 4)
  σ : ℝ
  directions : (V 3 → ℝ) → Submodule ℝ E

namespace Foundation
open scoped PayGrade

variable {E : Type} [AddCommGroup E] [Module ℝ E] (F : Foundation E) (L : Lens)

abbrev P : Problem :=
  F.plate.problem drum

def lit : Set (V 3) :=
  {x | tx 0 x ∈ L.B.K ∩ F.vent}

/-- Ample finite regularity for the PEC estimates. -/
def order : ℕ := 10^12 * L.mode.w

/-- Regularity needed on the phase for a launch through `volume m`. -/
def issue (m : ℕ) : ℕ := 1000*m + 10000

def Allows (m : ℕ) : Prop :=
  issue m ≤ L.mode.level (order L)

attribute [fees] order issue Allows

/-- Setting in a gauge for PEC. `scale` is a positive multiplier for
the defining function, with corresponding conformal metric change. -/
structure Baseline : Prop where
  scale_cd : ContDiff ℝ ∞ F.scale
  scale_pos : ∀ p, 0 < F.scale p
  tag : ∀ p ∈ band L.B.R, p ∈ drum.wall → F.plate.z p = cylMap (L.mark p)
  metric : ∀ p ∈ band L.B.R,
    F.P.metric F.mother p = F.scale p ^ 2 • L.B.g₀ p
  factor : ∀ p ∈ band L.B.R, (F.mother p).I.Ω = F.scale p * depth p
  regular : ∀ p ∈ band L.B.R,
    ContDiffAt ℝ (order L) F.mother p ∧ F.plate.Valid drum (order L) p
  exact : ∀ p ∈ band L.B.R ∩ drum.tube, F.P.Sol drum F.mother p ∧ F.P.Nice drum p
  smooth : ∀ p ∈ L.clear, SmoothNear F.mother p ∧ F.plate.Valid drum ∞ p

def cof (u : E) (x : V 3) : Mat 4 4 :=
  (F.bottom u x).cof (F.P.a (tx 0 x))

def metric (u : E) (x : V 3) : Mat 4 4 :=
  ((F.bottom u x).raw 1 (F.P.a (tx 0 x))).metric

def sec (v u : E) (t : ℝ) : V 3 → State :=
  t⁻¹ • (F.bottom v - F.bottom u)

variable [TopologicalSpace E]

def slide (u : E) : Filter (Step × E × ℝ) :=
  pulseFilter.curry (𝓝 u ×ˢ 𝓝[≠] 0)

/-- Access from a given script with any (order L) pulse and directions in
the specified mask. -/
def Fires (n : ℕ) (u : E) (m φ : V 3 → ℝ) (a : Script) : Prop :=
  ∀ r : ℕ, ∃ dir : Step → E,
    (∀ i, dir i ∈ F.directions m) ∧
    ∀ x ∈ F.lit L,
      Faint n (slide u) (fun z =>
        F.sec (z.2.1 + z.2.2 • dir z.1) z.2.1 z.2.2 - render r φ a z.1) x

structure Ready : Prop extends F.Baseline L where
  vent : L.Vent F.vent
  full : ∀ p ∈ band L.B.R ∩ drum.tube, F.P.Full F.mother 1 p
  open_control : IsOpen F.U
  zero : 0 ∈ F.U
  positive : 0 < F.σ
  low : ∀ u ∈ F.U, ∀ x, tx 0 x ∈ L.B.K →
    ∀ᶠ y in 𝓝 x, TendsCAt (order L) (𝓝 u) F.bottom (F.bottom u) y
  corner : ∀ u ∈ F.U, ∀ x ∈ drum.rim,
    SmoothNear (F.bottom u) x ∧ F.P.Corner drum (F.bottom u) x

  start : ∀ x, tx 0 x ∈ L.B.K → F.bottom 0 =ᶠ[𝓝 x] F.mother ∘ tx 0
  pre : ∀ u ∈ F.U, ∀ x, tx 0 x ∈ L.B.K →
    L.B.A x < 0 → F.bottom u =ᶠ[𝓝 x] F.bottom 0
  support : ∀ u ∈ F.U, ∀ v ∈ F.U, ∀ m,
    Box.Mask F.σ m → v - u ∈ F.directions m →
    ∀ x, tx 0 x ∈ L.B.K → L.B.A x < m x → F.bottom v =ᶠ[𝓝 x] F.bottom u

  smooth_lit : L.mode.smooth → ∀ u ∈ F.U, ∀ x ∈ F.lit L, SmoothNear (F.bottom u) x
  initial : ∀ u ∈ F.U, ∀ x ∈ F.lit L, ∀ᶠ y in 𝓝[drum.base] x, F.P.Initial (F.bottom u) 1 y
  rises : L.mode.smooth → ∀ n, ∀ u ∈ F.U, ∀ x ∈ F.lit L, Rises n (𝓝 u) F.bottom (F.bottom u) x
  stable : ∀ n, Allows L n → ∀ u ∈ F.U,
    ∀ {ι : Type} {l : Filter ι} {v w : ι → E} {t : ι → ℝ},
      Tendsto v l (𝓝 u) → Tendsto w l (𝓝 u) → Tendsto t l (𝓝[≠] 0) →
      Tendsto (fun i => (t i)⁻¹ • (w i - v i)) l (𝓝 0) →
      ∀ x ∈ F.lit L, Faint n l (fun i => F.sec (w i) (v i) (t i)) x

  launch : ∀ n, Allows L n → ∀ u ∈ F.U, ∀ x ∈ F.lit L, 0 < L.B.A x →
    ∀ m, Box.Mask F.σ m → m x < L.B.A x →
    Thread (F.cof u x) 0 →
    ∀ ξ, Wav (F.metric u x) ξ →
    ∀ φ : V 3 → ℝ, ContDiff ℝ (issue n) φ → grad φ x = sp ξ →
    ∃ a, Launch (volume n) x (F.cof u x) ξ a ∧ ∀ i, F.Fires L n u m φ (a i)

end Foundation

class FoundationAPI : Prop where
  build {L : Lens} :
    L.Focus →
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E),
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ IsCompletelyMetrizableSpace E ∧
      ∃ F : Foundation E, F.Ready L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
