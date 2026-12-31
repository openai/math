module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.API
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Kernels via fan tests

We read a wave against a family of tests, pushed along a fan of rear rays.
For a receiver label `l`, the ray runs from a fixed time to the vertex time
`stop l`. At the beginning we ramp in the reading, while the wave should still
vanish (e.g., in a collar near the rim); toward the vertex we cut the test off
smoothly at a variable truncation scale. Labels use the same splitting as packet
labels, identified with `V 3`.

Given a wave specified weakly by a testing functional `W`, we express the
truncated read-off as a density in the label. `Fit` specifies the value at one
label using such a density on some neighborhood; `Probe` specifies a limit as
the truncation scale goes to zero. We describe also the passage to a kernel for
reading any packet waveform satisfying the single-packet equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Stab.Port Stab.Port.Control MeasureTheory Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open Shard (Test)

sb_fix_matrix

structure Fan where
  /-- Ramp start. -/
  lo : ℝ
  /-- Ramp end. -/
  hi : ℝ
  stop : V 3 → ℝ
  x : V 4 → V 4
  time_x (y : V 4) : x y 0 = y 0
  amp : V 4 → Ten ℝ

namespace Fan

variable (F : Fan)

def ramp (t : ℝ) : ℝ := Real.smoothTransition ((t - F.lo) / (F.hi - F.lo))

def cover (y : V 4) : Prop := y 0 ∈ Icc F.lo (F.stop (sp y))

def base (y : V 4) : Ten ℝ :=
  F.ramp (y 0) • F.amp y

def weight (δ : ℝ) (y : V 4) : Ten ℝ :=
  Real.smoothTransition ((F.stop (sp y) - y 0) / δ - 1) • F.base y

/-- On a set of labels, the fan is smoothly parametrized and nonsingular up to
but not including its vertex. -/
structure Good (L : Set (V 3)) : Prop where
  ramp_lt : F.lo < F.hi
  before_stop (l) : l ∈ L → F.hi < F.stop l
  cd_stop (l) : l ∈ L → ContDiffAt ℝ ∞ F.stop l
  cd_x (y) : sp y ∈ L → F.cover y → ContDiffAt ℝ ∞ F.x y
  cd_amp (y) : sp y ∈ L → F.cover y → ContDiffAt ℝ ∞ F.amp y
  det (y) : sp y ∈ L → y 0 ∈ Ico F.lo (F.stop (sp y)) → (jacmat F.x y).det ≠ 0

abbrev Tester := (V 4 → Ten ℝ) → ℝ

/-- `f` is a test corresponding to the label test function `ψ`. -/
def Push (δ : ℝ) (ψ : V 3 → ℝ) (f : V 4 → Ten ℝ) : Prop :=
  ∀ b : V 4 → Ten ℝ, Continuous b →
    (∫ x, f x ⬝ᵥ b x) = ∫ y, ψ (sp y) * (F.weight δ y ⬝ᵥ b (F.x y))

def Fit (W : Tester) (δ : ℝ) (l : V 3) (v : ℝ) : Prop :=
  ∃ (L : Set (V 3)), IsOpen L ∧ l ∈ L ∧ ∃ K : V 3 → ℝ, K l = v ∧ ContinuousOn K L ∧
    ∀ {ψ f}, Test L ψ → Test univ f → F.Push δ ψ f →
      W f = ∫ u, K u * ψ u

def Probe (W : Tester) (l : V 3) (v : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, Tendsto k (𝓝[>] 0) (𝓝 v) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), F.Fit W δ l (k δ)

def Bounded (W : Tester) (l : V 3) (C : ℝ) : Prop :=
  ∀ δ > 0, ∃ v, F.Fit W δ l v ∧ |v| ≤ C

def InWindow (D : Set (V 4)) (L : Set (V 3)) : Prop :=
  ∀ y : V 4, sp y ∈ L → F.cover y → F.x y ∈ D

def Linear (W : Tester) : Prop :=
  ∀ (a : ℝ) f g, W (a • f + g) = a * W f + W g

/-! ## Frame covariance -/

def relabel (σ a : ℝ) (l : V 3) : V 3 :=
  tx (a + σ * l 0) (sp l)

/-- Compare a fan and tester to the pair viewed in a zoom window. In the second
alternative for `ramp`, the zoom window only sees a later portion of the physical
one, and the early part has vanishing response. `cost` allows an overall amplitude
factor in the physical reading. -/
structure Match (W : Tester) (F' : Fan) (W' : Tester)
    (σ a : ℝ) (x : V 4) (D D' : Set (V 4)) (L L' : Set (V 3)) (cost : ℝ) : Prop where
  good : F.Good L
  open_L : IsOpen L
  open_L' : IsOpen L'
  relabel_mem : MapsTo (relabel σ a) L' L
  window : F.InWindow D L
  window' : F'.InWindow D' L'
  positive : 0 < σ
  on_stop (l) : l ∈ L' → F.stop (relabel σ a l) = x 0 + σ * F'.stop l
  lo_lt : F'.lo < F'.hi
  before_stop (l) : l ∈ L' → F'.hi < F'.stop l
  on_curve (y) : sp y ∈ L' → F'.cover y →
    let z := tx (x 0 + σ * y 0) (relabel σ a (sp y))
    F.x z = x + σ • F'.x y ∧ F.amp z = F'.amp y
  linear : Linear W
  linear' : Linear W'
  ramp :
    (F.lo = x 0 + σ * F'.lo ∧ F.hi = x 0 + σ * F'.hi) ∨
    (F.hi ≤ x 0 + σ * F'.lo ∧
      ∀ f, Test (D ∩ {z | z 0 ≤ x 0 + σ * F'.hi}) f → W f = 0)
  acts (f g) : Test D f → Test D' g → (∀ y, f (x + σ • y) = g y) →
    W f = cost * σ^3 * W' g

/-! ## Superposition -/

/-- Compatibility with physical reading. The extra condition on the kick puts
the ramp in the part of the arc where the packet wavefield already vanishes. -/
structure Physical (g : Bichar.Met) (b : Node) (χ : ℝ → ℝ) (r : ℝ) : Prop where
  good : F.Good (Metric.ball 0 r)
  continuous : Continuous χ
  stop (l) : F.stop l = b.stamp g (l 0)
  x (l : Desk) (t) : F.x (tx t (tx l.1 l.2)) = (sky g b l t).1
  amp (l : Desk) (t) : F.amp (tx t (tx l.1 l.2)) = χ t • receive g (sky g b l t)
  collar (l : Desk) (kick) :
    l ∈ Metric.ball 0 r → kick < b.stamp g l.1 →
    rad (sp (sky g b l kick).1) ∈ Ioo 0.136 0.138 →
    (∀ t ∈ Ico kick (b.stamp g l.1), rad (sp (sky g b l t).1) < 0.138) →
      kick < F.lo ∧ ∀ t ∈ Icc kick F.hi, 0.12 < rad (sp (sky g b l t).1)

/-- Testing identity against the packet waveform. -/
def Answers (g : Bichar.Met) (P : Forecast) (a : Node) (r : ℝ) (W : Desk → Tester)
    (D : Set (V 4)) : Prop :=
  ∀ {Z u}, Single g P a Z u → tsupport Z ⊆ Metric.ball 0 r →
  ∀ f, Test D f →
    Integrable (fun m => Z m * W m f) ∧
    (∫ x, u x ⬝ᵥ f x) = ∫ m, Z m * W m f

class API : Prop where
  supp {f : V 4 → Ten ℝ} {K : Set (V 4)} :
    Continuous f → IsClosed K →
    (∀ b : V 4 → Ten ℝ, Continuous b → EqOn b 0 K → (∫ x, f x ⬝ᵥ b x) = 0) →
      tsupport f ⊆ K
  unique {f g : V 4 → Ten ℝ} :
    Continuous f → Continuous g →
    (∀ b : V 4 → Ten ℝ, Continuous b → (∫ x, f x ⬝ᵥ b x) = ∫ x, g x ⬝ᵥ b x) →
      f = g
  probe_unique {F W l v w L} :
    Good F L → IsOpen L → l ∈ L → F.Probe W l v → F.Probe W l w → v = w
  match_fit {F W F' W' σ a x D D' L L' cost δ l v} :
    Match F W F' W' σ a x D D' L L' cost → 0 < δ → l ∈ L' →
    F'.Fit W' (δ/σ) l v → F.Fit W δ (relabel σ a l) (cost*v)
  match_probe {F W F' W' σ a x D D' L L' cost l v} :
    Match F W F' W' σ a x D D' L L' cost → l ∈ L' →
    F'.Probe W' l v → F.Probe W (relabel σ a l) (cost*v)
  match_bounded {F W F' W' σ a x D D' L L' cost l C} :
    Match F W F' W' σ a x D D' L L' cost → l ∈ L' → 0 ≤ cost →
    F'.Bounded W' l C → F.Bounded W (relabel σ a l) (cost*C)
  late {F L D l} {W : Tester} :
    Good F L → IsOpen L → InWindow F D L → l ∈ L →
    (∀ f, Test (D ∩ {z | z 0 < F.stop l}) f → W f = 0) →
      F.Probe W l 0 ∧ F.Bounded W l 0
  sends {g P a b reflex χ r K F D W} {C : ℝ} :
    ContDiff ℝ ∞ K → tsupport K ⊆ Metric.closedBall 0 1 →
    Physical F g b χ r → InWindow F D (Metric.ball 0 r) →
    Answers g P a r W D → (∀ m ∈ Metric.ball 0 r, Linear (W m)) →
    (∀ l : Desk, l ∈ Metric.ball 0 r → ∀ m ∈ Metric.ball 0 r,
      F.Bounded (W m) (tx l.1 l.2) C ∧
      F.Probe (W m) (tx l.1 l.2) (if reflex && decide (l.1 ≤ m.1) then 0 else K (l, m))) →
      Sends g P a b reflex χ r K

end Fan

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
