module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.HamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra

/-!
# Weighted gauge inversion

Cylinder weighted variant of DZ kernel exclusion and global DZ
solvability. The ordering of `D` and `Z` matters; the kernel
and solve results are for **D after Z**, an elliptic system on the
gauge variable. Compare PRS I.C, I.F and I.G (notably I.G.2).

A weight Ω means actual variable = Ω times normalized variable.
We don't need the weight globally throughout: we can use its would-be
logarithmic derivative in operator formulas, and require actual
weights on window limits.

The geometry condition for eliminating Killing fields (on each window
limit) is a damping condition on the same Hamilton paths used
in high-frequency arguments. For constant weight this follows in
standard applications from `Damping.HamAPI`. Instead of requiring
a Killing witness or testing Killing jet transport near a particular
center, we can parallel-test along all outgoing rays.

See `WDZ.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Cyl Ultra Set Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4

/-- γ modification direction associated with a weight. -/
def lump (w : T) : Mat 4 10 := ∑ i, w i • q i

def tilt (w : VField) (b : BlockField) : BlockField :=
  fun x => b x + (0,0,lump (w x))

/-- Weight-adapted canonical block field. -/
def block (g : Tensor) (w : VField) : BlockField :=
  tilt ((2:ℝ) • w) (canonical g)

/-- Weighted divergence. -/
def D (g : Tensor) (w : VField) (s : Tensor) : VField :=
  divert g s + Cyl.puncture fun x => lump (w x) *ᵥ s x

/-- Weighted gauge operator. -/
def Z (b : BlockField) (w u : VField) : Tensor :=
  gaugeZ (tilt (-w) b) u

attribute [irreducible] block D Z

/-- No gauge kernel in the uniformly local class. -/
def Trivial (g : Tensor) (w : VField) (b : BlockField) : Prop :=
  ∀ ⦃u : VField⦄, (cdGauge 3).mem u → D g w (Z b w u) = 0 → u = 0

/-- Relation to actual weights. -/
structure Log (Ω : T → ℝ) (w : VField) : Prop where
  pos (x : T) (hx : x ≠ 0) : 0 < Ω x
  diff (x : T) (hx : x ≠ 0) : DifferentiableAt ℝ Ω x
  eq (x : T) (hx : x ≠ 0) (i : Fin 4) : rad x * pd i Ω x = Ω x * w x i

/-- Dilation-normalized log derivative. -/
def dlog (Ω : T → ℝ) : VField :=
  Cyl.puncture fun x i => rad x * pd i Ω x / Ω x

/-- Weighted version of `Damping.HamiltonBound`. -/
def HamiltonBound (Ω : T → ℝ) (c C : ℝ) (k : ℕ) (g : Tensor) : Prop :=
  ∀ (t : ℝ) (z : ℝ → T × T),
    (∀ τ ∈ Icc 0 1, z τ ∈ X ×ˢ X) →
    (∀ τ ∈ Icc 0 1, HasDerivAt z (t • Micro.hamVF (Damping.pcar g) (z τ)) τ) →
    Damping.pcar g (z 0) = 0 →
    -c * rad (z 0).1 * rad (z 0).2 ≤
      Real.sign t * (z 0).1 0 * ((met g (z 0).1)⁻¹ *ᵥ (z 0).2) 0 →
    ∀ s ∈ Icc 0 (k : ℝ), rad (z 0).1 / rad (z 1).1 *
      ((rad (z 1).1 * rad (z 1).2) / (rad (z 0).1 * rad (z 0).2)) ^ (s + 1 / 2) *
      (Ω (z 0).1 / Ω (z 1).1) ≤ C * Real.exp (-c * |t|)

/-- Values stay in a compact set of sliced metrics. -/
def Robust (g : Tensor) : Prop :=
  ∃ K : Set (Ten ℝ), IsCompact K ∧ MapsTo g X K ∧ ∀ a ∈ K, Sliced (mat a)

structure Model (g : Tensor) (w : VField) : Prop where
  cg : (cdGauge 50).mem g
  cw : (cdGauge 50).mem w
  robust : Robust g
  test : ∃ Ω, Log Ω w ∧ ∃ c > 0, ∃ C, HamiltonBound Ω c C 1 g

/-- Every shifted window has a model. -/
def Modeled (g : Hy Tensor) (w : Hy VField) : Prop :=
  ∀ j : Hy ℤ, ∃ (g₀ : Tensor) (w₀ : VField), Model g₀ w₀ ∧
    (∀ x : T, ‖scroll j g x - g₀ x‖ ≺ 1) ∧
    (∀ x : T, ‖scroll j w x - w₀ x‖ ≺ 1)

/-- A normalized projection output. -/
def Projects (n : ℕ) (g : Tensor) (w : VField) (F : Tensor) (u : VField) (R : Tensor) :
    Prop :=
  (cdGauge n).mem u ∧ (cdGauge n).mem R ∧
  F = R + Z (block g w) w u ∧ D g w R = 0

class API : Prop where
  near {g : Hy Tensor} {w : Hy VField} {b : Hy BlockField}
    (cg : g ≲g[cdGauge 2] 1)
    (cw : w ≲g[cdGauge 2] 1)
    (cb : b ≲g[cdGauge 2] 1)
    (h : Modeled g w)
    (hb : ∀ x : Hy T, ‖b x - block g w x‖ ≺ 1) :
    Ev (Trivial g w b)

  /-- Rough perturbations with derivative possibly large throughout. -/
  rough {g : Tensor} {w : VField} (cg : (cdGauge 3).mem g)
    (cw : (cdGauge 2).mem w) (hr : Robust g) (h : Modeled g w) :
    ∃ ε > 0, ∀ ⦃e : Tensor⦄ ⦃δ m : ℝ⦄,
      cdGauge 0 e δ → cdGauge 1 e m → δ ≤ ε → δ * m ≤ ε →
      Trivial (g+e) w (block g w)

  /-- Projection on the entire cylinder. -/
  project {n : ℕ} {g : Tensor} {w : VField}
    (cg : (cdGauge (2*n+100)).mem g) (cw : (cdGauge (2*n+100)).mem w)
    (hr : Robust g) (h : Modeled g w)
    {F : Tensor} (cF : (cdGauge (n+20)).mem F) :
    ∃ u R, Projects n g w F u R

  twist {p n : ℕ} {g : Tensor} {w : VField}
    (cg : (cdGauge (2*n+100)).mem g) (cw : (cdGauge (2*n+100)).mem w)
    (hr : Robust g) (h : Modeled g w) (lg : Loops p g) (lw : Loops p w)
    {z : Circle} {F : Fin 2 → Tensor} (tF : LoopTwist p z F)
    (cF : ∀ i, (cdGauge (n+20)).mem (F i)) :
    ∃ u R, LoopTwist p z u ∧ LoopTwist p z R ∧
      ∀ i, Projects n g w (F i) (u i) (R i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.WDZ
