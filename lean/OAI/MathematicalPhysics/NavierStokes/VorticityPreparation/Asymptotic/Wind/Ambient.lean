module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Definition
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.Vector

/-!
# Ambient windings

Place the sharp-scale tube formulas via ambient motions, starting
either with already curved rooms (`Twin`, regular expansion, a single
step to be reiterated) or with a straight cylinder (`Root`, a
sequence including variable-stretch winding). Specify the steps as
synthesis requests; track quantitative distortion of cumulative
ambient maps. This file: interfaces.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind

open Set
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

/-! ## Ring chart -/

def rim : Set AsymptoticVector3 := {p | |p 0| ≤ 9 ∧ |p 1| ≤ 2.5}

/-- Circular chart, with harmless clipping for a global bounded extension.
Volumetric on the rim. Physical axis is vertical (coordinate 2). -/
def ring (p : AsymptoticVector3) : AsymptoticVector3 :=
  let y := p 1 * cstep (9 - p 1 ^ 2)
  let r := csqrt (1 + y / cpi)
  let z := 2 * cpi * p 2
  ![r * ccos z, r * csin z, p 0 * cstep (100 - p 0 ^ 2)]

/-- Left or right circular chart. -/
def room (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 :=
  if b then shift 4 (ring p) else ring p

/-- Play at scale `R`, rotated through `z` turns. -/
def rehearse (R z : 𝓡) (f : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  R • O2.rotate z (f (O2.rotate (-z) (R⁻¹ • x)))

/-! ## Warp bounds -/

/-- At the input end of one trajectory: forward rate L, backward rate R. -/
structure Rates (e : AsymptoticVector3 ≃ AsymptoticVector3)
    (x : AsymptoticVector3) (L R : ℝ) : Prop where
  forward : JetBound {v | ‖v‖ ≤ L⁻¹} (jacobianWithin univ e) x L
  backward : JetBound {v | ‖v‖ ≤ L⁻¹} (fun p => jacobianWithin univ e.symm (e p)) x R

/-- Global rate M (both ways) and paired rate less than or equal to M^(3/2). -/
structure Distorts (e : AsymptoticVector3 ≃ AsymptoticVector3) (M : ℝ) : Prop where
  reg : Regular e
  regular_symm : Regular e.symm
  rates (x : AsymptoticVector3) : ∃ L ∈ Icc 1 M, ∃ R ∈ Icc 1 M,
    L * R ≤ M * Real.sqrt M ∧ Rates e x L R ∧ Rates e.symm (e x) R L

/-- With volume and support conditions. -/
structure Warp (e : AsymptoticVector3 ≃ AsymptoticVector3) (M : ℝ) : Prop extends Distorts e M where
  fixes : ∀ x, 1 < ‖x‖ → e x = x
  det : ∀ x, (jacobianWithin univ e x).det = 1

/-! Related lighter estimate, useful for controlling how much a
small exterior field can perturb nominal trajectories. See Pull. -/

/-- Cost of pullback through one derivative (at a point). Here `L` bounds
both directions, `R` is the paired cost. -/
structure PullBound (F : AsymptoticVector3 → AsymptoticVector3)
    (p : AsymptoticVector3) (L R : ℝ) : Prop where
  reg : RegularAt F p
  det_ne : (jacobianWithin univ F p).det ≠ 0
  le : L ≤ R
  jac : ‖jacobianWithin univ F p‖ ≤ L
  inv : ‖(jacobianWithin univ F p)⁻¹‖ ≤ L
  prod : ‖jacobianWithin univ F p‖ * ‖(jacobianWithin univ F p)⁻¹‖ ≤ R
  dinv (v) : ‖dirDerivWithin univ v (fun x => (jacobianWithin univ F x)⁻¹) p‖ ≤ R * ‖v‖

/-! ## Twin

On each of two circular-charted spools use the *same* Single-step
endpoint prescription. The step is supplied as a request for synthesis.
-/

/-- One step, and cumulative ambient endpoints for blocks of steps. -/
structure Twin where
  s : Single
  move : AsymptoticSynthesis.Travel
  ambient : Hyper (List Ang) → AsymptoticVector3 ≃ AsymptoticVector3

namespace Twin
variable (t : Twin)

/-- All guarantees, with request radius `r`. -/
structure Law (r : 𝓡) : Prop where
  law : t.s.Law
  request : AsymptoticSynthesis.Request 0 r t.move
  warp {l} : t.s.fits (Hyper.length l) → Warp (t.ambient l) ‖t.s.len l.length‖
  nil : t.ambient .nil = .refl _
  recur {l} : t.s.fits (Hyper.length l) → ∀ θ x,
    t.ambient (l ++ Hyper.pureList θ) x =
      rehearse (t.s.size l.length) (t.s.tilt l θ) (t.move.f 1) (t.ambient l x)
  append {l k} : t.s.fits (Hyper.length l) → t.s.fits (Hyper.length k) → ∀ x,
    t.ambient (l ++ k) x =
      rehearse (t.s.size l.length) (t.s.off l) (t.ambient k) (t.ambient l x)
  room {l} : t.s.fits (Hyper.length l) → ∀ b, ∀ p ∈ strip 1,
    t.ambient l (room b p) =
      (t.s.size l.length) • room b (shift (t.s.off l) (t.s.fold l p))
  ni : NearlyInternalOn (fun p : Hyper (List Ang) × AsymptoticVector3 => t.ambient p.1 p.2)
    {p | t.s.fits p.1.length}
  ni_symm : NearlyInternalOn
    (fun p : Hyper (List Ang) × AsymptoticVector3 => (t.ambient p.1).symm p.2)
    {p | t.s.fits p.1.length}

end Twin

/-! ## Runs -/

namespace Splice
open AsymptoticSynthesis

/-- Positive and of unit sharp size. -/
structure Size (s : 𝓡) : Prop where
  pos : 0 < s
  unit : ‖s‖ = 1

/-- A sequence of synthesis requests and associated ambient endpoints. -/
structure Run where
  r : 𝓡
  n : Hyper ℕ
  step : Hyper ℕ → Travel
  ambient : Hyper ℕ → AsymptoticVector3 ≃ AsymptoticVector3

namespace Run

/-- Controlled run of slow-growing length, with NI dependence on the index. -/
structure OK (a : Run) (M : ℝ) : Prop where
  radius : Size a.r
  n_pos : 0 < a.n
  n_small : a.n.Small
  step {i} : i < a.n → Request 0 a.r (a.step i)
  start : a.ambient 0 = .refl _
  recur {i} : i < a.n → ∀ x, a.ambient (i + 1) x = (a.step i).f 1 (a.ambient i x)
  warp {i} : i ≤ a.n → Warp (a.ambient i) M
  ni_step : NearlyInternalOn (fun p : Hyper ℕ × 𝓡 × AsymptoticVector3 => (a.step p.1).v p.2.1 p.2.2)
    (Iio a.n ×ˢ univ)
  ni : NearlyInternalOn (fun p : Hyper ℕ × AsymptoticVector3 => a.ambient p.1 p.2) (Iic a.n ×ˢ univ)
  ni_symm : NearlyInternalOn
    (fun p : Hyper ℕ × AsymptoticVector3 => (a.ambient p.1).symm p.2) (Iic a.n ×ˢ univ)

end Run
end Splice

/-! ## Straight-to-wound

Use the Cap and regular geometry to reach a wound shape starting
from a straight cylinder. Cap supplies variable stretch between
center and ends. We record the lifted positions and stretches all
along the way. In particular, when testing along a tilted strand
with parameter calibrated to final longitude, one has a pairwise
estimate *at every intermediate shape*.
-/

/-- Shift by axial step `d`, using the `B * d` shift's horizontal part.
This lets the resulting shift have lower regularity in its longitudinal
parameter than in the definition of `Leaf` (it can live on a smaller disc). -/
def Leaf.stride (T : Leaf) (B d : 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 :=
  p + mk3 (hor (T.disp (B * d) p)) d

/-- Adjusted step for a prescribed axial increment in folded coordinates. -/
def Fold.follow (F : Fold) (T : Leaf) (B τ : 𝓡) (p : AsymptoticVector3) : AsymptoticVector3 :=
  T.stride B (F.delta (p 2) τ) p

/-- A run including placement formulas. -/
structure Root extends Splice.Run where
  fold : Hyper ℕ → Fold
  size : Hyper ℕ → 𝓡

namespace Root

variable (R : Root)

def final := R.fold R.n

/-- Cylindrical range in longitude (constant buffer). -/
def Z : Set 𝓡 := Icc (-1.9) 1.9

def cylinder (W : ℝ) : Set AsymptoticVector3 :=
  strip (fixed W) ∩ {p | p 2 ∈ Z}

/-- Indices with circular-charted placement (everything except initial). -/
def nodes : Set (Hyper ℕ) := Ioc 0 R.n

/-- Width W. Sharp target stretches H (middle), H * D (ends). -/
structure Law (W H D : ℝ) : Prop extends R.toRun.OK (H * D) where
  r_ge : 1 ≤ R.r

  size {i} : i ∈ R.nodes → Splice.Size (R.size i)
  good {i} : i ∈ R.nodes → (R.fold i).Good Z
  rim {i} : i ∈ R.nodes → MapsTo (R.fold i) (cylinder W) rim
  placed {i} : i ∈ R.nodes → ∀ p ∈ cylinder W,
    R.ambient i p = R.size i • ring (R.fold i p)
  image : MapsTo R.final (cylinder W) (strip 0.4)

  g_le {i} : i ∈ R.nodes → ∀ z ∈ Z, ‖(R.fold i).g z‖ ≤ ‖R.final.g z‖
  g_range : ∀ z ∈ Z, ‖R.final.g z‖ ∈ Icc H (H * D)
  g_middle {z} : z ∈ Z → |z| ≤ 0.88 → ‖R.final.g z‖ = H
  g_fast {z} : z ∈ Z → 0.895 ≤ |z| → ‖R.final.g z‖ = H * D

  push (T : Leaf) (B : 𝓡) : ‖B‖ ≤ H → ∃ S : Leaf, S.Periodic ∧
    ∀ τ : 𝓡, ‖τ‖ < 1 → ∀ p ∈ cylinder W,
      S.fly τ (R.final p) = R.final (R.final.follow T B τ p)
  pair (T : Leaf) {B τ : 𝓡} {i} :
    ‖B‖ ≤ H → ‖τ‖ < 1 → i ∈ R.nodes → ∀ p ∈ cylinder W, ∀ q ∈ cylinder W,
      let u (x : AsymptoticVector3) := R.fold i (R.final.follow T B τ x) - R.fold i x
      ‖u p - u q‖ ≤ ‖τ‖ * ‖ring (R.fold i p) - ring (R.fold i q)‖

variable {R} {W H D : ℝ}

theorem Law.norm_r (h : R.Law W H D) : ‖R.r‖ = 1 :=
  h.radius.unit

theorem Law.size_pos (h : R.Law W H D) {i} (hi : i ∈ R.nodes) : 0 < R.size i :=
  (h.size hi).pos

theorem Law.size_norm (h : R.Law W H D) {i} (hi : i ∈ R.nodes) : ‖R.size i‖ = 1 :=
  (h.size hi).unit

end Root
end VorticityPreparation.Asymptotic.Wind

end

end OAI.MathematicalPhysics.NavierStokes
