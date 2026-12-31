module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossFrame
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

open Metric

/-! ### Outputs of the dial argument

Center unit = reference spin, ball of scaled radius `R`.
-/

/-- Qualitative steering: the frame can be sent arbitrarily close to target. -/
def Qual (T : Setup) (R : ℝ) : Prop :=
  ∀ᶠ u in 𝓝 (1 : ℝ), ∀ p : Frm, p.Good → ‖p.1‖ ≤ R → ∀ q : Frm, q.Good → ‖q.1‖ ≤ R →
    ∀ ε : ℝ, 0 < ε → ∃ F : ℝ → Cross 3,
      T.Scaled F (𝓝 (u, p.pt 0)) ∧ dist ((F u).push p 0) q < ε

/-- A correction stage at scale `a`. -/
structure Correct (T : Setup) (k : ℕ) (δ a u : ℝ) (p q : Frm) (F : ℝ → Cross 3) :
    Prop where
  scaled : T.Scaled F (𝓝ˢ (closedBall (u, p.pt 0) δ))
  error : dist ((F u).push p 0) q ≤ δ⁻¹ * a ^ (5 / 2 : ℝ)
  bound : ∀ z ∈ closedBall (u, p.pt 0) δ, CBound k (fun x => F x.1 x.2) z δ⁻¹
  transit : ∀ z ∈ closedBall (u, p.pt 0) δ,
    |(F z.1).transit z.2| ∈ Set.Icc (δ * a ^ 20) (δ⁻¹ * a ^ 20)

/-- Uniform correction: sufficiently close (on scale `a`) to a particular incoming frame,
one can reach the target to accuracy `O(a^(5/2))`. -/
def Macro (T : Setup) (R : ℝ) : Prop :=
  ∃ s ∈ 𝓝 (1 : ℝ), ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ s, ∀ q ∈ Frm.ballSet R 2, ∀ a ∈ Set.Ioo (0 : ℝ) δ,
      ∃ p₀ ∈ Frm.ballSet R 2, ∀ p : Frm, p.Good → dist p p₀ ≤ δ * a →
        ∃ F, Correct T k δ a u p q F

/-! ### High precision steering

Center variables back in physical units, ball radius `T.r`.
-/

/-- A passage achieving precision `exp(-L)` with bounds and inverse margins
`≤ L^ε` and guaranteed exponential rate of attenuation of the phase transmission. -/
structure Steered (T : Setup) (k : ℕ) (ε L u : ℝ) (p q : Frm) (F : ℝ → Cross 3) :
    Prop where
  realizes : T.Realizes F (𝓝ˢ (closedBall (u, p.pt 0) (L ^ (-ε))))
  error : dist ((F u).push p 0) q ≤ Real.exp (-L)
  bound : ∀ z ∈ closedBall (u, p.pt 0) (L ^ (-ε)), CBound k (fun x => F x.1 x.2) z (L ^ ε)
  transit : ∀ z ∈ closedBall (u, p.pt 0) (L ^ (-ε)),
    |(F z.1).transit z.2| ∈
      Set.Icc (Real.exp ((-25.5 - ε) * L)) (Real.exp ((-25.5 + ε) * L))

/-- Arbitrarily high precision at subpower cost. -/
def CanSteer (T : Setup) : Prop :=
  ∃ s ∈ 𝓝 (1 : ℝ), ∀ (k : ℕ) (M ε : ℝ), 0 < ε → ∀ᶠ L in atTop,
    ∀ u ∈ s, ∀ p ∈ Frm.ballSet T.r M, ∀ q ∈ Frm.ballSet T.r M,
      ∃ F, Steered T k ε L u p q F

end OAI.MathematicalPhysics.NewtonianGravity.Two.Frame

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Station

variable (S : Station)

/-- Access on zero-binding centers by an actual regular passage. -/
def Step (j : ℝ) (x y : Pair) : Prop :=
  ∃ F : Cross 2, S.Passes j F (𝓝 (x, 0)) ∧ (F (x, 0)).1 = y

/-- No planar centers on a power-small scale are inaccessible from or
to the spin-scale ball. -/
def Relay (σs : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → ∃ C > 0, ∀ᶠ n in atTop, ∀ x : Pair, ‖x‖ ^ d ≤ σs n →
    (∃ y, ‖y‖ < C * σs n ∧ (x = y ∨ S.Step (σs n) x y)) ∧
    (∃ y, ‖y‖ < C * σs n ∧ (y = x ∨ S.Step (σs n) y x))

end OAI.MathematicalPhysics.NewtonianGravity.Two.Station

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Setup

/-- Regular passage ending at center zero, with a nonvanishing
east-position sensitivity to the final binding. -/
def Detect (T : Setup) : Prop :=
  ∃ x : Pair, ‖x‖ < T.r ∧ ∃ F : ℝ → Cross 3,
    T.Realizes F (𝓝 (1, (x, 0), 0)) ∧
    (F 1 ((x, 0), 0)).1 = 0 ∧
    (fderiv ℝ (F 1) ((x, 0), 0) (0, 0, 1)).1.1.1 ≠ 0

end OAI.MathematicalPhysics.NewtonianGravity.Two.Setup

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Pair
open scoped ContDiff FrameCache

/-! ### Frames as block affine transformations -/

namespace Frm

/-- The affine center action of a frame. -/
def action (g : Frm) (x : Center 3) : Center 3 :=
  (g.1 + g.2.1 x.1, g.2.2 x.2)

/-- Composition. -/
def after (g h : Frm) : Frm :=
  (g.1 + g.2.1 h.1, g.2 * h.2)

end Frm

namespace Density

/-- Family of frames with parameters `(u, b, c)` (spin multiplier, inlet binding and outlet
binding). -/
abbrev Shape := ℝ × Pair → Frm

def Shape.Smooth (f : Shape) : Prop :=
  ∀ᶠ z in 𝓝 (1, 0), ContDiffAt ℝ ∞ f z

def Shape.Good (f : Shape) : Prop :=
  ∀ᶠ z in 𝓝 (1, 0), (f z).Good

/--
Attainable in the limit by genuine passages along a reference-spin sequence
(tending to zero in the application). We work
locally near any fixed input center (in scaled units); we needn't cover a large domain
with a single passage.
-/
structure Available (S : Station) (σs : ℕ → ℝ) (f : Shape) : Prop where
  smooth : f.Smooth
  approx (x : Center 3) : ∃ (F : ℝ → Cross 3) (Fn : ℕ → ℝ → Cross 3),
    (∀ᶠ z : ℝ × Port 3 in 𝓝 (1, x, 0),
      (F z.1 z.2).1 = (f (z.1, z.2.2)).action z.2.1) ∧
    CConv ∞ atTop (1, x, 0) (fun n z => Fn n z.1 z.2) (fun z => F z.1 z.2) ∧
    ∃ s ∈ 𝓝 (1, x, 0), ∀ᶠ n in atTop, (S.setup (σs n) 0).Scaled (Fn n) (𝓟 s)

/-- Two shapes joined at a dial binding, exterior bindings zero. -/
def dial (f g : Shape) (u e : ℝ) : Frm :=
  (g (u, e, 0)).after (f (u, 0, e))

/-- Infinitesimal tests for a free dial and varying spin. -/
structure Active (P : End) (f g : Shape) : Prop where
  slope : HasDerivAt (fun e => (dial f g 1 e).2) ((dial f g 1 0).2 * (P, P)) 0
  spin : deriv (fun u => tr (dial f g u 0).2.1) 1 ≠ 0

/-- For the elliptic twist construction. Products with a specified nonzero dial generator,
also spin-active, approximate targets (with first matrix elliptic). -/
def TwistInput (S : Station) (σs : ℕ → ℝ) : Prop :=
  ∃ P : End, P ≠ 0 ∧ tr P = 0 ∧
    ∀ p : Frm, p.Good → |tr p.2.1| < 2 → ∀ s ∈ 𝓝 p,
      ∃ f g : Shape, Available S σs f ∧ Available S σs g ∧ f.Good ∧ g.Good ∧
        dial f g 1 0 ∈ s ∧ Active P f g

/-! ### Saddle (at fixed positive reference spin) -/

/-- Increasing-trace hyperbolicity test, intended for determinant-one matrices. -/
structure Expanding (M : ℝ → FrmLin) : Prop where
  east : 2 < tr (M 1).1
  north : 2 < tr (M 1).2
  slopeEast : 0 < deriv (fun u => tr (M u).1) 1
  slopeNorth : 0 < deriv (fun u => tr (M u).2) 1

/-- A double-hyperbolic center fixed point in a genuine passage. -/
structure SaddleAt (T : Setup) (F : ℝ → Cross 3) (x : ℝ → Pair) : Prop where
  realizes : T.Realizes F (𝓝 (1, (x 1, 0), 0))
  smooth : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ x u
  inside : ‖x 1‖ < T.r
  fixed : ∀ᶠ u in 𝓝 1, (F u ((x u, 0), 0)).1 = (x u, 0)
  expanding : Expanding (fun u => FrmLin.restrict ((F u).block ((x u, 0), 0)))

def Saddle (T : Setup) : Prop :=
  ∃ F x, SaddleAt T F x

end Density
end OAI.MathematicalPhysics.NewtonianGravity.Two
