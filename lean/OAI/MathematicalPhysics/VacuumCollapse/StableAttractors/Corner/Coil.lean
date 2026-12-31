module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Expansion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.FocusPencil

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Data and equations for a focus

Both faces use the same demodulated representation (unlike [V], where
the inner expansion includes the spatial phase oscillations directly in
the metric). The common variable for matching and blending is a scale
`s`, equal to radius (on the inner face multiplied by the wavelength,
and regularized at the center). In the notation, with `p=a⁴/s`, the metric is
`G+pA`, phase `x₀+sχ` (angle: phase times frequency). `χ` is an interpolation between two
eikonal phase coefficients (incoming and outgoing).

A coil contains:
* BG (smooth through the axis): bulk (the regular part of the mean metric)
  and ports (settings and targets). These are outer-face series; they
  induce inner expansions by Taylor's formula.
* Front (both faces): singular part of the mean, phase coefficients on
  both branches, amplitude.

On both faces the arguments `x` are axis coordinates (on the inner face, with spatial
rescaling). Nevertheless equations use lab (aligned) components and derivatives on
both, via the coordinate Jacobian.

`Sheet` is the formal series type from `Focus`: coefficients indexed by order,
angular harmonic (circle variable), and variation degree. "Slow" fields use
only the mean harmonic. See `Spec` next.
-/

open ER Veil Focus Focus.Rows

local instance branchFinite : Fintype Branch :=
  ⟨{.incoming, .outgoing}, fun | .incoming => by simp | .outgoing => by simp⟩

set_option backward.isDefEq.respectTransparency.types false in
deriving instance DecidableEq, Fintype for Face

/-- Regular side slots. -/
inductive BG where
  | port (l : Port)
  | bulk (l : IdS)
  deriving DecidableEq, Fintype

/-- Singular face slots. -/
inductive Front where
  | sing (l : IdS)
  | chi (B : Branch)
  | amp (l : IdS)
  deriving DecidableEq, Fintype

/-- All field selectors. -/
inductive Strand where
  | bg (b : BG)
  | front (f : Face) (z : Front)
  deriving DecidableEq, Fintype

/-- Pair of expansions at the node, with shared regular fields. -/
abbrev Coil := Strand → Sheet

namespace Coil

def port (c : Coil) : Ports Sheet := fun l => c (.bg (.port l))
def bulk (c : Coil) : Ten Sheet := fun l => c (.bg (.bulk l))
def sing (c : Coil) (f : Face) : Ten Sheet := fun l => c (.front f (.sing l))
def chi (c : Coil) (f : Face) (B : Branch) : Sheet := c (.front f (.chi B))
def amp (c : Coil) (f : Face) : Ten Sheet := fun l => c (.front f (.amp l))

end Coil

open MeasureTheory

def meanD (i : Fin 3) (u : W) (x : Pt) : ℂ :=
  ∫ t in (0 : ℝ)..1, pd i.succ u (dilate t x)

/-- Homogeneous degree `n` Taylor term. Implemented by iterated Hadamard lemma. -/
def spatial : ℕ → W → W
  | 0, u => fun x => u (X.cons (x 0) 0)
  | n+1, u => fun x => ∑ i : Fin 3, x i.succ • spatial n (meanD i u) x

/-- Taylor inset: a field on the diamond, smooth through the axis, induces this
inner expansion. -/
def inset (u : Sheet) : Sheet :=
  ⟨fun i => ∑ n ∈ Finset.range (i.n/4+1),
    spatial n (cell (i.n - 4*n) i.k i.δ u)⟩

/-- Inner cutoff: one for radius above (say) `3/4`, zero near center. -/
def awaken (x : Pt) : ℝ := Real.smoothTransition (4*rad x - 2)

/-- Positive regularized inner radius. -/
def rho (x : Pt) : ℝ := 1 + awaken x * (rad x - 1)

/-- Cutoff selecting incoming phase. -/
def selector (h : Hub) (x : Pt) : ℝ :=
  Real.smoothTransition (1/2 - dotProduct (dir x) h.d)

def Face.cut (f : Face) (h : Hub) (x : Pt) : ℝ := match f with
  | .outer => selector h x
  | .inner => awaken x * selector h x

def Face.radius (f : Face) : Pt → ℝ := match f with
  | .outer => rad
  | .inner => rho

namespace Face

def const (u : Pt → ℝ) : Sheet := C (fun x => (u x : ℂ))

def ofSmooth (f : Face) : Sheet → Sheet := match f with
  | .outer => id
  | .inner => inset

def scale (f : Face) : Sheet := match f with
  | .outer => const rad
  | .inner => period * const rho

def p (f : Face) : Sheet := match f with
  | .outer => period * const (fun x => (rad x)⁻¹)
  | .inner => const (fun x => (rho x)⁻¹)

/-- Inverse-coordinate Jacobian for spatial variables. -/
def B (f : Face) (h : Hub) (i : Fin 3) (s : Fin 4) : Sheet :=
  f.ofSmooth <| const fun x => jac h.ax.localize (h.ax.lab x) i.succ s

/-- Scaled lab derivative. -/
def D (f : Face) (h : Hub) (s : Fin 4) (u : Sheet) : Sheet :=
  (if s = 0 then f.scale * Focus.sdiff 0 u else 0) +
    ∑ i : Fin 3, f.B h i s * (const f.radius * Focus.sdiff i.succ u)

/-- Lab derivative of scale. -/
def ds (f : Face) (h : Hub) (s : Fin 4) : Sheet :=
  ∑ i : Fin 3, f.B h i s * const (pd i.succ f.radius)

end Face

namespace Coil

variable (c : Coil) (h : Hub) (f : Face)

/-- Full slow metric. -/
def slow : Ten Sheet := fun l => f.ofSmooth (c.bulk l) + c.sing f l

/-- Interpolated phase coefficient. -/
def mix : Sheet :=
  Face.const (f.cut h) * c.chi f .incoming +
  (1 - Face.const (f.cut h)) * c.chi f .outgoing

/-- Input for equation evaluation with the indicated phase coefficient. -/
def ink (χ : Sheet) : Pencil Sheet :=
  pencil (f.D h) (f.ds h) angDer f.p
    (Ports.scale f.scale fun l => f.ofSmooth (c.port l))
    (c.slow f) (axisQ (f.D h) (f.ds h) χ) (c.amp f)

def eik (B : Branch) : Sheet := Pencil.eik (c.ink h f (c.chi f B))

/-- Outer equation (with eikonal deletion). -/
def outerWave : Ten Sheet := Pencil.wave (c.ink h .outer (c.mix h .outer))

/-- Inner equation (full). -/
def innerWave : Ten Sheet := Pencil.full (c.ink h .inner (c.mix h .inner)) (Face.const rho)

end Coil

/-- Unscaled base data field on lab coordinates, no external drive. -/
def Hub.bg (h : Hub) (x : Pt) : BG → ℝ
  | .bulk l => h.g x l
  | .port (.setting l) => h.s.data x l
  | .port (.drive _) => 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
