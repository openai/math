module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quadratic curvature invariants and winding

See Ap of the manuscript. We write our quadratic invariants directly in terms of
Riemann. In the Ricci-flat case Weyl=Riemann. More generally, if Ric = Λg then
the difference is the constant-curvature tensor (curvature Λ/3 in dimension four).
Thus to interpret the conclusions in terms of Weyl, take a constant offset:
subtract 8Λ²/3 in the Kretschmann scalar, and leave the pseudoscalar unchanged.

* `Coord.K` and `Lor.kretsch`: Kretschmann scalar
* `Coord.P`: pseudoscalar (one tensor dualized)
* `Lor.Winds`: statement about curves with large winding segments for the pair
* `Emitter.StationWinds`: strict test for the limiting, rescaled pair

About the station inputs: a nonzero K somewhere on the limiting red orbit is as
in Ih1.3 (citing Xa). The `StationWinds` hypothesis, for the signed curvature conclusions, is the
strict test in Ap; see particularly the end of Ap3 on getting it at the station.
This implies the nonzero K condition as well. The test is required on a subinterval
of the station window. This is harmless: one can take the repeated period long
enough to contain such an interval (a joint positive scaling of the two invariants
does not affect the test). The test is also insensitive to choice of orientation.
Continuity at both endpoints holds since the metric and orbit extend across seams.

The interface `KAPI` gives continuity and naturality of `Lor.kretsch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Real

namespace Curvature

/-- Raise first index pair. -/
def raise (g : Mat 4 4) (r : T4 4) : T4 4 := fun i j k l =>
  ∑ a, ∑ b, g⁻¹ i a * g⁻¹ j b * r a b k l

/-- Levi-Civita *symbol* (+1 for 0123). -/
def epsilon : T4 4 := fun i j k l =>
  ((1 : Mat 4 4).submatrix ![i, j, k, l] id).det

/-- Hodge star on first pair, with that pair raised:
`(1/2) ε^{ijab} r_{abkl}`. Coordinate orientation, Lorentzian signature. -/
def dual (g : Mat 4 4) (r : T4 4) : T4 4 := fun i j k l =>
  (-(Real.sqrt |g.det|)⁻¹ / 2) * ∑ a, ∑ b, epsilon i j a b * r a b k l

def swapped (r : T4 4) : T4 4 := fun i j k l => r k l i j

def contract (u v : T4 4) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, u i j k l * v k l i j

/-- Full contraction of `r` with itself (raise first pair on one copy, second pair
on the other). -/
def k (g : Mat 4 4) (r : T4 4) : ℝ :=
  contract (raise g r) (raise g (swapped r))

/-- Full contraction with one copy replaced by its dual. -/
def p (g : Mat 4 4) (r : T4 4) : ℝ :=
  contract (dual g r) (raise g (swapped r))

end Curvature

namespace Coord

variable (g : V 4 → Mat 4 4)

def K (x : V 4) : ℝ := Curvature.k (g x) (riemann g x)
def P (x : V 4) : ℝ := Curvature.p (g x) (riemann g x)

end Coord

namespace Emitter

/-- Radial projection to the unit circle (extended by zero at zero). -/
def phase (z : ℂ) : ℂ := z / ‖z‖

/-- Strict test for winding in the signed curvature theorem (Ap): change of a
continuous argument on a segment is strictly larger in magnitude than `2π`. -/
def Turns (f : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧
  (∀ t ∈ Icc a b, ContinuousAt f t) ∧
  (∀ t ∈ Icc a b, f t ≠ 0) ∧
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧
    (∀ t ∈ Icc a b, phase (f t) = Complex.exp (θ t * Complex.I)) ∧
    2 * π < |θ b - θ a|

/-- The strict test somewhere on a station window. -/
def StationWinds (K P : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ a b, Icc a b ⊆ Icc 0 T ∧ Turns (fun t => ⟨K t, P t⟩) a b

/-- Arbitrarily close to the end, the phase covers the circle on segments
where `t²` times the magnitude is uniformly as large as desired. -/
def Spins (f : ℝ → ℂ) (a : ℝ) : Prop :=
  ∀ b < (0 : ℝ), ∀ B > (0 : ℝ), ∃ u v, a < u ∧ b < u ∧ u < v ∧ v < 0 ∧
    (∀ t ∈ Icc u v, B < t ^ 2 * ‖f t‖) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∃ t ∈ Icc u v, phase (f t) = z

end Emitter

namespace Lor

variable {M : Mfd 4} (g : Lor M)

/-- Kretschmann scalar. -/
def kretsch (x : M) : ℝ := Curvature.k (g.mat x) (M.riemann g.mat x)

def curvaturePair (e : OpenPartialHomeomorph M (V 4)) (x : M) : ℂ :=
  ⟨Coord.K (g.inChart e).mat (e x), Coord.P (g.inChart e).mat (e x)⟩

/-- About any fixed center in the complex plane, arbitrarily close to the end,
the curvature pair covers all arguments on segments where `t²` times the magnitude
(from that center) is uniformly as large as desired. The center can thus account
for any constant offset.
We evaluate in a single chart covering the curve; in particular this
specifies the orientation for the pseudoscalar. (Reversing orientation conjugates
the pair, so this conclusion does not depend on it.) -/
def Winds (a : ℝ) (γ : ℝ → M) : Prop :=
  ∃ e, IsChart M 3 e ∧ MapsTo γ (Ioo a 0) e.source ∧
    ∀ z : ℂ, Emitter.Spins (fun t => g.curvaturePair e (γ t) - z) a

end Lor

class KAPI : Prop where
  kretsch_continuousAt {M : Mfd 4} {g : Lor M} {U : Set M} {x : M}
    (hg : g.Regular 2 U) (hx : x ∈ U) :
    ContinuousAt g.kretsch x
  kretsch_chart {M : Mfd 4} {g : Lor M} {U : Set M} {x : M}
    {e : OpenPartialHomeomorph M (V 4)}
    (hg : g.Regular 2 U) (hx : x ∈ U) (he : IsChart M 3 e) (hxe : x ∈ e.source) :
    g.kretsch x = Coord.K (g.inChart e).mat (e x)
  kretsch_iso {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N}
    {f : M → N} {x : M}
    (hf : g.LocalIso h 2 U W f) (hh : h.Regular 2 W) (hx : x ∈ U) :
    h.kretsch (f x) = g.kretsch x

namespace Lor.Regular
export KAPI (kretsch_continuousAt kretsch_chart)
end Lor.Regular

namespace Lor.LocalIso
export KAPI (kretsch_iso)
end Lor.LocalIso

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
