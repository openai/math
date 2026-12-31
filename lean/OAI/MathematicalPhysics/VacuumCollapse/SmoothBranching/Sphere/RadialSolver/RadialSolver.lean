module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# A singular radial system with moment coupling (interface)

For the finite angular band radial solver of C6. There is a regular
block and a singular block; the latter is a damped transport with
slow speed vanishing at the horizon. We also allow a continuum of
labels (energies) and integrate over them in the equations, to couple
to gas. The estimate through the horizon (incoming side) is local to
prefixes; after the horizon it's enough to estimate globally.

One real family parameter, with data and solutions as germs around
the compact box for a distinguished parameter value.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology FastInstances

/-- The box and base parameter. Radial variable travels from `a` to
`b` (either direction), crossing `h` in the middle. Label from
`l` to `r`; we also mark one label `e₀` for discrete coupling. -/
structure Slab where
  p : ℝ
  a : ℝ
  b : ℝ
  h : ℝ
  l : ℝ
  r : ℝ
  e₀ : ℝ
  lr : l < r
  mem : e₀ ∈ Icc l r
  hor : h ∈ uIoo a b

/-- Tuple (parameter, position, label). -/
abbrev Dom := ℝ × ℝ × ℝ

namespace Slab

def band (S : Slab) := Icc S.l S.r
def seg (S : Slab) := uIcc S.a S.b

def core (S : Slab) : Set Dom := {S.p} ×ˢ S.seg ×ˢ S.band
def start (S : Slab) : Set Dom := {S.p} ×ˢ {S.a} ×ˢ S.band

end Slab

/-- Coefficients of the operator on the regular/singular pair `U × V`.
The `A` part is local, `B` samples at `e₀`, `K` is a kernel. -/
structure System (U V : Type)
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  q : ℝ × ℝ → ℝ
  J : V →L[ℝ] V
  freq : ℝ
  A : Dom → U × V →L[ℝ] U × V
  B : Dom → U × V →L[ℝ] U × V
  K : Dom × ℝ → U × V →L[ℝ] U × V

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Eligibility. Need small self-coupling in the singular block at
the crossing only. `J` codes phase rotation. -/
structure Good (m : ℕ) (S : Slab) (H : System U V) : Prop where
  m_pos : 1 ≤ m
  q : ∀ x ∈ S.seg, ContDiffAt ℝ m H.q (S.p, x)
  root : ∀ x ∈ S.seg, H.q (S.p, x) = 0 ↔ x = S.h
  pre : ∀ x ∈ uIcc S.a S.h, x ≠ S.h → (S.b - S.a) * H.q (S.p, x) < 0
  slow : |deriv (fun x => H.q (S.p, x)) S.h| < 1 / (1000 * (m + 1 : ℝ))
  J_sq : ∀ v, H.J (H.J v) = -v
  J_bound : ∀ v, ‖H.J v‖ ≤ ‖v‖
  A : ∀ x ∈ S.core, ContDiffAt ℝ m H.A x
  B : ∀ x ∈ S.core, ContDiffAt ℝ m H.B x
  K : ∀ x ∈ S.core ×ˢ S.band, ContDiffAt ℝ m H.K x
  A_small : ∀ e ∈ S.band, ∀ v, ‖(H.A (S.p, S.h, e) (0, v)).2‖ ≤ ‖v‖ / 100
  B_small : ∀ e ∈ S.band, ∀ v, ‖(H.B (S.p, S.h, e) (0, v)).2‖ ≤ ‖v‖ / 100
  K_zero : ∀ e ∈ S.band, ∀ t ∈ S.band, ∀ v, (H.K ((S.p, S.h, e), t) (0, v)).2 = 0

/-- Source apart from basic damping. -/
def rhs (S : Slab) (H : System U V) (f z : Dom → U × V) (x : Dom) : U × V :=
  H.A x (z x) + H.B x (z (x.1, x.2.1, S.e₀)) +
    (∫ t in S.l..S.r, H.K (x,t) (z (x.1, x.2.1, t))) + f x

/-- The equation at a point: `u'=R₁`, `q v'=v+freq J v+R₂`. -/
def Equation (S : Slab) (H : System U V) (f z : Dom → U × V) (x : Dom) : Prop :=
  let R := rhs S H f z x
  let d := deriv (fun t => z (x.1, t, x.2.2)) x.2.1
  d.1 = R.1 ∧ H.q (x.1, x.2.1) • d.2 = (z x).2 + H.freq • H.J (z x).2 + R.2

section

variable {W : Type} [NormedAddCommGroup W]

structure Data [NormedSpace ℝ W] (m : ℕ) (S : Slab) (z : Dom → W) : Prop where
  reg : ∀ x ∈ S.core, ContDiffAt ℝ m z x
  zero : ∀ x ∈ S.start, ∀ᶠ y in 𝓝 x, z y = 0

/-- Bound through position `t`. -/
def BoundAt (S : Slab) (p t M : ℝ) (z : Dom → W) : Prop :=
  ∀ x ∈ uIcc S.a t, ∀ e ∈ S.band, ‖z (p, x, e)‖ ≤ M

end

/-- Existence of a solution with estimates through backward-pointing
prefixes (including the horizon), and an estimate on the full segment. -/
def Solvable (m : ℕ) (S : Slab) (H : System U V) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : Dom → U × V, Data m S f →
    ∃ z : Dom → U × V, Data m S z ∧
      (∀ x ∈ S.core, ∀ᶠ y in 𝓝 x, Equation S H f z y) ∧
      ∀ᶠ p in 𝓝 S.p, ∀ t ∈ S.seg, ((S.b-S.a) * H.q (p,t) ≤ 0 ∨ t = S.b) →
        ∀ M, 0 ≤ M → BoundAt S p t M f → BoundAt S p t (C*M) z

class Theory : Prop where
  solve {U V : Type}
      [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {m : ℕ} {S : Slab} {H : System U V}
      (hg : Good m S H) : Solvable m S H

  /-- Variant in a turning region with no horizon. Here the second
  block moves along parabolas. -/
  turn {U V : Type}
      [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
      [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {m : ℕ} {a b T : ℝ}
      {A B : ℝ × ℝ → U × V →L[ℝ] U × V}
      {K : ℝ × ℝ → V →L[ℝ] U} {f : ℝ × ℝ → U × V}
      (hm : 1 ≤ m) (hab : a < b) (hT : 0 < T)
      (hA : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m A x)
      (hB : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m B x)
      (hK : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m K x)
      (hf : ∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m f x)
      (h0 : ∀ t ∈ Icc (-T) T, ∀ᶠ x in 𝓝 (a,t), f x = 0) :
    ∃ z : ℝ × ℝ → U × V,
      (∀ x ∈ Icc a b ×ˢ Icc (-T) T, ContDiffAt ℝ m z x) ∧
      (∀ t ∈ Icc (-T) T, ∀ᶠ x in 𝓝 (a,t), z x = 0) ∧
      (∀ x ∈ Icc a b ×ˢ Icc (-T) T, ∀ᶠ y in 𝓝 x,
        ((fderiv ℝ z y (1,0)).1, (fderiv ℝ z y (y.2,1)).2)
          = A y (z y) + B y (z (y.1,0)) +
            ((∫ t in Icc (-T) T, K (y.1,t) (z (y.1,t)).2), 0) + f y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.RadialSolver
