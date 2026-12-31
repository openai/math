module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Core

/-!
# Propagating probe waves through a focus

Input/output interface in an ordinary fixed smooth chamber and small fleet.
See Cd3 and [V] J2. WKB scale K, phase positive sign.

We work on the fundamental lane, not periodized. Echo separation etc.
are handled by the caller; here only localize the through-focus portion,
without WKB required right at the vertex.

For any desired width ε, the `Plan` chooses a short slab [s,t] about the
vertex, and sufficiently small widths and overlap. Supply a sufficiently
narrow regular incoming packet (hypotheses only near the first slice s);
we return the continued wave from s on, with exact overlap and outgoing
WKB after t (`endRegion`). Through the short slab itself it need only be
supported in the vertex ball of radius ε. Everywhere, it solves with tiny
residual, with tiny weak observations. We can simultaneously propagate
linearized variations.

Finally at any regular target time along the outgoing central ray ≥t,
the leading coefficient is obtained from that on the incoming ray at s
by a real WKB transport operator times a nonzero complex scalar. This
law is fixed *before* the incoming packet is given.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter WJ Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Stab.Laser.Ray

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Real transport between two sides of an interaction region. Compare
polarization quotient ODE transport. The intermediate phases need not be
the cone phase; at the endpoints the specified covectors must be attained. -/
inductive Follows (D : Set (V 4)) (l : V 4 → LC ι ℝ) :
    V 4 → V 4 → V 4 → V 4 → Matrix ι ι ℝ → Prop
  | along (s t : ℝ) (x : ℝ → V 4) (φ : V 4 → ℝ) (M : ℝ → Matrix ι ι ℝ)
      (wa : ∀ r ∈ uIcc s t, x r ∈ D ∧ ContDiffAt ℝ 2 φ (x r) ∧
        (∀ᶠ y in 𝓝 (x r), symb (l y).a (grad φ y) = 0) ∧ (l (x r)).tc (grad φ (x r)) ≠ 0)
      (path : ∀ r ∈ uIcc s t, HasDerivAt x ((l (x r)).vel (grad φ (x r))) r)
      (start : M s = 1)
      (transport : ∀ r ∈ uIcc s t,
        HasDerivWithinAt M ((l (x r)).phaseRate (jCov φ (x r)) * M r) (uIcc s t) r) :
      Follows D l (x s) (grad φ (x s)) (x t) (grad φ (x t)) (M t)
  | trans {x k y i z j A B} : Follows D l x k y i A → Follows D l y i z j B →
      Follows D l x k z j (B * A)

structure Crossing (ι : Type) where
  f : Fleet 1
  D : Set (V 4)
  l : V 4 → LC ι ℝ
  h : ℝ → ℝ

namespace Crossing

variable (c : Crossing ι)

def phase (x : V 4) : ℝ := c.h (c.f.phase x)
def vertex : V 4 := c.f.center 0 0
def center (t : ℝ) : V 4 := c.f.place 0 0 t

structure OK : Prop where
  fleet : c.f.BaseCore c.D
  l : ContDiffOn ℝ ∞ c.l c.D
  principal : ∀ x ∈ c.D, ∃ d : ℝ, d ≠ 0 ∧ (c.l x).a = d • (c.f.g x)⁻¹
  phase : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ c.h s ∧ deriv c.h s ≠ 0

/-- Quality of a solution of the equation with indicated residual.
For a single packet itself versus a variation we'll supply different residuals. -/
structure Quality (U : Set (V 4)) (u R : Hy (Wave ι)) : Prop where
  regular : ∀ x ∈ U, ∀ y : Hy (V 4), Near (𝓝 x) y → AllJetAt poly 1 u y
  residual : ∀ x ∈ U, ∀ y : Hy (V 4), Near (𝓝 x) y → Quick R y

/-- Supported in a lane, with symbol. -/
structure Symbol (U : Set (V 4)) (side : Half) (w : ℝ) (A : Hy ℝ)
    (u : Hy (Wave ι)) : Prop where
  support : Ev (∀ x ∈ U, u x ≠ 0 → ∃ a, c.f.On 0 side a x ∧ c.f.size a ≤ w)
  symbol : ∀ x ∈ U, ∀ y : Hy (V 4), Near (𝓝 x) y →
    AllJetAt .base A (demod c.phase u) y

/-- Data for coupling to a packet. -/
structure Plan (_c : Crossing ι) where
  s : ℝ
  t : ℝ
  δ : ℝ
  agree : ℝ
  width : ℝ
  aperture : ℝ
  scale : ℝ → ℂ
  map : ℝ → Matrix ι ι ℝ

namespace Plan

variable {c} (p : c.Plan)

def source : Set (V 4) := {x | x ∈ c.D ∧ |x 0 - p.s| < p.δ}
def target : Set (V 4) := {x | x ∈ c.D ∧ p.s ≤ x 0}
def endRegion : Set (V 4) := {x | x ∈ c.D ∧ p.t ≤ x 0}

structure Valid (ε : ℝ) : Prop where
  s_mem : p.s ∈ Ioo (c.vertex 0 - ε) (c.vertex 0)
  t_mem : p.t ∈ Ioo (c.vertex 0) (c.vertex 0 + ε)
  agree_pos : 0 < p.agree
  agree_le : p.agree ≤ p.δ
  width_pos : 0 < p.width
  aperture_pos : 0 < p.aperture
  narrow : p.width < min ε 16
  small : p.aperture < min ε 16
  gap {a} : c.f.size a ≤ max p.width p.aperture →
    c.f.clock 0 a.1 ∈ Ioo (p.s + p.δ) p.t
  scale_ne (τ) : c.f.Pass 0 .out 0 τ → c.center τ ∈ p.endRegion → p.scale τ ≠ 0
  follows (τ) : c.f.Pass 0 .out 0 τ → c.center τ ∈ p.endRegion →
    Follows c.D c.l (c.center p.s) (grad c.phase (c.center p.s))
      (c.center τ) (grad c.phase (c.center τ)) (p.map τ)

structure In (A : Hy ℝ) (u R : Hy (Wave ι)) : Prop where
  quality : Quality p.source u R
  symbol : c.Symbol p.source .back p.width A u

structure Out (ε : ℝ) (A : Hy ℝ) (u v R : Hy (Wave ι)) : Prop where
  quality : Quality p.target v R
  symbol : c.Symbol p.endRegion .out p.aperture A v
  support : Ev (∀ x ∈ c.D, x 0 ∈ Icc p.s p.t → v x ≠ 0 → dist x c.vertex ≤ ε)
  agree : Ev (∀ x ∈ c.D, |x 0 - p.s| < p.agree → v x = u x)
  fades : ∀ x ∈ p.target, Fades v x

def Transfers (u v : Hy (Wave ι)) : Prop :=
  ∀ τ, c.f.Pass 0 .out 0 τ → c.center τ ∈ p.endRegion →
  ∀ b : ι → ℂ, Near (𝓝 b) (demod c.phase u (c.center p.s)) →
    Near (𝓝 ((p.scale τ) • (((p.map τ).map Complex.ofReal) *ᵥ b)))
      (demod c.phase v (c.center τ))

/-- Output for a solution and any individual linearized variations, synchronized.
For variations a fixed polynomial weight (at least K) in all orders. -/
def Works (ε : ℝ) : Prop :=
  ∀ u : Hy (Wave ι), p.In 1 u (emit c.l u) →
  ∃ v : Hy (Wave ι), p.Out ε 1 u v (emit c.l v) ∧ p.Transfers u v ∧
    ∀ (r : ℕ), 1 ≤ r →
    ∀ l' : V 4 → LC ι ℝ, ContDiffOn ℝ ∞ l' c.D →
    ∀ u' : Hy (Wave ι), p.In (K ^ r) u' (emit c.l u' + emit l' u) →
    ∃ v' : Hy (Wave ι), p.Out ε (K ^ r) u' v' (emit c.l v' + emit l' v)

end Plan

end Crossing

class FocusAPI : Prop where
  plan {ι : Type} [Fintype ι] [DecidableEq ι]
      {c : Crossing ι} (hc : c.OK) {ε : ℝ} (he : 0 < ε) :
    ∃ p : c.Plan, p.Valid ε ∧ p.Works ε

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Focus
