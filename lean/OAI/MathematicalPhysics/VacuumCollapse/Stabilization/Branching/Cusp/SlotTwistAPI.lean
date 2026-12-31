module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspAlign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Cusp engine estimates: all-jet version

[Cf. V.F3.3 and Hc4.] The wave slots solve a finite-dimensional affine ODE
with unique periodic (resp. twisted-periodic) solution. The wave slots at
time t can thus be recovered by a smooth functional of just *one period*
of continuous reads on the sliding window `[t,t+P]`. In particular,
all joint jet estimates for the tip reads transfer to those slots,
including for variations with growth weights.

-/

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame Set Filter SmoothBranching.Weyl Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

open SmoothBranching.Ultra

namespace Twist

variable {θ : Turf}

/-- Lens with zeroed wave slots. -/
abbrev blank (i : Input θ) := (i.setWave 0).lens (focus θ)

abbrev dblank (i v : Input θ) := i.dlens (v.setWave 0) (focus θ)

/-- Sup-distance premise on blank reads. -/
def Near (δ : ℝ) (j i : Input θ) : Prop :=
  ∀ t, dist (blank j t) (blank i t) < δ

/-- Test just the two real components. -/
def probes : Set ℂ := {1, -Complex.I}

variable [Engine] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Laws for the base. -/
def Base (P : ℝ) (j : Input θ) : Prop := j.Prepared P ∧ j.Law univ

/-- Laws for the complex twist. -/
def Var (P : ℝ) (j : Input θ) (z : ℂ) (v : Cx (Input θ)) : Prop :=
  Input.Twist P z v ∧ ∀ w, (v w).Class (buffer θ) univ ∧ j.DLaw (v w) univ

/-- Regularity premises for the base lens. -/
structure Path (P δ : ℝ) (i : Input θ) (p : Hy X) (j : Hy (X → Input θ)) : Prop where
  base : Ev (∀ᶠ x in 𝓝 p, Base P (j x))
  near : Ev (Near δ (j p) i)
  jet (t : Hy ℝ) : AllJetAt .base 1 (fun a : X × ℝ => blank (j a.1) a.2) (p, t)

/-- Premises for a twisted variation. Any weight comparable across a period. -/
structure DPath (P δ : ℝ) (z₀ : ℂ) (p : Hy X) (j : Hy (X → Input θ))
    (z : Hy ℂ) (v : Hy (X → Cx (Input θ))) (A : Hy (ℝ → ℝ)) : Prop where
  var : Ev (∀ᶠ x in 𝓝 p, Var P (j x) z (v x))
  near : Ev (dist z z₀ < δ)
  fare (t h : Hy ℝ) : Ev (h ∈ Icc 0 P) → A (t + h) ≲ A t
  jet (t : Hy ℝ) (w) : w ∈ probes →
    AllJetAt .base (A t) (fun a : X × ℝ => dblank (j a.1) (v a.1 w) a.2) (p, t)

structure Transfer (P δ : ℝ) (i : Input θ) (z₀ : ℂ) : Prop where
  base {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {p : Hy X} {j : Hy (X → Input θ)}
      (h : Path P δ i p j) (t : Hy ℝ) :
    AllJetAt .base 1 (fun a : X × ℝ => (j a.1).wave a.2) (p, t)
  var {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {p : Hy X} {j : Hy (X → Input θ)}
      {z : Hy ℂ} {v : Hy (X → Cx (Input θ))} {A : Hy (ℝ → ℝ)}
      (h : Path P δ i p j) (hv : DPath P δ z₀ p j z v A)
      (t : Hy ℝ) (w) (hw : w ∈ probes) :
    AllJetAt .base (A t) (fun a : X × ℝ => (v a.1 w).wave a.2) (p, t)

end Twist

class TwistAPI [Engine] : Prop where
  damped {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (hi : i.Prepared P) :
    ∃ δ > 0, ∀ j : Input θ, j.Class (buffer θ) univ →
      Twist.Near δ j i → j.Fine univ ∧ j.Damped P
  transfer {θ : Turf} (hθ : θ.Valid) {i : Input θ} {P} (hi : i.Prepared P)
      (hl : i.Law univ) {z₀ : ℂ} (hz : Real.exp (-i.margin * P) ≤ ‖z₀‖) :
    ∃ δ > 0, Twist.Transfer P δ i z₀

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
