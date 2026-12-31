module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel

/-!
# Local principal symbol of the covariance

Input used for the short-line law, Paper III § "Averaging on
individual rays". We need only an operator-norm approximation,
localized on both sides to one chart (the covariance itself need
not be pseudodifferential on the whole torus). Our convention for
the principal covariance is left quantization. `q` is the global
parameter used by Rf; the actual *local* symbol used here is `a`.

Although vanishing errors can be estimated allowing subpower
losses, we will also need true uniform boundedness in order to
deduce the weak L^p conclusion. Thus some amplitude conditions are
in terms of `≲`, not `≲ₛ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open SmoothBranching.Ultra SmoothBranching.Micro SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

local notation "N" => Freq.N

variable [Freq] {I J : Type} [Fintype I] [Fintype J] {X : Indices}

/-- Global target covariance, as operator rather than pair, at
time `t`. Volume-normalized (multiply by N⁻³ to get the actual covariance). -/
def targetOp (n : ℝ) (q : Spectrum I) (t : ℝ) : FOp 3 I I :=
  lpLow (n ^ 2) ∘ₗ qt 0 (qsum q t) ∘ₗ lpLow (n ^ 2)

/-- Reality and uniform amplitude of a homogeneous symbol. -/
structure TrueTop (m : ℝ) (b : Hy (ℝ → MSym 3 I J)) : Prop where
  parity : Ev (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
    b t (x, -ξ) = (b t (x, ξ)).map (starRingEnd ℂ))
  amplitude (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) (x ξ : Hy (V 3)) :
    ‖ξ‖ ≐ N → ‖b t (x, ξ)‖ ≲ N ^ m

structure LocalTarget (s : Hy (Sys I X)) (a : Hy (ℝ → MSym 3 I I)) : Prop where
  rapid : TRapidSym 0 a
  cancel : Ev (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
    s.G t 0 (x, ξ) * a t (x, ξ) + a t (x, ξ) * (s.G t 0 (x, ξ))ᴴ = 0)
  band (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) (x ξ : Hy (V 3)) :
    Ev (a t (x, ξ) ≠ 0) → ‖ξ‖ ≐ N
  amplitude (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) (x ξ : Hy (V 3)) :
    ‖a t (x, ξ)‖ ≲ 1

/-- Local covariance hypothesis for an open spatial subdomain U of one chart.

`M` will be multiplication by a scalar window which is 1 on U; only the
order and leading-symbol properties are needed. -/
structure Window (s : Hy (Sys I X)) (q : Hy (Spectrum I)) (U : Set (V 3)) where
  a : Hy (ℝ → MSym 3 I I)
  symbol : LocalTarget s a
  norm (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    OBd subpow 1 1 (targetOp N q t) 1
  M : Hy (FOp 3 I I)
  top : Hy (MSym 3 I I)
  leading : Leading subpow 0 M top
  identity [DecidableEq I] : Ev (∀ x ∈ U, ∀ ξ, top (x, ξ) = 1)
  error (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    RBd subpow.Little 1 1 (M ∘ₗ targetOp N q t ∘ₗ M - qt 0 (a t)) 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Law
