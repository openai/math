module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base

/-!
# Spectral relay

Two tests for a supported forward chamber machine. See PRS IV.D
and VI.B.1.

* On a complex circle, solve the twist problem for regular forcings.
  This rules out eigenvalues all around the circle.
* Across a real interval, exhibit bordered solutions with opposite
  signs. This forces an increase in fast rank when lowering the rate.

The second test doesn't require the full complex argument principle or
an exact count of zeros, or simplicity. We take real parts, assume
rank doesn't change, and contradict continuity and nonvanishing
of the scalar border defect under that assumption.

No uniformity of these tests in the machine or its parameters is needed
here. This facilitates transfer even at nonstandard periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Set Ha WJ Storm
open Real (exp)
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

structure Probe (r P : ℝ) (z : ℂ) (k : ℕ) (u : Ground (I → ℂ)) : Prop where
  smooth : u.Class k univ
  per : u.Per univ
  twist : Twist P z u
  supp : InBall r u

def CleanForceTest (L : Ground (LC I ℝ)) (r P : ℝ) (k : ℕ) (z : ℂ) : Prop :=
  ∀ f, Probe r P z k f → ∃ u, Probe r P z 100 u ∧ op L .off u = f

def Border (L : Ground (LC I ℝ)) (r P : ℝ) (ψ col : Ground (I → ℝ))
    (x : ℝ) (a : ℂ) : Prop :=
  ∃ u, Probe r P x 100 u ∧ read P ψ u = 1 ∧
    EqOn (op L .off u) (a • fun t y i => (col t y i : ℂ)) (Icc 0 P)

class RelayAPI : Prop where
  gap {I : Type} [Fintype I] [DecidableEq I]
      {L : Ground (LC I ℝ)} {r P s β : ℝ} {k : ℕ}
      (h : (mach L .off).Post (fshop r) P s)
      (hst : ∃ st, (fshop r).Accepts st)
      (hc : (mach L .off).Cold (fshop r) P 32 0)
      (hh : (mach L .off).Cold (fshop r) P (k + 100) 0)
      (hL : L.Class (k + 100) univ)
      (hk : 256 ≤ k) (hs : k + 100 ≤ s) (hβ : 0 < β)
      (ht : ∀ z : ℂ, ‖z‖ = exp (β * P) → CleanForceTest L r P k z) :
      Gap (mach L .off) (fshop r) P β

  drop {I : Type} [Fintype I] [DecidableEq I]
      {L : Ground (LC I ℝ)} {r P s α β : ℝ}
      (h : (mach L .off).Post (fshop r) P s)
      (hc : (mach L .off).Cold (fshop r) P 32 0)
      (hα : 0 < α) (hβ : α ≤ β) (hg : Gap (mach L .off) (fshop r) P β)
      {ψ col : Ground (I → ℝ)} (hψ : ContinuousOn ψ.uncurry (cell P))
      {x y : ℝ} (hxy : x ≤ y)
      (hz : ∀ t ∈ Icc x y, |t| ∈ Icc (exp (α * P)) (exp (β * P)))
      (ht : ∀ t ∈ Icc x y, ∃ a, Border L r P ψ col t a)
      {a b : ℂ} (ha : Border L r P ψ col x a)
      (hb : Border L r P ψ col y b) (hs : a.re * b.re ≤ 0) :
      rank (mach L .off) (fshop r) P β < rank (mach L .off) (fshop r) P α

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cold
