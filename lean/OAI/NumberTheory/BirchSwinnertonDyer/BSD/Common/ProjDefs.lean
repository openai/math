module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TateCoeff
public import Mathlib.LinearAlgebra.Trace

/-!
# Projected Euler factors and mixed traces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSD.Common

variable {K : Type} [Field K]

def GS.projEuler [NumberField K] [Places K] (G : GS K)
    (e : ℂ ⊗[ℤ] End G) : Euler (FPlace K) := fun v =>
  letI := padicComplex (auxPrime v)
  frobPoly true (G.projρVC (auxPrime v) e) v

section

variable {k V E : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Ring E] [Algebra k E]
    {Γ : Type*} [Group Γ]

variable (ρ : Representation k Γ V) (I : Subgroup Γ)
    (a : E →ₐ[k] Module.End k V)
    (h : ∀ e g x, a e (ρ g x) = ρ g (a e x))

/-- Commuting algebra action restricted to inertia invariants. -/
def onInertiaAlg (h : ∀ e g x, a e (ρ g x) = ρ g (a e x)) :
    E →ₐ[k] Module.End k (inertiaSpace ρ I) where
  toFun e := (a e).restrict (by
    intro x hx
    rw [mem_inertiaSpace] at *
    intro g hg
    rw [← h, hx g hg])
  map_one' := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (map_one a) x.1)
  map_mul' e f := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (map_mul a e f) x.1)
  map_zero' := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (map_zero a) x.1)
  map_add' e f := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (map_add a e f) x.1)
  commutes' r := LinearMap.ext fun x =>
    Subtype.ext (LinearMap.congr_fun (a.commutes r) x.1)

@[simp] theorem onInertiaAlg_val (e : E) (x : inertiaSpace ρ I) :
    (onInertiaAlg ρ I a h e x : V) = a e x := rfl

end

namespace GS

section

variable (G : GS K) (p : Nat.Primes)

/-- On inertia invariants. -/
def actVpI (I : Subgroup (GalAbs K)) :
    ℚ_[p] ⊗[ℤ] End G →ₐ[ℚ_[p]] Module.End ℚ_[p] (inertiaSpace (G.ρV p) I) :=
  onInertiaAlg _ _ (G.actVp p) (actVp_comm p)

@[simp] theorem actVpI_val (I : Subgroup (GalAbs K))
    (e : ℚ_[p] ⊗[ℤ] End G) (x : inertiaSpace (G.ρV p) I) :
    (G.actVpI p I e x : G.Vp p) = G.actVp p e x := rfl

variable [NumberField K] [Places K]

/-- Mixed trace at the given auxiliary prime. -/
def traceVpI (v : FPlace K) (n : ℕ) :
    ℚ_[p] ⊗[ℤ] End G →ₗ[ℚ_[p]] ℚ_[p] :=
  LinearMap.trace _ _ ∘ₗ (LinearMap.mulRight _ (frobOp true (G.ρV p) v ^ n)) ∘ₗ
    (G.actVpI p v.inertia).toLinearMap

theorem traceVpI_apply (v : FPlace K) (n : ℕ) (e : ℚ_[p] ⊗[ℤ] End G) :
    G.traceVpI p v n e = LinearMap.trace _ _
      (G.actVpI p v.inertia e * frobOp true (G.ρV p) v ^ n) := rfl

end

section

variable (G : GS K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

/-- On inertia invariants. -/
def actVpCI (I : Subgroup (GalAbs K)) :
    ℂ ⊗[ℤ] End G →ₐ[ℂ] Module.End ℂ (inertiaSpace (G.ρVC p) I) :=
  onInertiaAlg _ _ (G.actVpC p) (actVpC_comm p)

@[simp] theorem actVpCI_val (I : Subgroup (GalAbs K))
    (e : ℂ ⊗[ℤ] End G) (x : inertiaSpace (G.ρVC p) I) :
    (G.actVpCI p I e x : G.VpC p) = G.actVpC p e x := rfl

variable [NumberField K] [Places K]

/-- Mixed trace at the given auxiliary prime. -/
def traceVpCI (v : FPlace K) (n : ℕ) :
    ℂ ⊗[ℤ] End G →ₗ[ℂ] ℂ :=
  LinearMap.trace _ _ ∘ₗ (LinearMap.mulRight _ (frobOp true (G.ρVC p) v ^ n)) ∘ₗ
    (G.actVpCI p v.inertia).toLinearMap

theorem traceVpCI_apply (v : FPlace K) (n : ℕ) (e : ℂ ⊗[ℤ] End G) :
    G.traceVpCI p v n e = LinearMap.trace _ _
      (G.actVpCI p v.inertia e * frobOp true (G.ρVC p) v ^ n) := rfl

end

/-- Complex mixed trace functional. Trace of the endomorphism times the
`n`-th power of geometric Frobenius, on inertia invariants in the rational
Tate module (for an auxiliary ℓ) extended to ℂ. -/
def mixedTrace [NumberField K] [Places K] (G : GS K) (v : FPlace K) (n : ℕ) :
    ℂ ⊗[ℤ] End G →ₗ[ℂ] ℂ :=
  letI := padicComplex (auxPrime v)
  G.traceVpCI (auxPrime v) v n

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
