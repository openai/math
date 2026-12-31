module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Clip
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Clipping API

Smooth metric regularization, and agreement of clipped system with
the original one through a safe zone containing all sensors. For
agreement just during a restricted time window, use pointwise
agreement of operators and sensor locality.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open Set Filter Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg
open EAlg.Reduced (Param)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "U" => Ground G

/-- Agreement of clipped equations with the orthodox ones. -/
structure MatchClip (γ : ℕ) (s : Scene) (u : U) : Prop where
  signals : (clip γ).signals s u = s.signals u
  env : (clip γ).env s u = s.env u
  state : (clip γ).state s u = s.state u
  eval {t x} : Safe γ (u t x) → (clip γ).eval s u t x = s.F u t x
  lc {t x} : Safe γ (u t x) → (clip γ).lc s u t x = s.lc u t x
  C {t x} : Safe γ (u t x) → (clip γ).Cfull s u t x = s.C u t x
  dsignals {v ξ} : (clip γ).dsignalsξ s u v ξ = s.dsignalsξ u v ξ
  denv {v ξ} : (clip γ).denvξ s u v ξ = s.denvξ u v ξ
  deval {v ξ t x} : Safe γ (u t x) → (clip γ).devalξ s u v ξ t x = s.dFξ u v ξ t x
  dC {v ξ t x} : Safe γ (u t x) → (clip γ).dCfullξ s u v ξ t x = s.dCξ u v ξ t x

class ClipAPI : Prop where
  isOpen_safe (γ : ℕ) : IsOpen {q | Safe γ q}

  safe_mono {γ γ' : ℕ} {q : G} : Safe γ q → γ ≤ γ' → Safe γ' q

  safe_good {γ : ℕ} {q : G} : Safe γ q → Reduced.Good q

  eventually_safe {K : Set G} : IsCompact K → (∀ q ∈ K, Reduced.Good q) →
    ∀ᶠ γ in atTop, ∀ q ∈ K, Safe γ q

  eventually_ready {K : Set (V 3)} {P : ℝ} {u : U} :
    IsCompact K → Continuous u.uncurry → 0 < P → Function.Periodic u P →
    (∀ t x, x ∈ K → Reduced.Good (u t x)) →
    ∀ᶠ γ in atTop, Ready γ K u

  ready_open {γ : ℕ} {K : Set (V 3)} {P : ℝ} {u : U} :
    IsCompact K → Continuous u.uncurry → 0 < P → Function.Periodic u P →
    Ready γ K u →
    ∃ ε > 0, ∀ v : U, (∀ t x, x ∈ K → ‖v t x - u t x‖ < ε) → Ready γ K v

  clips (γ : ℕ) : Clips γ (clipValue γ)

  regular (γ : ℕ) : (clip γ).form.Regular

  good (γ : ℕ) (z) : (clip γ).form.good z

  a_cd (γ : ℕ) : ContDiff ℝ ∞ (clip γ).form.a

  rhs_cd (γ : ℕ) : ContDiff ℝ ∞ (clip γ).form.rhs

  resid_cd (γ : ℕ) : ContDiff ℝ ∞ (clip γ).form.resid

  lin_cd (γ : ℕ) : ContDiff ℝ ∞ (clip γ).form.lin

  C_cd (γ : ℕ) : ContDiff ℝ ∞ (clip γ).C

  C_affine (γ : ℕ) (p q d) :
    (clip γ).C (p,q,d) =
      (clip γ).C (p,q,0) + fderiv ℝ (clip γ).C (p,q,0) (0,0,d)

  resid_eq {γ : ℕ} {z : Param × Jet2 G} :
    Safe γ z.2.1.1 → (clip γ).form.resid =ᶠ[𝓝 z] Reduced.form.resid

  lin_eq {γ : ℕ} {z : Param × Jet2 G} :
    Safe γ z.2.1.1 → (clip γ).form.lin z = Reduced.form.lin z

  C_eq {γ : ℕ} {z : Param × Jet1 G} :
    Safe γ z.2.1 → (clip γ).C =ᶠ[𝓝 z] Reduced.C

  matchClip {γ : ℕ} {s : Scene} {u : U} :
    (∀ z ∈ s.setup.sensors, Safe γ (u.uncurry z)) → MatchClip γ s u

  match_ready {γ : ℕ} {K : Set (V 3)} {s : Scene} {u : U} :
    Ready γ K u → (∀ z ∈ s.setup.sensors, sp z ∈ K) → MatchClip γ s u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
