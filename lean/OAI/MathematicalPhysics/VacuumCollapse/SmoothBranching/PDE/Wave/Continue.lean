module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic

/-!
# Periodic quasilinear wave continuation

An initial value problem has a solution with a forward continuation
criterion in terms of only first derivatives, localized to a buffer of the
nonlinear region. See `Wave/Continue/` for the proof.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PerData (W : Wave P E) (n : ℕ∞ω) (I : Set ℝ) (τ : ℝ)
    (p : V 4 → P) (r : V 4 → E) (d e : V 3 → E) : Prop where
  order : 40 ≤ n
  top : n ≤ ∞
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  mem : τ ∈ I
  per_p : PerOn I p
  per_r : PerOn I r
  per_d : IsPeriodic d
  per_e : IsPeriodic e
  cd_p : ContDiffOn ℝ (n+10) p (slab I)
  cd_r : ContDiffOn ℝ (n+10) r (slab I)
  cd_d : ContDiff ℝ (n+10) d
  cd_e : ContDiff ℝ (n+10) e
  dom (x : V 3) : (p (tx τ x), d x) ∈ W.dom

structure Inactive (W : Wave P E) (p : P) : Prop where
  dom (v : E) : (p, v) ∈ W.dom
  metric (v : E) : W.g (p, v) = W.g (p, 0)
  affine : ∃ A : E × (Fin 4 → E) →L[ℝ] E,
    ∀ v q, W.F ((p, v), q) = W.F ((p, 0), 0) + A (v, q)

structure ContinuingSol (W : Wave P E) (n : ℕ∞ω) (I : Set ℝ) (τ : ℝ)
    (p : V 4 → P) (r : V 4 → E) (d e : V 3 → E) (J : Set ℝ) (u : V 4 → E) : Prop where
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  mem : τ ∈ J
  subset : J ⊆ I
  per : PerOn J u
  cd : ContDiffOn ℝ n u (slab J)
  dom : ∀ x ∈ slab J, (p x, u x) ∈ W.dom
  resid : EqOn (W.resid p u) r (slab J)
  slice_val : slice u τ = d
  slice_der : slice (pd 0 u) τ = e
  through {b : ℝ} (hb : b ∈ I) (hle : τ ≤ b)
    {c : V 4 → ℝ} (hper : PerOn I c) (hcd : ContDiffOn ℝ ∞ c (slab I))
    (hi : ∀ x ∈ slab I, c x ≠ 1 → W.Inactive (p x))
    {K : Set ((P × E) × (Fin 4 → E))}
    (hK : IsCompact K) (hKW : MapsTo Prod.fst K W.dom)
    (hu : ∀ x ∈ slab (J ∩ Icc τ b), c x ≠ 0 → ((p x, u x), grad u x) ∈ K) : b ∈ J

class ContinuationAPI : Prop where
  solve {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {W : Wave P E} {n I τ p r d e} :
      W.PerData n I τ p r d e → ∃ J u, W.ContinuingSol n I τ p r d e J u

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave
