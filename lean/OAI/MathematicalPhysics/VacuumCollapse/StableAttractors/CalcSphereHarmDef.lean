module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Harmonic modes

An algebraic interface convenient for fields and equivariant operations:
`IsHarm` says the restriction to the sphere lies in a specified spectral
mode. It tests finite linear relations on evaluations. This expresses that
the restriction is a linear combination of scalar eigenfunctions, since
that scalar space is finite dimensional (for d ≥ 2).

See `Harmonic` for the finite interpolation theorem and
comparison with the differential formulation `IsAngEig`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

variable {d l : ℕ}

/-- Degree l eigenvalue of `-angLap` (in the range d ≥ 2 of interest). -/
def angEig (d l : ℕ) : ℝ := l * ((l : ℝ) + d - 2)

/-- Angular eigenfunction on sphere. Assumes two ambient derivatives. -/
structure IsAngEig {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ) (f : X d → E) : Prop where
  reg : COn 2 f (shell d)
  lap : ∀ x ∈ shell d, angLap f x = (-angEig d l) • f x

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Harmonic of degree l on sphere, tested by finite linear relations. -/
def IsHarm (l : ℕ) (f : X d → E) : Prop :=
  ∀ ⦃ι : Type⦄ (s : Finset ι) (x : ι → X d) (a : ι → ℝ),
    (∀ i ∈ s, x i ∈ shell d) →
    (∀ g : X d → ℝ, IsAngEig l g → ∑ i ∈ s, a i • g (x i) = 0) →
    ∑ i ∈ s, a i • f (x i) = 0

namespace IsHarm

variable {f g : X d → E}

lemma zero : IsHarm l (0 : X d → E) := by
  intro _ s x a _ _
  simp

lemma add (hf : IsHarm l f) (hg : IsHarm l g) : IsHarm l (f + g) := by
  intro _ s x a hx h
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hf s x a hx h,
    hg s x a hx h, add_zero]

lemma smul (hf : IsHarm l f) (c : ℝ) : IsHarm l (c • f) := by
  intro _ s x a hx h
  simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, hf s x a hx h, smul_zero]

lemma congr (hf : IsHarm l f) (hfg : Set.EqOn f g (shell d)) : IsHarm l g := by
  intro _ s x a hx h
  refine Eq.trans ?_ (hf s x a hx h)
  exact Finset.sum_congr rfl fun i hi => by rw [hfg (hx i hi)]

lemma map (hf : IsHarm l f) (T : E →ₗ[ℝ] F) : IsHarm l (fun x => T (f x)) := by
  intro _ s x a hx h
  simp only [← map_smul T, ← map_sum, hf s x a hx h, map_zero]

lemma of_map (T : E →ₗ[ℝ] F) (hT : Function.Injective T)
    (hf : IsHarm l (fun x => T (f x))) : IsHarm l f := by
  intro _ s x a hx h
  apply hT
  simp only [map_sum, map_smul, map_zero]
  exact hf s x a hx h

end IsHarm

lemma isHarm_pi {α : Type*} {G : α → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module ℝ (G i)] {f : X d → ∀ i, G i} :
    IsHarm l f ↔ ∀ i, IsHarm l (fun x => f x i) := by
  refine ⟨fun h i => h.map (LinearMap.proj i), ?_⟩
  intro hf _ s x a hx h
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  exact hf i s x a hx h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
