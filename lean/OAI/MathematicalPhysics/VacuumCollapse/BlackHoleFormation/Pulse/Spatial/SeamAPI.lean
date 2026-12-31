module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Seam.RefMap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field

/-!
# Gauge change across spatial infinity: interface

An exact seam construction and its uniform Lipschitz estimate.
The construction acts on one spacetime at a time (no choice
depending on bounds for a family).

Future seed estimates are needed only on its foot x=1. There the
critical Weyl profile transforms by the leading-order, flat-space
flip; in particular no continuation of its seam identity to
a neighborhood is needed.

We also transfer first variations at finite points, under
a qualitative safety condition included among the outputs
of the estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter
open Complex (I)
open scoped ComplexConjugate ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.Ultra

def seamCost (A : ℝ) (a : V 3) (d : ℝ) (k : ℕ) (maps : Bool → Pt → Pt) : Estimate :=
  .all (fun p : Pt => Wing.future.band A p ∧ p.Regular) fun p =>
    .jet d k (σ p.t ^ 15) (fun i z => maps i z - Seam.reference a z) p

/-- The operations supported by a seam algorithm. -/
structure SeamRecipe where
  collar : V 3 → Raw → Raw
  transition : V 3 → Raw → Pt → Pt

def SeamRecipe.seed (r : SeamRecipe) (a : V 3) (s : Raw) (H : Crit) : Seed :=
  ⟨r.collar a s, 0, H⟩

class SeamTheory where
  recipe : SeamRecipe
  /-- Safety margins sufficient to propagate convergence of secants. -/
  robust : ℝ → V 3 → Raw → Prop
  estimate : ∀ {A : Hy ℝ} {a : Hy (V 3)} {d α : Hy ℝ}, Regime A a d α →
    ∀ {k : ℕ} {s : Hy (Bool → Raw)} {H K : Hy (Bool → Crit)},
    Ev (∀ i, Works (Wing.past.domain A) (s i)) →
    Ev (∀ i, (H i).Good ∧ (K i).Good ∧ Crit.Flip (H i) (K i)) →
    Estimate.O α (critCost d (k+20) H) →
    Estimate.O α (critCost d k K) →
    Estimate.O α
      (interiorCost .past (Wing.past.domain A) a d (k+20) H s) →
    Ev (∀ i, Seed.Ok .future A (recipe.seed a (s i) (K i))) ∧
    Ev (∀ i (s' : Raw),
      (∀ p, Wing.future.band A p → s' p.ap = recipe.collar a (s i) p.ap) →
      ∀ p, Wing.future.band A p → SeamAt (s i) s' (recipe.transition a (s i)) p) ∧
    Estimate.O α
      (seedCost .future A (-a) d k (fun i => recipe.seed a (s i) (K i))) ∧
    Estimate.O α (seamCost A a d k (fun i => recipe.transition a (s i))) ∧
    Ev (∀ i, robust A a (s i))
  smooth : ∀ {A : ℝ} {a : V 3} {θ : Quad} {k : ℕ} {s : Hy (Four → Raw)} {s₀ : Raw},
    Ev (∀ i, robust A a (s i)) →
    (∀ p : Pt, A < Real.exp p.t → p.x ∈ Set.Ioo (0:ℝ) (7/5) → p.q ≠ 0 →
      θ.SmoothAt (k+8) s s₀ p.ap) →
    ∀ p, Wing.future.band A p →
      θ.SmoothAt k (fun i => recipe.collar a (s i)) (recipe.collar a s₀) p.ap ∧
      θ.SmoothAt k (fun i => recipe.transition a (s i)) (recipe.transition a s₀) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
