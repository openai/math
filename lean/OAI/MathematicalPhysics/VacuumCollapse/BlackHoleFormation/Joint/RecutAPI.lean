module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Test
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointAF
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Recutting interface

Inputs (from the visible construction): a pilot in Smooth AF and an open
test. Near the pilot the visible construction succeeds, with everything
marked hot strictly black. At the pilot one can make a compact change of
slice, with hot anchors testifying to large enclosing area on the new slice.

Outputs: a pilot such that near it we have the successful visible construction,
black anchors and large enclosing cost *on the given marking*.

`P` abstracts all conclusions about the solution curve and the large-scale
future that are independent of the marking (the `D` argument is for an
indicated set of useful black points).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

/-- Large area certificate on data via a strictly short map to a plane.
Implies the lower bound `N` for normalized Hausdorff area (project, using
the Hausdorff measure inequality on countably many Lipschitz pieces).
A convenient criterion stable under perturbations. -/
def Projects (d : Data) (N : ℝ) (S : Set (V 3)) : Prop :=
  ∃ D ⊆ S, ∃ f : V 3 → V 2, ENNReal.ofReal N ≤ MeasureTheory.volume (f '' D) ∧
    ∀ x ∈ D, ContDiffAt ℝ 1 f x ∧
    ∀ v ≠ 0, let w := fderiv ℝ f x v; w ⬝ᵥ w < bil (d.h x) v v

/-- `K` anchors large enclosing area even disregarding region `R`. -/
def Cost (d : Data) (K R : Set (V 3)) (L : ℝ) : Prop :=
  ∃ N, L < N ∧ ∀ Q, K ⊆ Q → IsCompact Q → Projects d N (frontier Q \ R)

namespace Recut

/-- One can recut the successful example compactly so that some compact
hot marks (anchors) carry high cost. -/
def Prospects (X : Mission) (T : Test) (L : ℝ) : Prop :=
  ∃ (K : Set (V 3)) (B : Ball) (τ : V 3 → X.M),
    IsCompact K ∧ B.closed ⊆ K ∧ X.g.MG X.U τ ∧ τ =ᶠ[cocompact _] X.σ ∧
    MapsTo τ K (T.hot X) ∧ Cost (X.g.data τ) K B.closed L

variable (P : ∀ X : Region, Set X.M → Prop)

/-- Marked test entirely inside D in a successful mission. -/
def Win (p : AF) (T : Test) : Prop :=
  ∃ X : Mission, X.Valid ∧ X.data = p.d ∧
    ∃ D, P X.toRegion D ∧ T.hot X ⊆ D

/-- Pilot input. -/
def Pilot (A : ℝ) : Prop :=
  ∃ (p : AF) (X : Mission) (T : Test),
    (∃ R, p.d.StaticEnd p.m R) ∧ (∃ D, IsCompact D ∧ Insert.Witness p.d D) ∧
    X.Valid ∧ X.data = p.d ∧ Prospects X T (A * p.m ^ 2) ∧
    ∀ᶠ q in 𝓝 p, Win P q T

/-- Pilot output. -/
def Post (A : ℝ) (p : AF) : Prop :=
  (∃ R, p.d.StaticEnd p.m R) ∧
  ∃ (K : Set (V 3)) (B : Ball), IsCompact K ∧ B.closed ⊆ K ∧
    (∃ D, IsCompact D ∧ B.c ∉ D ∧ Insert.Witness p.d D) ∧
    ∀ᶠ q in 𝓝 p, Cost q.d K B.closed (A * q.m ^ 2) ∧
      ∃ X : Mission, X.Valid ∧ X.data = q.d ∧
        ∃ D, P X.toRegion D ∧ MapsTo X.σ K D

class API : Prop where
  recut (P : ∀ X : Region, Set X.M → Prop) (A : ℝ) : Pilot P A → ∃ p, Post P A p

lemma Prospects.mono {X : Mission} {T : Test} {L L' : ℝ}
    (h : Prospects X T L) (hl : L' ≤ L) : Prospects X T L' := by
  obtain ⟨K,B,τ,hK,hB,hmg,hτ,hm,N,hN,hN'⟩ := h
  exact ⟨K,B,τ,hK,hB,hmg,hτ,hm,N,hl.trans_lt hN,hN'⟩

end Recut

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
