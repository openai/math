module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# Symmetrizable first-order systems: finite-order stability contract

Compared with `Sym.API`, allow a smooth *variable* positive energy form.
As before, the parameter field can represent explicit dependence on the
independent variables.

This is a high regularity local-theory ingredient. The result is stated
for perturbations of a solution on a periodic slab. If parameter fields,
data and forcings converge with `k+10` derivatives to those of that solution,
then on an interior slab we can solve with convergence through `k` derivatives;
we also have persistence of smoothness (even if the limit problem is
not itself smooth).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

@[expose] public section
noncomputable section
open Filter Set
open scoped ContDiff

structure VarSymSystem (P E : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dom : Set (P × E)
  A : Fin 3 → P × E → E →L[ℝ] E
  F : P × E → E
  B : P × E → E →L[ℝ] E →L[ℝ] ℝ
  open_dom : IsOpen dom
  smooth_A : ∀ i, ContDiffOn ℝ ∞ (A i) dom
  smooth_F : ContDiffOn ℝ ∞ F dom
  smooth_B : ContDiffOn ℝ ∞ B dom
  energy : ∀ z ∈ dom, IsEnergy (B z)
  sym : ∀ i z, z ∈ dom → IsSym (B z) (A i z)

def VarSymSystem.resid {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : VarSymSystem P E)
    (p : V 4 → P) (u : V 4 → E) (y : V 4) : E :=
  pd 0 u y - (∑ i : Fin 3, S.A i (p y, u y) (pd i.succ u y)) - S.F (p y, u y)

class VarSymAPI : Prop where
  solve {P E : Type}
      [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (S : VarSymSystem P E)
      {k : ℕ} (hk : 6 ≤ k) {I : Set ℝ} (hI : IsOpen I)
      {a b τ : ℝ} (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
      {p₀ : V 4 → P} {u₀ : V 4 → E}
      (hp₀ : PerOn I p₀) (hu₀ : PerOn I u₀)
      (hcu₀ : ContDiffOn ℝ (k + 10) u₀ (slab I))
      (hpu₀ : ∀ y ∈ slab I, (p₀ y, u₀ y) ∈ S.dom)
      {ι : Type} {l : Filter ι}
      {p : ι → V 4 → P} {d : ι → V 3 → E} {g : ι → V 4 → E}
      (hp : TendsCOn (k + 10) l p p₀ (slab I))
      (hd : TendsCOn (k + 10) l d (slice u₀ τ) univ)
      (hg : TendsCOn (k + 10) l g (S.resid p₀ u₀) (slab I))
      (hper : ∀ᶠ i in l, PerOn I (p i) ∧ IsPeriodic (d i) ∧ PerOn I (g i)) :
      ∃ u, TendsCOn k l u u₀ (slab (Ioo a b)) ∧
        ∀ᶠ i in l, PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ k (u i) (slab (Ioo a b)) ∧
          (∀ y ∈ slab (Ioo a b), (p i y, u i y) ∈ S.dom) ∧
          slice (u i) τ = d i ∧
          EqOn (S.resid (p i) (u i)) (g i) (slab (Ioo a b)) ∧
          (ContDiffOn ℝ ∞ (p i) (slab I) → ContDiff ℝ ∞ (d i) →
           ContDiffOn ℝ ∞ (g i) (slab I) → ContDiffOn ℝ ∞ (u i) (slab (Ioo a b)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
