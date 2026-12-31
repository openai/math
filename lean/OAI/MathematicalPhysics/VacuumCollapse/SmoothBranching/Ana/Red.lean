module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.EffDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ObsAJ

/-!
# Effective Jacobi readings

Computability claim in the last paragraph of the observation randomness
theorem; see Im3. We use data coordinates, so the initial unit direction
is expressed in the initial manifold and the affine normalization takes
initial frequency one against the unit normal. For the Jacobi measurement
we use the invariant Euclidean operator norm, also supplying a computable
orthonormal screen basis at the data (the vectors `e i` below, mapped into
the initial surface). `Eff` for the measurement means the value is computable
uniformly from the real argument, subject to the indicated range promise.

Here and as for `Obs.Jacobi`, the geodesic is specified by its tail:
we give the geodesic from the data continuing that very tail. `L` is the
full remaining lifetime in M (future).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Matrix

variable {N : Mfd 4}

/-- Launch a ray in the given data direction. -/
def launch (g : Lor N) (σ : V 3 → N) (x v : V 3) : Tangent N :=
  ⟨σ x, g.normal (flat 3) σ x + jac (flat 3) N σ x *ᵥ v⟩

def ScreenData (h : Mat 3 3) (v : V 3) (e : Fin 2 → V 3) : Prop :=
  bil h v v = 1 ∧
  (∀ i, bil h v (e i) = 0) ∧ (∀ i k, bil h (e i) (e k) = if i = k then 1 else 0)

def RedComputable (g : Lor N) (M : Set N) (σ : V 3 → N) (γ : ℝ → Tangent N) : Prop :=
  Eff (g.data σ) →
  ∃ (x v : V 3) (e : Fin 2 → V 3) (L : ℝ),
    let p := launch g σ x v
    ScreenData ((g.data σ).h x) v e ∧
    g.FinalNull M p L ∧ g.SameTail M p L γ ∧ ¬ g.Lives M p L ∧
    Eff x ∧ Eff v ∧ Eff e ∧ Eff L ∧
    Eff (fun s : {s : ℝ // s ∈ Ioc 0 L ∧ s < 1} => g.j M p L s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana
