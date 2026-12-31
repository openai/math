module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Rep
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Trace support on component stabilizers

Interface also used to handle non-connected torsor presentations in
the self-dual sign clause of Hasse–Weil.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands

open CategoryTheory AG Space

/-- The endomorphism stabilizes some connected component (over K). -/
def Var.FixesComponent {K : Type} [Field K] (X : Var K) (g : End X.obj) : Prop :=
  ∃ x, ptMap g.left x ∈ connectedComponent x

/-- If an automorphism moves every component, the twisted character vanishes. -/
class ComponentTrace [Cohomology] [FiniteDimensionality] : Prop where
  vanishes {K : Type} [Field K] [CharZero K] (X : Var K)
    (l : ℕ) [Fact l.Prime] (i : ℕ)
    (g : End X.obj) (hg : IsOfFinOrder g) (h : ¬ X.FixesComponent g) (σ : AbsGal K) :
    LinearMap.trace _ _ ((Var.repMap l i g).toLinearMap ∘ₗ (X.rep l i).ρ σ) = 0

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
