module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic

/-! Pointwise predicates. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d e : ℕ} (M : Atlas d) (N : Atlas e)

/-- Interior point (membership included). -/
def Interior (p : M) : Prop :=
  p ∈ M.pts ∧ ∀ ⦃c⦄, c ∈ M.charts → p ∈ c.dom → c.coord p ∈ interior c.box

/-- Local version of `Map` at `p ∈ M.pts`. -/
structure MapAt (k : ℕ∞) (f : M → N) (p : M) : Prop where
  mem : ∀ᶠ x in 𝓝[M.pts] p, f x ∈ N.pts
  cont : ContinuousWithinAt f M.pts p
  reg : ∀ ⦃c⦄, c ∈ M.charts → p ∈ c.dom → ∀ ⦃b⦄, b ∈ N.charts → f p ∈ b.dom →
    CNearAt k (b.coord ∘ f ∘ c.pt) c.box (c.coord p)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local version of `Plot` at `x ∈ s`. -/
structure PlotAt (k : ℕ∞) (f : E → M) (s : Set E) (x : E) : Prop where
  mem : ∀ᶠ y in 𝓝[s] x, f y ∈ M.pts
  cont : ContinuousWithinAt f s x
  reg : ∀ ⦃c⦄, c ∈ M.charts → f x ∈ c.dom →
    CNearAt k (c.coord ∘ f) s x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
