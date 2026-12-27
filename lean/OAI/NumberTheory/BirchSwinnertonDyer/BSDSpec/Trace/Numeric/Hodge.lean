module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Num
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric.Harvest.Harvest

/-!
# Hodge spans via common tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
open Abelian Sato Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {A : Points K} {η : AlgebraicClosure K →ₐ[K] ℂ}

theorem wedge_realizes (hA : A.IsAV) (M : Mark A η) (m : ℕ) :
    ∃ r : Schur.Recipe Unit, ∀ v : View, Schur.Realizes (fun _ => A) r m v.ℓ (wedgeRep M v m) := by
  exact Harvest.wedge_realizes hA M m

theorem orbit_hodge (hA : A.IsAV) (M : Mark A η) (v : View) (j : ℕ)
    (x : Coh M.n (2 * j)) :
    (∀ᶠ g in 𝓝 1, (tateRep M v j).ρ g x = x) ↔
      x ∈ Submodule.span ℂ {y : Coh M.n (2 * j) | Hodge M y} := by
  exact Harvest.orbit hA M v j x

theorem span_hodge (hA : A.IsAV) (M : Mark A η) (v : View) (j : ℕ)
    (x : Coh M.n (2 * j)) (hx : x ∈ (tateRep M v j).ρ.invariants) :
    x ∈ Submodule.span ℂ {y : Coh M.n (2 * j) |
      Hodge M y ∧ ∀ᶠ g in 𝓝 1, (tateRep M v j).ρ g y = y} := by
  refine Submodule.span_mono ?_ ((orbit_hodge hA M v j x).mp (.of_forall hx))
  exact fun y hy => ⟨hy, (orbit_hodge hA M v j y).mpr (Submodule.subset_span hy)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Numeric
