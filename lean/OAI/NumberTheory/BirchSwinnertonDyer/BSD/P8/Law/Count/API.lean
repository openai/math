module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Finish


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count

open BSDSpec.P8.Law Function Finset

open scoped BigOperators

variable (q : ℕ) [Fact q.Prime]
variable (V : Type*) [AddCommGroup V] [Module (ZMod q) V]

theorem nonsingular [Finite V] :
    (Nat.card {b : Sym q V // b.val.Nondegenerate} : ℝ) / Nat.card (Sym q V) =
      beta q (Module.finrank (ZMod q) V) := by
  exact Engine.nonsingular q V

theorem surjective [Finite V] (W : Type*) [AddCommGroup W] [Module (ZMod q) W] [Finite W] :
    (Nat.card {f : V →ₗ[ZMod q] W // Surjective f} : ℝ) / Nat.card (V →ₗ[ZMod q] W) =
      ∏ j ∈ range (Module.finrank (ZMod q) W),
        (1 - (q : ℝ)^((j : ℤ) - Module.finrank (ZMod q) V)) := by
  exact Engine.surjective q V W

theorem elliptic_eq (r : ℕ) : proportion q 1 r = elliptic q r := by
  exact Engine.elliptic_eq q r

theorem asymptotic (g r : ℕ) (hg : 0 < g) :
    |1 - proportion q g r - (q : ℝ)⁻¹| ≤ 10 / (q : ℝ)^3 := by
  exact Engine.asymptotic q g r hg

variable {q V} {e : V →ₗ[ZMod q] V →ₗ[ZMod q] ZMod q}
  (alt : e.IsAlt) (nd : e.Nondegenerate)
include alt nd

theorem transitive {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ f : Sp e, f.val x = y := by
  exact Engine.transitive alt nd hx hy

theorem centralizer (a : V →ₗ[ZMod q] V)
    (ha : ∀ (f : Sp e) x, a (f.val x) = f.val (a x)) :
    ∃ c : ZMod q, ∀ x, a x = c • x := by
  exact Engine.centralizer alt nd a ha

theorem average [Finite V] [Fintype (Sp e)] (g r : ℕ) (hg : Module.finrank (ZMod q) V = 2 * g) :
    (𝔼 f : Sp e,
      conditional q r (Module.finrank (ZMod q) (LinearMap.ker (f.val.toLinearMap - LinearMap.id)))) =
      proportion q g r := by
  exact Engine.average q alt nd g r hg

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
