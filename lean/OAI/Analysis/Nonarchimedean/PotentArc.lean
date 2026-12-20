module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Potent arcs over extensions

An arc of field homomorphisms is potent if it is contractive, converges on the closed
disk and has relative displacement of supremum one. The target field can be larger
than the source. To transfer finite estimates back to the source, we require that
polynomial norms on every finite tuple admit simultaneous approximation there.
-/

@[expose] public section

open Filter PowerSeries
open scoped Topology

namespace OAI.Analysis.Nonarchimedean

/-- For every finite tuple in `Ω`, its polynomial norms can be approximated
simultaneously on arbitrary finite lists of polynomials by tuples in `E`. -/
def SpecializesPolynomialNorms (E Ω : Type*) [NormedField E] [NormedField Ω] [Algebra E Ω] : Prop :=
  ∀ (σ : Type) [Finite σ] (z : σ → Ω),
    (fun P : MvPolynomial σ E => ‖MvPolynomial.aeval z P‖) ∈
      closure (Set.range fun y : σ → E => fun P => ‖MvPolynomial.aeval y P‖)

/-- The arc `a` is based at the inclusion of `E` in `Ω`. It converges on
the closed disk of radius `r`, and its relative displacement has supremum one. -/
structure IsPotentArc {E Ω : Type*} [NormedField E] [NormedField Ω] [Algebra E Ω]
    (r : ℝ) (a : E →+* PowerSeries Ω) : Prop where
  radius_pos : 0 < r
  constantCoeff_eq : ∀ f, constantCoeff (a f) = algebraMap E Ω f
  weight_le : ∀ f n, ‖coeff n (a f)‖ * r ^ n ≤ ‖f‖
  weight_tendsto : ∀ f, Tendsto (fun n => ‖coeff n (a f)‖ * r ^ n) atTop (𝓝 0)
  exists_displacement_gt : ∀ c : ℝ, c < 1 → ∃ f n, n ≠ 0 ∧ c * ‖f‖ < ‖coeff n (a f)‖ * r ^ n

universe u

/-- There is a potent arc with values in an extension whose polynomial norms specialize. -/
def HasPotentExtension (E : Type u) [NormedField E] : Prop :=
  ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : NormedAlgebra E Ω),
    SpecializesPolynomialNorms E Ω ∧ ∃ (r : ℝ) (a : E →+* PowerSeries Ω), IsPotentArc r a

theorem specializesPolynomialNorms_self (E : Type*) [NormedField E] :
    SpecializesPolynomialNorms E E :=
  fun _ _ z => subset_closure ⟨z, rfl⟩

end OAI.Analysis.Nonarchimedean
