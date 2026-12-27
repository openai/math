module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight

/-!
The kernel of a specialization in the last variable is principal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open PowerSeries
open scoped PowerSeries.WithPiTopology

theorem dvd_sub_eval {R : Type} [CommRing R] [TopologicalSpace R] [Tight R]
    (e : PowerSeries R →+* R) (he : ∀ a, e (C a) = a) (f : PowerSeries R) :
    X - C (e X) ∣ f - C (e f) := by
  refine (WithPiTopology.denseRange_toPowerSeries R).induction_on f ?_ ?_
  · simp_rw [← Ideal.mem_span_singleton]
    exact (Tight.closed_submodule (PowerSeries R) _
      (Ideal.span {X - C (e X)})).preimage
      (continuous_id.sub ((Tight.continuous C).comp (Tight.continuous e)))
  intro g
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
      rw [Polynomial.coe_add, map_add, map_add, add_sub_add_comm]
      exact dvd_add ha hb
  | monomial k a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
        map_mul, map_pow, he, ← mul_sub]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
