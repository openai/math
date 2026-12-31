module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Dealt.Canteen

/-!
# Pooling readings over-mask
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open MeasureTheory Filter Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ] {V : Set G}

/-- Consistency of readings from deals in a priced category. For each
small aperture, it suffices to realize all masks as paid using a common
scalar aside from inverse-volume normalization. -/
lemma consistent_of_dealt {C : TriCat.{0}} {q : C → ℂ} (charge : IsCharge q)
    {r : Jordan μ → Ripple} (c : ℚ)
    (get : ∀ᶠ a in 𝓝[>] (0:ℚ), ∃ (s : ℝ) (v : Jordan μ → C),
      ∀ m, Thick V m →
        r m a (c*a) (((μ.real m)⁻¹ * s) • q (v m)) ∧
        ∀ p : Finpartition m, Dealt (v m) (fun i : drops p => v i)) :
    Consistent V r := by
  refine fun m h p => ⟨c, ?_⟩
  filter_upwards [get] with a ⟨s,v,k⟩
  refine ⟨fun i => (((μ.real i.val)⁻¹ * s) • q (v i.val)), ?_,
    fun i => (k i.val (h.drop i.prop)).1⟩
  convert (k _ h).1 using 1
  rw [((k _ h).2 p).pay charge, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_smul]
  congr 1
  change μ.real i.val / μ.real m * _ = _
  rw [div_eq_mul_inv, mul_comm (μ.real i.val), ← mul_assoc _ _ s,
    mul_assoc _ (μ.real i.val), mul_inv_cancel₀ (h.drop i.prop).1.ne', mul_one]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
