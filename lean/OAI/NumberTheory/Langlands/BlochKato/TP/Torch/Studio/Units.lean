module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Project
import OAI.ArithmeticGeometry.Langlands.OrderFree

/-!
# The unit criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticGeometry.Langlands

open _root_.NumberField

lemma pRed {p : ℕ} [Fact p.Prime] (F : GField)
    (I : Ideal (AinfOrder p F)) [I.IsMaximal] :
    (p : AinfOrder p F) ∈ I := by
  rw [← map_natCast (algebraMap (AinfC p) (AinfOrder p F))]
  change (p : AinfC p) ∈ I.under (AinfC p)
  rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under ..)]
  change ¬ IsUnit _
  rw [box_isUnit_iff, map_natCast, CharP.cast_eq_zero]
  exact not_isUnit_zero

lemma pUnits : PUnits where
  test {F p z} h := by
    rw [← Ideal.span_singleton_eq_top]
    by_contra hu
    obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ hu
    let J := I.under (𝓞 F)
    have hp : (p.val : 𝓞 F) ∈ J := by
      change algebraMap _ _ _ ∈ I
      rw [map_natCast]
      exact pRed F I
    let v : FinPlace F := ⟨J,inferInstance,by
      intro e; rw [e,Ideal.mem_bot] at hp
      exact Nat.cast_ne_zero.mpr p.property.ne_zero hp⟩
    have hv : v.p = p := Nat.Primes.coe_nat_injective
      ((Nat.prime_dvd_prime_iff_eq v.p.property p.property).mp ((v.natCast_mem _).mp hp))
    exact h ⟨v,hv⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr
      (show z ∈ J from hi (Ideal.mem_span_singleton_self _)))

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
