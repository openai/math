module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RelativeFinite

/-!
# Base hypotheses for large ℓ
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open _root_.CategoryTheory CategoryTheory Filter _root_.Function Function Set


theorem often_odd : ∀ᶠ p : Nat.Primes in cofinite, Odd p.val := by
  filter_upwards [eventually_cofinite_ne (⟨2, Nat.prime_two⟩ : Nat.Primes)] with p hp
  exact p.prop.odd_of_ne_two fun h => hp (Subtype.ext h)

theorem often_clean (A : AV ℚ) : ∀ᶠ p : Nat.Primes in cofinite, NoP A.Sha p := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite Subtype.val_injective
  filter_upwards [h.eventually (eventually_gt_atTop (Nat.card A.Sha))] with p hp
  exact (NoP.iff_ord p).mpr (padicValNat.eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt Nat.card_pos hp))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
