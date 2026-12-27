module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Strip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Leg
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.VaporAPI

/-! # Leg slot as a ξ-quotient -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut

lemma Brume.red_xi (p : Nat.Primes) (n) (a b) :
    red p n (xi p a b) = Leg.xiA p n (Leg.band a b) :=
  red_ofMist _ _

namespace Sense
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps : List (Cut (STw p I))} {i : I}
variable (x : Wrd I) (m : S.Moored ps i)
open LegTwist
variable {a b : ℝ} {τ : ℕ}

lemma duration_brume_xi (h : a ≤ b) :
    NatDuration (S.brume x m (Brume.xi p a b)) (legCut i (Leg.strip h)) := by
  rw [S.brume_apply, Brume.red_xi]
  exact S.xi_duration_slot x i (Leg.strip h) _

lemma duration_brume_xi_pow (h : a ≤ b) (τ : ℕ) :
    NatDuration (S.brume x m (Brume.xi p a b ^ τ)) (legCut i (τ • Leg.strip h)) := by
  rw [S.brume_apply, map_pow, Brume.red_xi, ← Leg.xiA_nsmul p S.n (Leg.band_nonneg.mpr h)]
  exact S.xi_duration_slot x i (τ • Leg.strip h) _

lemma brume_xi_pow_zero {h : a ≤ b}
    (hk : QSlot.Killed (S.slot x ps) (legCut i (τ • Leg.strip h))) :
    S.brume x m (Brume.xi p a b ^ τ) = 0 :=
  (S.duration_brume_xi_pow x m h τ).killed_iff.mp hk

lemma brume_eq_of_vapor {h : a ≤ b}
    (hk : QSlot.Killed (S.slot x ps) (legCut i (τ • Leg.strip h)))
    {u v : Brume p} (he : Vapor.of p a b τ u = Vapor.of p a b τ v) :
    S.brume x m u = S.brume x m v := by
  obtain ⟨w,e⟩ := (Vapor.of_eq_zero (a := a) (b := b) (τ := τ) (u-v)).mp (by simp [he])
  rw [← sub_eq_zero, ← map_sub, e, map_mul, brume_xi_pow_zero S x m hk, zero_mul]

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
