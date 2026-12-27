module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Twill
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel

/-!
# The corner test

One power point (weight zero) is also a critical point.
Thus the critical determinant formula applies to those
same columns. Either rank zero hypothesis suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {y : E.cofShape → ℤ} {b : ℤ_[p]}
  {z : Γ → E.cofShape → Λ p}

lemma Kato.corner_pass (hk : E.Kato S ((0 : ℕ) : Branch p) y b z) (j : Warp p) :
    E.Pass y j 1 (fun g i => j.base (E.wound S 0 z g i))
      (j.base b * E.twS S (fun _ => 1)) := by
  let φ : Λ p →ₐ[ℤ_[p]] ℤ_[p] := { weight p ((0:ℕ) : ℤ) with commutes' := weight_base p 0 }
  let ψ := j.base.comp (algebraMap ℤ_[p] ℚ_[p])
  have h (g) : φ (wind (((0:ℕ) : Branch p)) g) = 1 := (weight_wind p 0 _).trans (pow_zero _)
  have := hk.imprimitive.pass j φ (continuous_weight _ _)
    ((Set.finite_singleton 1).subset (by rintro _ ⟨g,rfl⟩; exact h g))
    ψ (fun _ => rfl)
  simp only [h,map_one] at this
  exact this

lemma Kato.corner (hk : E.Kato (insert p S) ((0 : ℕ) : Branch p) y b z)
    (off : p ∉ S → E.GoodAt (ratPlace p))
    (hr : E.rank = 0 ∨ E.entireL 1 ≠ 0) :
    E.rank = 0 ∧ E.cof.Full p ∧
      (LinearIndependent ℚ_[p] (Twill.pairCols (E := E) y (E.wound (insert p S) 0 z)) ↔
        E.entireL 1 ≠ 0) ∧
      (E.entireL 1 ≠ 0 → ∃ q : ℚ, q ≠ 0 ∧
        padicValRat p q = E.cof.Mag (insert p S) p
          (Twill.pairCols (E := E) y (E.wound (insert p S) 0 z)) - (b.valuation : ℤ) ∧
        E.entireL 1 = (q : ℂ) * E.B) := by
  have hy := hk.vane
  rw [sign_nat,pow_zero] at hy
  obtain ⟨j⟩ := (inferInstance : Nonempty (Warp p))
  exact Twill.single_corner off hk.eligible hy hk.wound_relative hk.ne (hk.corner_pass j) hr

theorem rank_zero_corner (E : EC ℚ) (h : E.entireL 1 ≠ 0) : E.rank = 0 := by
  let p : Primes := ⟨2,Nat.prime_two⟩
  obtain ⟨S,hs⟩ := E.exists_eligible p
  obtain ⟨_,hy⟩ := E.exists_vane (sign_cases ((0 : ℕ) : Branch p))
  obtain ⟨_,_,hk⟩ := exists_kato hs hy
  rw [← Finset.insert_eq_of_mem hs.mem] at hk
  exact (hk.corner (fun hn => (hn hs.mem).elim) (.inr h)).1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
