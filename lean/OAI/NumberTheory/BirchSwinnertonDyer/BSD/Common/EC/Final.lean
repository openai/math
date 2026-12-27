module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Current
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Removed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cleared

/-!
# No horizontal poles

For a non-exceptional prime we have horizontal payment. For an exceptional
one we use removal via the unit-on-powers result. Thus we get a Ledger
(horizontal denominator-free).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ}
variable {D : Screen (Λ p) (Γ × E.cofShape)}
variable {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p}

theorem ledger_of_away (hz : E.Kato S τ y b z) (hd : Model S (E.gear p (wind τ)) D)
    (away : ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 → (p.val : Λ p) ∉ v →
      ¬ hz.eligible.Except τ v →
      Pay v.primeCompl (wedge (E.columns S τ y z)) D.psi) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∃ h, E.Ledger S τ y D (c*b) (algebraMap _ (Λ p) c • z) h := by
  have pay : Pay (Submonoid.powers (p.val : Λ p)) (wedge (E.columns S τ y z)) D.psi := by
    refine pay_of_height ?_ ?_
    · rintro _ ⟨k,rfl⟩
      rw [map_pow, map_natCast]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
    intro v _ hh le
    have hp : (p.val : Λ p) ∉ v := le (Submonoid.mem_powers _)
    by_cases e : hz.eligible.Except τ v
    · obtain ⟨c,hc,h,he⟩ := removed_using (fun A _ _ _ _ hw hD =>
        let ⟨_,_,g,hc⟩ := (A.parity p).opens hw hD
        ⟨_, by simpa [weight] using hc 1 (by simp) 0, _, g.credit⟩)
        hz hd v inferInstance hp e
      exact ⟨c,hc,h,fun _ => by rw [← wedge_scale]; exact he _⟩
    · exact away v hh hp e
  obtain ⟨_,⟨k,rfl⟩,h,e⟩ := pay
  have ne : (p.val : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  exact ⟨_,ne,h,hd,hz.scale ne,fun u => by rw [wedge_scale,map_pow,map_natCast,e]⟩

theorem exists_ledger (hz : E.Kato S τ y b z)
    (hd : Model S (E.gear p (wind τ)) D) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∃ h, E.Ledger S τ y D (c*b) (algebraMap _ (Λ p) c • z) h := by
  exact ledger_of_away hz hd fun _ _ hh hp e => horizontal_dividend hh hp e S hz hd

/-- Clear one common denominator *after* choosing the models. -/
theorem book {I : Type*} [Fintype I] (τ : I → Branch p)
    (y : I → E.cofShape → ℤ) (D : I → Screen (Λ p) (Γ × E.cofShape))
    (z : I → Γ → E.cofShape → Λ p)
    (hz : ∀ i, E.Kato S (τ i) (y i) b (z i))
    (hd : ∀ i, Model S (E.gear p (wind (τ i))) (D i)) :
    ∃ c : ℤ_[p], c ≠ 0 ∧
      ∀ i, ∃ h, E.Ledger S (τ i) (y i) (D i) (c*b) (algebraMap _ (Λ p) c • z i) h := by
  choose d dn h g using fun i => exists_ledger (hz i) (hd i)
  have ne : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => dn i
  refine ⟨_,ne, fun i => ?_⟩
  obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [ha] at ne ⊢
  rw [mul_comm (d i),map_mul,mul_smul,mul_assoc]
  exact ⟨_, (g i).scale (right_ne_zero_of_mul ne)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
