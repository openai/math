module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffQ
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw

/-!
Insertion of Euler factors in the reciprocity law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6.Patch Polynomial
open Nat (Primes)

variable (E : EC ℚ) (p : Primes) {R : Type} [CommRing R] [Algebra ℤ_[p] R] (χ : Γ →* R)

def token (q : Primes) : R :=
  (E.localPoly p q).eval₂ (algebraMap ℤ_[p] R) (χ (ratPlace q).arithFrob)

/-- Product away from p of the inverse Euler factors. -/
def fare (S : Finset Primes) : R :=
  product S (E.localPoly p) (algebraMap ℤ_[p] R) χ

lemma fare_def (S : Finset Primes) :
    E.fare p χ S = ∏ q ∈ S.erase p, E.token p χ q := rfl

lemma fare_of (S : Finset Primes) (hp : p ∉ S) :
    E.fare p χ S = ∏ q ∈ S, E.token p χ q := by
  rw [fare_def, Finset.erase_eq_of_notMem hp]

lemma fare_p (S : Finset Primes) : E.fare p χ (insert p S) = E.fare p χ S := by
  simp [fare_def]

lemma fare_diff {S T : Finset Primes} (h : S ⊆ T) :
    E.fare p χ (T \ S) * E.fare p χ S = E.fare p χ T := by
  have e : (T \ S).erase p = T.erase p \ S.erase p := by ext; simp; tauto
  rw [fare_def, fare_def, fare_def, e, Finset.prod_sdiff (Finset.erase_subset_erase _ h)]

variable {p}

lemma fare_singleton {q : Primes} (hq : q ≠ p) :
    E.fare p χ {q} = E.token p χ q := by
  rw [fare_of _ _ _ _ (by simpa using hq.symm), Finset.prod_singleton]

lemma map_token_ring {q : Primes} (hq : q ≠ p)
    {A : Type*} [CommRing A] (f : R →+* A) :
    f (E.token p χ q) =
      aeval (Ring.inverse (q.val:A) * f (χ (ratPlace q).arithFrob)) (E.eulerPoly q) := by
  rw [token, hom_eval₂, E.eval₂_localPoly hq]

lemma map_fare {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (S : Finset Primes) (f : R →+* A) (ν : Γ →* A) (hc : ∀ g, f (χ g) = ν g) :
    f (E.fare p χ S) = E.fare p ν S := by
  rw [fare_def, map_prod, fare_def]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hn := (Finset.mem_erase.mp hq).1
  rw [E.map_token_ring χ hn, hc, token, E.eval₂_localPoly hn]

lemma map_token_field {q : Primes} (hq : q ≠ p)
    {A : Type*} [Field A] (f : R →+* A) :
    f (E.token p χ q) =
      aeval (f (χ (ratPlace q).arithFrob) / q.val) (E.eulerPoly q) := by
  rw [E.map_token_ring χ hq, Ring.inverse_eq_inv, div_eq_inv_mul]

variable {E χ} [TopologicalSpace R] {j : Warp p} {f : R →+* ℂ}

lemma Test.token_ne (h : Test p χ j f) {q : Primes} (hq : q ≠ p) :
    f (E.token p χ q) ≠ 0 := by
  rw [E.map_token_field χ hq]
  exact E.aeval_eulerPoly_ne_zero _ (h.norm_le _)

lemma Test.fare_ne (h : Test p χ j f) (S : Finset Primes) :
    f (E.fare p χ S) ≠ 0 := by
  rw [fare_def, map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun _ hq => h.token_ne (Finset.mem_erase.mp hq).1

variable {y : E.cofShape → ℤ} {S T : Finset Primes} {b : ℤ_[p]}
variable {z : Γ → E.cofShape → R}

lemma Test.tw_fare (h : Test p χ j f) (hp : p ∈ S) (hs : S ⊆ T) :
    E.twS T (fun q => f (χ (ratPlace q).arithFrob)) = f (E.fare p χ (T \ S)) *
      E.twS S (fun q => f (χ (ratPlace q).arithFrob)) := by
  have hn : p ∉ T \ S := by simp [hp]
  rw [E.twS_mono hs (fun _ _ => h.norm_le _), E.fare_of _ _ _ hn, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun q hq =>
    (E.map_token_field χ (fun (e : q = p) => hn (e ▸ hq)) f).symm

lemma crit_fare_diff (hp : p ∈ S) (hs : S ⊆ T) :
    E.Crit y p χ T b (E.fare p χ (T \ S) • z) ↔ E.Crit y p χ S b z := by
  constructor
  · intro h j f hf
    have g := (h j f hf).smul (f (E.fare p χ (T \ S)))⁻¹
    rwa [rinse_smul, hf.tw_fare hp hs, mul_left_comm (j.base (b : ℚ_[p])),
      inv_mul_cancel_left₀ (hf.fare_ne _), inv_smul_smul₀ (hf.fare_ne _)] at g
  · intro h j f hf
    rw [rinse_smul, hf.tw_fare hp hs, mul_left_comm]
    exact (h j f hf).smul _

lemma crit_token_insert {q : Primes} (hp : p ∈ S) (hq : q ∉ S) :
    E.Crit y p χ (insert q S) b (E.token p χ q • z) ↔ E.Crit y p χ S b z := by
  have hne : q ≠ p := fun e => hq (e ▸ hp)
  rw [← E.fare_singleton χ hne]
  have he : ({q} : Finset Primes) = insert q S \ S := by
    ext a; by_cases h : a = q <;> simp [h,hq]
  rw [he]
  exact crit_fare_diff hp (Finset.subset_insert ..)

lemma Crit.fare (h : E.Crit y p χ {p} b z) (hp : p ∈ S) :
    E.Crit y p χ S b (E.fare p χ S • z) := by
  rw [← crit_fare_diff (Finset.mem_singleton_self _) (Finset.singleton_subset_iff.mpr hp)] at h
  have e : (S \ {p}).erase p = S.erase p := by ext; simp; tauto
  simpa only [fare_def, e] using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
