module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof.Fogbank

/-!
# Existence of a ray modulus
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof

open Common
open Nat (Primes)

variable [Palette]

omit [Palette] in
private lemma power (q : Primes) (d : ℕ) {n} (hn : n ≠ 0) : q.val ∣ d^n ↔ q.val ∣ d :=
  ⟨q.prop.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self _ hn)⟩

private lemma base : ∃ d, 2 < d ∧ ∀ q : Primes, q.val ∣ d ↔ ¬ Sound q := by
  classical
  have h : {q | ¬ Sound q}.Finite := often
  let d := ∏ q ∈ h.toFinset, q.val
  have hd : 0 < d := Finset.prod_pos (fun q _ => q.prop.pos)
  have dv (q : Primes) : q.val ∣ d ↔ ¬ Sound q := by
    rw [q.prop.prime.dvd_finsetProd_iff]
    simp only [Set.Finite.mem_toFinset, _root_.Set.mem_ofPred_eq,
      Nat.prime_dvd_prime_iff_eq q.prop (Subtype.property _), Subtype.val_inj]
    simp
  obtain ⟨q,hq⟩ := exists_unsound
  have ht := q.prop.two_le.trans (Nat.le_of_dvd hd ((dv q).mpr hq))
  exact ⟨d^2, by nlinarith, fun v => by rw [power v _ (n := 2) (by decide),dv]⟩

theorem exists_valid : ∃ d, Valid d := by
  obtain ⟨d,hd,h⟩ := base
  have : NeZero d := ⟨by omega⟩
  obtain ⟨n,C⟩ := cloud (dvd_refl d) (by intro q; rw [h,not_not]; exact id)
  refine ⟨d^n,NeZero.ne _,fun q => by rw [power q _ C.pos.ne',h],?_⟩
  intro a ha hu
  obtain ⟨φ,e⟩ := ha.of_dvd (dvd_pow_self d C.pos.ne')
  apply unit_mod_high hd hu
  rw [e]
  suffices φ.val = 1 by rw [this];rfl
  refine detect fun χ => ?_
  obtain ⟨A⟩ := exists_lift χ
  have f := formula A C ha e (show gNorm (star a) = 1 by rw [gNorm_star,hu])
  simpa [← gNorm_in,hu,beam_one] using f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.RayProof
