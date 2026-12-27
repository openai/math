module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Tautological
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Const
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.BoxPrimary

/-!
# A copy of the prime cyclic group on a prime-to-p cover
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {p : Nat.Primes}

section
variable {M : Type} [AddCommGroup M]

private theorem inj (u : ZMod p →+ M) (h : u ≠ 0) :
    Function.Injective u := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra ne
  apply h
  ext y
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (y / x)
  rw [← (eq_div_iff ne).mp hn, ← zsmul_eq_mul, map_zsmul, hx, smul_zero, AddMonoidHom.zero_apply]

private theorem tors [Nontrivial M] (h : primary p M) :
    ∃ a : M, a ≠ 0 ∧ p.val • a = 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  obtain ⟨n, hn⟩ := h x
  induction n generalizing x with
  | zero => exact (hx (killed_zero_iff.mp hn)).elim
  | succ n ih =>
    by_cases e : p.val • x = 0
    · exact ⟨x, hx, e⟩
    exact ih _ e (by rw [killed_iff, ← mul_smul, ← pow_succ]; exact hn)

private theorem fin [Finite M] : Finite {u : ZMod p →+ M // u ≠ 0} :=
  have : Finite (ZMod p →+ M) := Finite.of_injective _ DFunLike.coe_injective
  inferInstance

private theorem prime_card [Finite M] [Nontrivial M] (h : primary p M) :
    ¬ p.val ∣ Nat.card {u : ZMod p →+ M // u ≠ 0} := by
  obtain ⟨a, ha, hz⟩ := tors h
  let u : ZMod p →+ M := ZMod.lift p ⟨zmultiplesHom M a, by simpa using hz⟩
  have ne : u ≠ 0 := by
    intro e
    apply ha
    have := DFunLike.congr_fun e (((1 : ℤ) : ZMod p))
    rw [show u = _ from rfl, ZMod.lift_coe] at this
    simpa using this
  have z : p.val • u = 0 := by
    ext x
    rw [AddMonoidHom.smul_apply, ← map_nsmul, nsmul_eq_mul]
    simp
  have div := addOrderOf_dvd_natCard u
  classical
  have : Finite {u : ZMod p →+ M // ¬ u = 0} := fin
  rw [addOrderOf_eq_prime z ne,
    ← Nat.card_congr (Equiv.sumCompl (fun v : ZMod p →+ M => v = 0)), Nat.card_sum] at div
  simp at div
  exact fun d => p.prop.not_dvd_one ((Nat.dvd_add_iff_left d).mpr div)
end

variable {R : Type} [CommRing R] [Countable R] [IsNoetherianRing R]
  [IsDomain R] [IsIntegrallyClosed R]

/-- A finite primary local system receives an injection of the constant
prime cyclic group on a prime-to-p finite étale cover. -/
public theorem normal_prime_cover {A : Box (spec R)} (a : A.Lives)
    (h : RawPrimary p A) (s : A.RawSingle 0)
    (small : ∀ x, Finite (A.stalk x)) (ne : ∀ x, Nontrivial (A.stalk x)) :
    ∃ (Y : Land) (f : Y ⟶ spec R), FinMap f ∧ Et f ∧
      (∀ x, ¬ p.val ∣ Nat.card {y // f y = x}) ∧
      ∃ u : (constant Y (ZMod p)).raw (pull f A), u.Closed 0 ∧ u.Monic := by
  obtain ⟨Y, f, hf, et, e, u, c, w⟩ := normal_tautological (lives_constant _ (ZMod p)) a
    (constant_rawSingle _ _) s (fun _ v => v ≠ 0) (by
      intro x y t u v eq
      rw [fly_constant] at eq
      change ∀ α, A.fly t (u α) = v α at eq
      refine not_congr ⟨?_, ?_⟩
      · rintro rfl
        ext α
        rw [← eq]; simp
      · rintro rfl
        ext α
        apply (a t).1
        rw [eq]; simp)
    (fun _ => fin)
  refine ⟨Y, f, hf, et, fun x => ?_, u, c, fun y α β h => ?_⟩
  · rw [Nat.card_congr (e x)]
    exact prime_card (h x)
  · exact inj _ (e _ ⟨y, rfl⟩).property ((w y α).symm.trans (h.trans (w y β)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
