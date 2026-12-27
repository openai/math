module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Input to the comparison with the classical Dirichlet series
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CategoryTheory Filter Abelian Trace BSD BSD.Common
open scoped TensorProduct RepNotation

open Polynomial

public lemma melody (T : Artin) {a b : ℕ → ℂ} {N : ℕ}
    (A : AV ℚ) (e : A.spec.Coeff) (he : IsIdempotentElem e)
    (H : Note a b N A.spec e) :
    ∃ (D : EulerProduct ℚ) (c : ℂ), D.Converges ∧
      D.HasLeading (multiplicity A.spec e (unit ℚ).ρ) c ∧
      (∀ v, D.factor v 1 ≠ 0) ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v, q v = p →
        D v = (X^2 - C (a p) * X + C (p * b p)).reverse := by
  let := Places.canonical ℚ
  have s := T A.spec e (unit ℚ).ρ A.spec_isAV he
  obtain ⟨D,hD⟩ := s.existsUnique.exists
  obtain ⟨c,hc⟩ := (s.leading _ hD).exists
  refine ⟨D,c,s.converges _ hD,hc,?_,?_⟩
  · intro v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    change D.factor v.toPrime _ ≠ _
    rw [(isArtin_iff A _ _ (Algebra.ofId _ _) he _).mp hD,factor_ofCovariant]
    exact inv_ne_zero ((A.twistEuler_good (he.map _) (openKer_pull_quotient _ _)).D_ne_zero
      (by norm_num) _)
  · intro p hp hn v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    change q v.toPrime = p → D v.toPrime = _
    rintro rfl
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    have hl : ¬ ℓ.val ∣ q v.toPrime := mt (dvd_q_iff v ℓ).mp hℓ
    have hl' : ¬ q v.toPrime ∣ ℓ.val * N := by
      intro h
      have k := (hp.dvd_mul.mp h).resolve_right hn
      exact hl (dvd_of_eq ((Nat.prime_dvd_prime_iff_eq hp ℓ.prop).mp k).symm)
    let := padicComplex ℓ
    obtain ⟨π,hπ⟩ := s.restrict
    let V := model A e ℓ
    have f := (artin_model A e he (unit ℚ) D).mp hD π hπ _ ℓ hl
    have d := (isFactor_iff v V.ρ _).mp ((factor_iso V.tprod_triv).mp f)
    have r := (H.equivalence ℓ V).mpr ((summand_iff A e ℓ he V).mpr (.refl _))
    have g := (H.full ℓ V r).2 v.toPrime hl' (Prolong.canon v)
    have i : v.inertia ≤ V.ρ.ker := fun _ hx => g.1 _ ((Prolong.canon_inertia v _).mpr hx)
    rw [d, frobPoly_unramified _ _ _ i, FPlace.frob_true]
    exact congrArg reverse (g.2 _ (Prolong.canon_arithmetic v))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
