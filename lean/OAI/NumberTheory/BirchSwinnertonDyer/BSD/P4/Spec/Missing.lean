module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.ComparatorAbelianEuler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Matching puncture corrections

Convert to comparator's Euler factors (X ↦ qX on the reversed
covariant polynomial). Everything here uses z = s − 1.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Abelian Ports Common Polynomial

lemma prime_unique (p : Nat.Primes) (v : FinitePrime ℚ) :
    q v = p.val ↔ v = FPlace.toPrime p := by
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
  rw [show FPlace.equivPrime w = w.toPrime from rfl, Prolong.q_eq]
  exact Subtype.ext_iff.symm.trans FPlace.equivPrime.apply_eq_iff_eq.symm

lemma drop_eq (D : EulerProduct ℚ) (p : Nat.Primes) (z : ℂ) :
    drop D p z = (D.factor (FPlace.toPrime p) (z+1))⁻¹ := by
  have h : ∀ v, q v = p.val → drop D p z = (D.factor v (z+1))⁻¹ := by
    have e : ∃ a, ∀ v, q v = p.val → a = (D.factor v (z+1))⁻¹ := by
      simp [prime_unique]
    exact Classical.epsilon_spec e
  exact h _ ((prime_unique _ _).2 rfl)

lemma drop_ofCovariant (E : Euler (FPlace ℚ)) (p : Nat.Primes) (z : ℂ) :
    drop (ofCovariant E) p z = E.D p z := by
  rw [drop_eq, factor_ofCovariant, add_sub_cancel_right, inv_inv]

lemma gap_ofCovariant (E : Euler (FPlace ℚ)) (S : Finset Nat.Primes) (z : ℂ) :
    gap (ofCovariant E) S z = E.DS S z := by
  exact Finset.prod_congr rfl fun _ _ => drop_ofCovariant _ _ _

lemma restore_ofCovariant (E : Euler (FPlace ℚ)) (Φ : ℂ → ℝ) (S : Finset Nat.Primes) :
    restore (ofCovariant E) Φ S = P5.restore E Φ S := by
  ext z
  rw [restore, P5.restore, gap_ofCovariant]

lemma tateEuler_eq : tateEuler = ofCovariant (GS.Gm ℚ).euler := by
  funext v
  obtain ⟨w, rfl⟩ := FPlace.equivPrime.surjective v
  change 1 - X = ofCovariant _ w.toPrime
  rw [ofCovariant_apply, GS.euler_Gm, Euler.reverse_X_sub_C, sub_comp, one_comp,
    mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, inv_mul_cancel₀, map_one, one_mul]
  exact_mod_cast w.q_pos.ne'

theorem circleEuler_eq {E : Euler Nat.Primes} (he : ∀ p : Nat.Primes,
    (E p).reverse = 1 - C ((ZMod.χ₄ p.val : ℂ) / p.val) * X) :
    circleEuler = ofCovariant E := by
  replace he : ∀ p : FPlace ℚ, (E p).reverse = 1 - C ((ZMod.χ₄ p.q : ℂ) / p.q) * X := he
  funext v
  obtain ⟨p, rfl⟩ := FPlace.equivPrime.surjective v
  have hp : (p.q : ℂ) ≠ 0 := by exact_mod_cast p.q_pos.ne'
  change circleEuler p.toPrime = ofCovariant E p.toPrime
  have hv : q p.toPrime = p.q := p.q_eq.symm
  rw [circleEuler, hv, ofCovariant_apply, he, sub_comp,
    one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
  rw [div_mul_cancel₀ _ hp]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
