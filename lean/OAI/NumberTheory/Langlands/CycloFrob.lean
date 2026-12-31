module

public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Frobenius on roots of unity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands


open AbsGal IsLocalRing Multiplicative

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]

/-- Action on roots of unity of order prime to the residue characteristic. -/
lemma AbsGal.apply_root_of_degree {σ : AbsGal K} (d : ℕ)
    (hd : degree K σ = ofAdd (d : ZHat))
    {n : ℕ} (hn : ¬ (resChar K).val ∣ n)
    {ζ : AlgClosure K} (hζ : ζ ^ n = 1) :
    σ ζ = ζ ^ (resCard K ^ d) := by
  have hz : ‖ζ‖ ≤ 1 := by
    by_contra! h
    have := one_lt_pow₀ h (show n ≠ 0 from fun e => hn (e ▸ dvd_zero _))
    rw [← norm_pow, hζ, norm_one] at this
    exact (lt_irrefl _ this)
  let z : integers (AlgClosure K) := ⟨ζ, hz⟩
  have hzn : z ^ n = 1 := Subtype.ext hζ
  have hnn : (n : resField (AlgClosure K)) ≠ 0 := by
    rw [← map_natCast (algebraMap (resField K) (resField (AlgClosure K))), map_ne_zero]
    exact (CharP.cast_eq_zero_iff _ _ _).not.mpr hn
  suffices integers.gal K _ σ z = z ^ (resCard K ^ d) from
    (integers.coe_gal K _ σ z).symm.trans (congrArg Subtype.val this)
  apply IsTeich.ext
  · exact .inr ⟨n, hnn, by rw [← map_pow, hzn, map_one]⟩
  · exact .inr ⟨n, hnn, by rw [pow_right_comm, hzn, one_pow]⟩
  rw [← residueGal_residue, residueGal_eq_frob, hd, ZHat.frob_natCast, map_pow,
    finiteFrob_pow_apply]
  rfl

lemma cyclo_of_degree (h : (resChar K).val ≠ p) {σ : AbsGal K} (d : ℕ)
    (hd : degree K σ = ofAdd (d : ZHat)) :
    (cyclo K p σ).val = (resCard K ^ d : ℕ) := by
  apply cyclo_unique
  intro n ζ hζ
  have hnp : ¬ (resChar K).val ∣ p ^ n := fun e => h <|
    ((Nat.prime_dvd_prime_iff_eq (resChar K).2 Fact.out).mp ((resChar K).2.dvd_of_dvd_pow e))
  rw [AbsGal.apply_root_of_degree d hd hnp hζ, map_natCast, ZMod.val_natCast]
  exact pow_eq_pow_mod _ hζ

lemma cycloQ_of_natDegree (h : (resChar K).val ≠ p) {σ : AbsGal K} (d : ℕ)
    (hd : degree K σ = ofAdd (d : ZHat)) :
    cycloQ K p σ = (resCard K : ℚ_[p]) ^ d := by
  rw [cycloQ_apply, cyclo_of_degree h d hd]
  simp

lemma cycloQ_of_degree (h : (resChar K).val ≠ p) {σ : AbsGal K} (d : ℤ)
    (hd : degree K σ = ofAdd (d : ZHat)) :
    cycloQ K p σ = (resCard K : ℚ_[p]) ^ d := by
  rcases d with n|n
  · simpa using cycloQ_of_natDegree h n (σ := σ) (by simpa using hd)
  · have := cycloQ_of_natDegree h (n+1) (σ := σ⁻¹) (by simp [hd])
    rw [zpow_negSucc, ← this]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, mul_inv_cancel, map_one])

lemma cycloQ_inertia (h : (resChar K).val ≠ p) {σ : AbsGal K} (hσ : σ ∈ inertia K) :
    cycloQ K p σ = 1 := by
  rw [cycloQ_of_degree h 0, zpow_zero]
  rw [(mem_inertia K σ).mp hσ]
  simp

lemma cycloQ_aFrob (h : (resChar K).val ≠ p) :
    cycloQ K p (aFrob K) = (resCard K : ℚ_[p]) := by
  rw [cycloQ_of_degree h 1 (by simp), zpow_one]

lemma cycloQ_gFrob (h : (resChar K).val ≠ p) :
    cycloQ K p (gFrob K) = (resCard K : ℚ_[p])⁻¹ := by
  rw [cycloQ_of_degree h (-1) (by simp), zpow_neg_one]

end OAI.NumberTheory.Langlands
