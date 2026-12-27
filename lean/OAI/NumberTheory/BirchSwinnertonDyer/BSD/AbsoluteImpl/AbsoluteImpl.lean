module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm
public import Mathlib.Analysis.AbsoluteValue.Equivalence

/-!
# Recovering a prime from a nonarchimedean absolute value
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace AbsoluteImpl

open IsDedekindDomain NumberField

variable {K : Type} [Field K]
    (a : AbsoluteValue K ℝ) (ha : IsNonarchimedean a)

include ha in
lemma abs_le_one (x : 𝓞 K) : a (x : K) ≤ 1 :=
  letI := a.toNormedField
  have : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm ha
  norm_le_one_of_integral_int x.property

/-- The center on the ring of integers. -/
def center : Ideal (𝓞 K) where
  carrier := {x | a (x : K) < 1}
  zero_mem' := by change a 0 < 1; simp
  add_mem' hx hy := (ha _ _).trans_lt (max_lt hx hy)
  smul_mem' x y hy := by
    change a ((x : K) * y) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (a.nonneg _) (abs_le_one a ha x)).trans_lt hy

lemma mem_center (x : 𝓞 K) : x ∈ center a ha ↔ a (x : K) < 1 := Iff.rfl

instance : (center a ha).IsPrime where
  ne_top' := by
    rw [Ne, Ideal.eq_top_iff_one, mem_center]
    change ¬ a 1 < 1
    simp
  mem_or_mem' {x y} h := by
    contrapose! h
    change ¬ a ((x : K) * y) < 1
    rw [not_lt, map_mul]
    exact one_le_mul_of_one_le_of_one_le (not_lt.mp h.1) (not_lt.mp h.2)


variable [NumberField K]

lemma le_one_iff (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal = center a ha) (x : K) :
    a x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  have H (y : K) (hy : v.valuation K y ≤ 1) :
      a y ≤ 1 ∧ (a y < 1 ↔ v.valuation K y < 1) := by
    obtain ⟨n,⟨d,hd⟩,e⟩ := v.exists_primeCompl_mul_eq_of_integer y hy
    change d ∉ v.asIdeal at hd
    dsimp only at e
    have hdv := v.valuation_eq_one_iff_notMem (K := K) |>.mpr hd
    rw [hv, mem_center, not_lt] at hd
    have hda : a (algebraMap _ K d) = 1 :=
      le_antisymm (abs_le_one a ha _) hd
    have ey := congrArg a e
    have ey' := congrArg (v.valuation K) e
    rw [map_mul, hda, mul_one] at ey
    rw [map_mul, hdv, mul_one] at ey'
    rw [ey, ey', v.valuation_lt_one_iff_mem, hv]
    exact ⟨abs_le_one a ha _, Iff.rfl⟩
  refine ⟨fun hx => ?_,fun h => (H _ h).1⟩
  by_contra! hvx
  have hxi : v.valuation K x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvx
  have hai := (H _ hxi.le).2.mpr hxi
  have hx0 : x ≠ 0 := by rintro rfl; simp at hvx
  rw [map_inv₀, inv_lt_one₀ (a.pos hx0)] at hai
  exact hai.not_ge hx

include ha in
lemma exists_abs [Places K] (p : Nat.Primes) (hp : a (p.val : K) = (p.val : ℝ)⁻¹) :
    ∃ v : FPlace K, v.abs = a := by
  have hp1 : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have ht := inv_lt_one_of_one_lt₀ hp1
  have hmem : (p.val : 𝓞 K) ∈ center a ha := by
    rw [mem_center]
    simpa [hp] using ht
  have hne : center a ha ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr p.property.ne_zero) hmem
  obtain ⟨v,hv⟩ := (FPlace.equivPrime (K := K)).surjective ⟨center a ha,inferInstance,hne⟩
  have he : v.asIdeal = center a ha := congrArg HeightOneSpectrum.asIdeal hv
  have hvp : v.p.val = p.val :=
    (Nat.prime_dvd_prime_iff_eq v.p.property p.property).mp
      ((v.natCast_mem _).mp (he.symm ▸ hmem))
  have heq : a.IsEquiv v.abs := by
    intro x y
    by_cases hy : y = 0
    · simp [hy]
    rw [← div_le_one (a.pos hy), ← div_le_one (v.abs.pos hy),
      ← map_div₀, ← map_div₀, le_one_iff a ha v.toPrime he,
      v.abs_apply, v.norm_le_one_iff]
  obtain ⟨c,-,hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  have hvp' : v.abs (p.val : K) = (p.val : ℝ)⁻¹ := by
    rw [← hvp, v.abs_apply, map_natCast, ← map_natCast (algebraMap ℚ_[v.p] v.Completion),
      norm_algebraMap', Padic.norm_p]
  have hc1 : c = 1 := (Real.strictAnti_rpow_of_base_lt_one (by positivity) ht).injective (by
    simpa [hp,hvp'] using congrFun hc (p.val : K))
  subst c
  exact ⟨v,DFunLike.ext _ _ fun x => by simpa using (congrFun hc x).symm⟩

end AbsoluteImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
