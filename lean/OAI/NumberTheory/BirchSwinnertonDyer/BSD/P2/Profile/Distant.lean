module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PrimeAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Displacement.Horizon

/-!
# Mixed differences at infinity

The mixed energy under distant translation is given up to vanishing
error by the two masses minus prime bands. Includes both the
full-prime-power and first-two-powers versions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile

open Filter Topology

lemma cross_U (p q : Profile) (z : TimeAxis) :
    (p.U z).cross (q.U z) = p.cross q := by
  exact Displacement.cross_U p q z

variable {F : Level} {p q : Profile}
  {primes : Set Nat.Primes} {J : Set ℕ+}

/-- Pairing minus spectral energy (mixed terms), on distant translates.
Take d = 0 if keeping all positive exponents; d = 1/3 if keeping 1 and 2. -/
lemma isBigO_primePair_sub_cross (hpF : p.AtLevel F) (hp : p.Compact) (hpB : p.BV)
    (hqF : q.AtLevel F) (hq : q.Compact) (hqB : q.BV)
    (h : primesᶜ.Finite) {d : ℝ} (hd : 0 ≤ d) (hJ : ∀ j ∉ J, 1 ≤ d * (j : ℕ)) :
    (fun t ↦ primePair F primes J p (q.U ⟨t,1⟩) - p.cross (q.U ⟨t,1⟩))
      =O[cocompact ℝ] (fun t ↦ Real.exp ((d-1/2)*|t|)) := by
  exact Displacement.decay h hd hJ hpF hp hpB hqF hq hqB

lemma Phase.tendsto_primePair_sub_cross (hp : p.Phase F) (hq : q.Phase F)
    (h : primesᶜ.Finite) (hJ : {1,2} ⊆ J) :
    Tendsto (fun t ↦ primePair F primes J p (q.U ⟨t,1⟩) - p.cross (q.U ⟨t,1⟩))
      (cocompact ℝ) (𝓝 0) := by
  have hJ' (j) (hj : j ∉ J) : 1 ≤ (1/3:ℝ) * (j : ℕ) := by
    have hj1 : j.val ≠ 1 := fun h ↦ hj (hJ (Or.inl (Subtype.ext h)))
    have hj2 : j.val ≠ 2 := fun h ↦ hj (hJ (Or.inr (Subtype.ext h)))
    have h3 : 3 ≤ j.val := by have := j.pos; omega
    linarith [show (3:ℝ) ≤ (j : ℕ) by exact_mod_cast h3]
  apply (isBigO_primePair_sub_cross hp.level hp.compact hp.bv hq.level hq.compact hq.bv
    h (by norm_num) hJ').trans_tendsto
  have ht : Tendsto (fun t : ℝ ↦ |t|) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  exact Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (by norm_num : (1/3:ℝ) - 1/2 < 0))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile
