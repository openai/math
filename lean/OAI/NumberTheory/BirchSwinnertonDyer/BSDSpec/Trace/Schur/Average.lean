module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EulerTrace

/-!
Passage back to the original decomposition group via finite averaging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian
open BSD.Common
open scoped BigOperators

private lemma power_pos {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n : ℕ, 0 < n → (s.map (· ^ n)).sum = (t.map (· ^ n)).sum) :
    s = t := by
  have e : s + Multiset.replicate t.card 0 = t + Multiset.replicate s.card 0 := by
    apply eq_of_power_sums
    rintro (_|n)
    · simp [add_comm]
    · simpa using h (n+1) (Nat.succ_pos _)
  have c := congrArg (Multiset.count 0) e
  simp [Multiset.count_eq_zero.mpr hs, Multiset.count_eq_zero.mpr ht] at c
  rw [c] at e
  exact add_right_cancel e

variable {G : Type} [Group G] (I J : Subgroup G) [I.Normal] [J.Normal]
  (h : J ≤ I)


private lemma compare_aux (hi : J.relIndex I ≠ 0)
    (U U' : Rho G) (hk : J ≤ U.ρ.ker) (hk' : J ≤ U'.ρ.ker)
    (σ : ℂ →+* ℂ) (g : G)
    (hc : ∀ i ∈ I, σ (U.char (g * i)) = U'.char (g * i)) :
    σ ((fixed I U).char g) = (fixed I U').char g := by
  let Q := I ⧸ J.subgroupOf I
  have : Finite Q := (Nat.card_pos_iff.mp (show 0 < Nat.card Q from Nat.pos_of_ne_zero hi)).2
  let := Fintype.ofFinite Q
  let φ : I →* Q := QuotientGroup.mk' _
  obtain ⟨s,hs⟩ := (show Function.Surjective φ from QuotientGroup.mk'_surjective _)
    |>.hasRightInverse
  have he (V : Rho G) (hv : J ≤ V.ρ.ker) :
      (fixed I V).char g = 𝔼 x, V.char (g * s x) := by
    refine trace_inertia V.ρ I φ ?_ s hs (liftN I g)
    unfold φ
    rw [QuotientGroup.ker_mk']
    exact fun _ h => hv h
  rw [he _ hk, he _ hk', map_expect]
  apply Finset.expect_congr rfl
  intro x _
  exact hc _ (s x).property

include h

theorem compare (hi : J.relIndex I ≠ 0)
    (W W' τ τ' : Rho G) (hk : J ≤ τ.ρ.ker) (hk' : J ≤ τ'.ρ.ker)
    (σ : ℂ →+* ℂ) (hσ : ∀ g, σ (τ.char g) = τ'.char g) (g : G) {q d : ℕ}
    [Finite (G ⧸ τ.ρ.ker)]
    (hs : ∀ j : ℕ, 0 < j → ∀ i ∈ I,
      Weights (q^j) d ((fixed J W).roots (g^j * i)) ∧
      ((fixed J W).roots (g^j * i)).map σ = (fixed J W').roots (g^j * i)) :
    Weights q d ((fixed I (W.tprod τ)).roots g) ∧
    ((fixed I (W.tprod τ)).roots g).map σ = (fixed I (W'.tprod τ')).roots g := by
  rw [(fixed_fixed _ _ _ h).roots_eq, (fixed_fixed I (W'.tprod τ') _ h).roots_eq,
    (fixed_iso I (fixed_tensor J W τ hk)).roots_eq,
    (fixed_iso I (fixed_tensor J W' τ' hk')).roots_eq]
  constructor
  · have hw : Weights q d ((fixed J W).roots g) := by
      simpa using (hs 1 Nat.one_pos 1 I.one_mem).1
    intro z hz
    have hzz := roots_fixed_subset I _ g hz
    rw [Rho.roots_tprod] at hzz
    obtain ⟨x,hx,hzx⟩ := Multiset.mem_bind.mp hzz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hzx
    obtain ⟨hx', k, le, abs⟩ := hw x hx
    refine ⟨hx'.mul (τ.isIntegral_root g hy), k, le, fun a => ?_⟩
    rw [map_mul, norm_mul, τ.norm_map_root g a hy, mul_one, abs]
  · apply power_pos (by simp) (by simp)
    intro n hn
    rw [show ∀ s : Multiset ℂ, (s.map σ).map (· ^ n) =
      (s.map (· ^ n)).map σ by simp]
    rw [← map_multiset_sum, Rho.sum_roots_pow, Rho.sum_roots_pow]
    apply compare_aux I J hi _ _
      (le_trans (le_inf (fixed_ker _ _) hk) (Rho.le_ker_tprod ..))
      (le_trans (le_inf (fixed_ker _ _) hk') (Rho.le_ker_tprod ..))
    intro i hi
    rw [Rho.char_tprod, Rho.char_tprod, map_mul, hσ,
      ← Rho.sum_roots (fixed J W), map_multiset_sum,
      (hs n hn i hi).2, Rho.sum_roots]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
