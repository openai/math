module

public import OAI.NumberTheory.Langlands.PrimeDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

open Complex Filter Set
open scoped Topology ContDiff

namespace OAI.NumberTheory.Langlands.Explicit

lemma exists_bump {x : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 x) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      f x = 1 ∧ ∀ y, ‖f y‖ ≤ 1 := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  let φ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨(ofReal ∘ φ), ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left ofReal_zero, ?_, ?_, fun y ↦ ?_⟩
  · exact (tsupport_comp_subset ofReal_zero φ).trans (by rwa [φ.tsupport_eq])
  · change (φ x : ℂ) = 1
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le), ofReal_one]
  · simpa [abs_of_nonneg φ.nonneg] using (φ.le_one (x := y))

lemma nhds_primeTime (m : Nat.Primes × ℕ+) :
    {x | ∀ n, primeTime n = x → n = m} ∈ 𝓝 (primeTime m) := by
  let a := primeTime m + 1
  let s := (primeTime '' {n | primeTime n ≤ a}) \ {primeTime m}
  have hs : IsClosed s := (((finite_primeTime_le a).image primeTime).sdiff).isClosed
  have h : primeTime m ∈ sᶜ := fun he ↦ he.2 rfl
  filter_upwards [hs.isOpen_compl.mem_nhds h, gt_mem_nhds (show primeTime m < a by simp [a])]
  rintro x hx hxa n rfl
  apply primeTime_injective
  by_contra hn
  exact hx ⟨⟨n, hxa.le, rfl⟩, hn⟩

lemma exists_prime_bump (m : Nat.Primes × ℕ+) {s : Set ℝ} (hs : s ∈ 𝓝 (primeTime m)) :
    ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ s ∧
      f (primeTime m) = 1 ∧ (∀ y, ‖f y‖ ≤ 1) ∧ ∀ n ≠ m, f (primeTime n) = 0 := by
  obtain ⟨f,hf,hc,ht,he,hh⟩ := exists_bump (inter_mem hs (nhds_primeTime m))
  exact ⟨f,hf,hc,ht.trans inter_subset_left,he,hh, fun n hn ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn ((ht h).2 n rfl))⟩

end OAI.NumberTheory.Langlands.Explicit
