module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

def T₀ : ℝ := 10 ^ 100

/-- Nominal width. The reference object in our ambient realization has this width. -/
def b₀ : ℝ := T₀ / 2 - 100

theorem T₀_large : 10000 ≤ T₀ := by
  calc
    (10000 : ℝ) = 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 100 := pow_le_pow_right₀ (by norm_num) (by decide)

theorem b₀_large : 1000 ≤ b₀ := by unfold b₀; linarith [T₀_large]

theorem T₀_pos : 0 < T₀ := lt_of_lt_of_le (by norm_num) T₀_large
theorem b₀_pos : 0 < b₀ := lt_of_lt_of_le (by norm_num) b₀_large

/-- Puncture set contains all primes with logarithm ≤ h. -/
def Spaced (h : ℝ) (S : Set Nat.Primes) : Prop :=
  ∀ p ∉ S, h < Real.log (p.val : ℝ)

def Guarded (S : Set Nat.Primes) : Prop := Spaced (T₀ ^ 2) S


variable {S S' : Set Nat.Primes} {h h' : ℝ}

theorem Spaced.subset (hc : Spaced h S) (hS : S ⊆ S') : Spaced h S' :=
  fun p hp => hc p fun hp' => hp (hS hp')

theorem Spaced.mono (hc : Spaced h S) (hh : h' ≤ h) : Spaced h' S :=
  fun p hp => hh.trans_lt (hc p hp)

theorem Spaced.mem (hc : Spaced h S) {p} (hp : Real.log ((p : Nat.Primes).val : ℝ) ≤ h) :
    p ∈ S :=
  by_contradiction fun he => hp.not_gt (hc p he)

theorem Spaced.univ : Spaced h Set.univ := fun _ h => (h trivial).elim

theorem Guarded.spaced (hc : Guarded S) : Spaced (T₀ ^ 2) S := hc

theorem Guarded.subset (hc : Guarded S) (hS : S ⊆ S') : Guarded S' :=
  hc.spaced.subset hS

theorem Guarded.univ : Guarded Set.univ := Spaced.univ

open Filter


theorem tendsto_log_primes :
    Tendsto (fun p : Nat.Primes => Real.log (p.val : ℝ)) cofinite atTop := by
  have h : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h)

theorem eventually_outside_finset {ι : Type*} {P : ι → Prop} (he : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ S : Finset ι in atTop, ∀ i ∉ S, P i := by
  classical
  let h := eventually_cofinite.mp he
  exact (eventually_ge_atTop h.toFinset).mono fun S hS i hi =>
    by_contradiction fun hi' => hi <| hS (h.mem_toFinset.mpr hi')

theorem eventually_spaced (h : ℝ) : ∀ᶠ S : Finset Nat.Primes in atTop, Spaced h S :=
  eventually_outside_finset (tendsto_log_primes.eventually (eventually_gt_atTop h))

theorem eventually_guarded : ∀ᶠ S : Finset Nat.Primes in atTop, Guarded S :=
  eventually_spaced _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
