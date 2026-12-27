module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Pair

/-!
# Orders, values and limits of Euler quotients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common
open scoped Topology ComplexOrder


variable {ι : Type*} [Fintype ι]

variable (E : ι → EC ℚ) (n : ι → ℤ)

private lemma term_factor (A : EC ℚ) :
    ∃ f, AnalyticAt ℂ f 1 ∧ f 1 = A.leadingCoeff ∧
      A.entireL =ᶠ[𝓝 1] fun s => (s - 1)^A.analyticRank * f s := by

  obtain ⟨f,hf,-,he⟩ := (A.entireL_differentiable.analyticAt 1).analyticOrderAt_eq_natCast.mp
    A.analyticOrderAt_one
  simp only [smul_eq_mul] at he
  refine ⟨f,hf,?_,he⟩
  have hg : AnalyticAt ℂ (fun z => f (z + 1)) 0 :=
    AnalyticAt.comp (f := (·+1)) (by simpa) (analyticAt_id.fun_add analyticAt_const)
  change A.entireL =ᶠ[𝓝 1] fun z => (z-1)^A.analyticRank * f z at he
  have he' := he.comp_tendsto (show Tendsto (· + (1:ℂ)) (𝓝 0) (𝓝 1) by
    simpa using (tendsto_id (x := 𝓝 (0:ℂ))).add_const 1)
  simp only [Function.comp_def, add_sub_cancel_right] at he'
  simpa [iteratedDeriv_comp_add_const, EC.leadingCoeff] using
    (HasLead.iteratedDeriv_lead hg he').symm

lemma lead_factor :
    ∃ f, AnalyticAt ℂ f 1 ∧ f 1 = lead E n ∧
      ∀ᶠ s in 𝓝[≠] 1, ∏ i, (E i).entireL s ^ n i = (s - 1)^(an E n) * f s := by
  choose f hf hc he using fun i => term_factor (E i)
  refine ⟨fun s => ∏ i, f i s ^ n i, ?_, by simp [hc,lead], ?_⟩
  · exact Finset.analyticAt_fun_prod _ fun i _ =>
      (hf i).fun_zpow (by rw [hc]; exact (E i).leadingCoeff_ne)
  filter_upwards [eventually_mem_nhdsWithin,
    ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)] with s hs he

  have hsum (m : ι → ℤ) (S : Finset ι) :
      (s-1)^(∑ i ∈ S, m i) = ∏ i ∈ S, (s-1)^(m i) := by
    classical
    induction S using Finset.induction with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
        zpow_add₀ (sub_ne_zero.mpr hs), ih]
  rw [an, hsum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [he, mul_zpow, zpow_mul, zpow_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
