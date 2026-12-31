module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Relax
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A subsequence trick for one-sided recovery
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal RankMetric

namespace Fam.Model

open Combinatorics.Langlands

variable {D : DivSys} {F : Fam D}

theorem tails {x : F.Generic} {a : ℕ → F.Generic} (l : Tendsto a atTop (𝓝 x)) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      Tendsto (fun n => ⨆ k : ℕ, a (f (k+n))) atTop (𝓝 x) := by
  let ε (n : ℕ) := ((1:ℝ)/2)^n
  have e : Summable ε := summable_geometric_two
  have l' : Tendsto (fun n => gap (a n) x) atTop (𝓝 (gap x x)) :=
    (continuous_gap.tendsto _).comp (l.prodMk_nhds tendsto_const_nhds)
  have this (n : ℕ) : ∃ m ≥ n, gap (a m) x < ε n :=
    ((eventually_ge_atTop n).and (l'.eventually (gt_mem_nhds
      (by rw [gap_self]; exact pow_pos (by norm_num) n)))).exists
  choose f ge h using this
  have t : Tendsto f atTop atTop := tendsto_atTop_mono ge tendsto_id
  refine ⟨f,t,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (tendsto_sum_nat_add ε)
  intro n
  let b (k : ℕ) := a (f (k+n))
  have bnd : x ≤ ⨆ k, b k :=
    le_of_tendsto' (l.comp (t.comp (tendsto_add_atTop_nat n))) (le_iSup b)
  have tb : Tendsto (fun s : Finset ℕ => s.sup b) atTop (𝓝 (⨆ k, b k)) := by
    rw [show (⨆ k, b k) = ⨆ s : Finset ℕ, s.sup b from
      le_antisymm (iSup_le fun k => le_iSup_of_le {k} (by simp))
        (iSup_le fun _ => Finset.sup_le fun k _ => le_iSup b k)]
    exact tendsto_atTop_iSup fun _ _ => Finset.sup_mono
  change dist (⨆ k, b k) x ≤ ∑' k, ε (k+n)
  rw [dist_eq_rdist, rdist, gap_eq_zero.mpr bnd, add_zero]
  have t' : Tendsto (fun s : Finset ℕ => gap (s.sup b) x) atTop (𝓝 (gap (⨆ k, b k) x)) :=
    (continuous_gap.tendsto _).comp (tb.prodMk_nhds tendsto_const_nhds)
  exact le_of_tendsto' t' fun s => calc
    _ ≤ ∑ k ∈ s, gap (b k) x := gap_sup_left ..
    _ ≤ ∑ k ∈ s, ε (k+n) := Finset.sum_le_sum fun k _ => (h _).le
    _ ≤ _ := ((summable_nat_add_iff n).mpr e).sum_le_tsum s (fun _ _ => pow_nonneg (by norm_num) _)

end Fam.Model
end OAI.NumberTheory.Langlands.BlochKato.Section
