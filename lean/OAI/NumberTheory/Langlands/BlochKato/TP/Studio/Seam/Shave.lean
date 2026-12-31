module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamCompact
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamLip
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamMass
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shaving seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Seam

variable {p q : Seam G} {δ : ℝ}

/-- An approximation to the positive part, with gap where active. -/
structure Shaved (δ : ℝ) (p q : Seam G) : Prop where
  pos : 0 < δ
  nonneg : 0 ≤ q
  compact : HasCompactSupport q
  gap : ∀ z, q z ≠ 0 → q z + δ ≤ p z
  near : ∀ z, p z ≤ q z + 2*δ
  level : ∀ {K}, p.Level K → q.Level K

theorem Shaved.le (h : Shaved δ p q) (hp : 0 ≤ p) : q ≤ p := by
  intro z
  by_cases hz : q z = 0
  · rw [hz]; exact hp z
  · exact (le_add_of_nonneg_right h.pos.le).trans (h.gap z hz)

theorem small_outside (p : Seam G) (hδ : 0 < δ) :
    ∃ T, ∀ z, T ≤ |z.1.toAdd| → |p z| ≤ δ := by
  obtain ⟨T, hT⟩ := (Filter.Tendsto.eventually
    (show Filter.Tendsto (fun x => exp (-x) * p.weight 0) Filter.atTop (nhds 0) by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (p.weight 0))
    (eventually_lt_nhds hδ)).exists
  refine ⟨T, fun z hz => (p.bound_apply z 0).trans (le_trans ?_ hT.le)⟩
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by dsimp [cone]; linarith [abs_nonneg z.1.toAdd]))
    (p.weight_nonneg _)

open Multiplicative Real

theorem shaved [IsTopologicalGroup G] [CompactSpace G] (p : Seam G) (hδ : 0 < δ) :
    ∃ q, Shaved δ p q := by
  let f (x : ℝ) := smoothTransition ((x-δ)/δ) * (x-δ)
  have hf : ContDiff ℝ ∞ f :=
    (smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop)
  have hz (x : ℝ) (h : x ≤ δ) : f x = 0 := by
    dsimp [f]
    rw [smoothTransition.zero_of_nonpos ((div_le_iff₀ hδ).mpr (by linarith)), zero_mul]
  have hn (x : ℝ) : 0 ≤ f x := by
    rcases le_total x δ with h | h
    · exact (hz x h).ge
    · exact mul_nonneg (smoothTransition.nonneg _) (sub_nonneg.mpr h)
  have gap (x : ℝ) (hx : f x ≠ 0) : f x + δ ≤ x :=
    (add_le_add_left
      (mul_le_of_le_one_left (sub_nonneg.mpr
        (le_of_not_gt fun h => hx (hz x h.le))) (smoothTransition.le_one _)) _).trans
      (sub_add_cancel x δ).le
  have near (x : ℝ) : x ≤ f x + 2*δ := by
    rcases le_total x (2*δ) with h | h
    · exact h.trans (le_add_of_nonneg_left (hn x))
    · dsimp [f]
      rw [smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith)), one_mul]
      linarith
  have fac {K} (h : p.Level K) : Factors (fun z => f (p z)) K :=
    fun s g k hk => congrArg f (h s g k hk)
  obtain ⟨T, hT⟩ := p.small_outside hδ
  have box z (h : f (p z) ≠ 0) : |z.1.toAdd| ≤ T :=
    le_of_not_gt fun hh => h (hz _ ((le_abs_self _).trans (hT z hh.le)))
  obtain ⟨K, hK⟩ := p.exists_level
  have hc (g : G) : HasCompactSupport (fun t => f (p (ofAdd t, g))) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun t h => abs_le.mp (box (ofAdd t, g) h)) isClosed_Icc)
  let q := ofCompact _ (fac hK) (fun g => hf.comp (p.smooth g)) hc
  exact ⟨q, hδ, fun z => hn (p z), (show q.InBox T from box).compact,
    fun z => gap (p z), fun z => near (p z), fac⟩

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
