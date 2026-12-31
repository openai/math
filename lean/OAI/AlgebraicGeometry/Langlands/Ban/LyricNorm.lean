module

import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic
public import OAI.AlgebraicGeometry.Langlands.Ban

/-! # Log norms on a completed perfection -/

@[expose] public section

noncomputable section
open Filter Topology Set

namespace OAI.AlgebraicGeometry.Langlands.Ban

open Berk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable (x : Berk A)

theorem lyric_nonzero (f : Ban K A)
    (h : ¬ Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 0)) :
    (∃ a, Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 a)) ∧
    HarmAt x (fun z => Real.log ‖eval z f‖) := by
  obtain ⟨r,hr,hf⟩ : ∃ r, 0 < r ∧ ¬ ∀ᶠ z in x.cn K, ‖eval z f‖ < r := by
    by_contra! hh
    exact h (tendsto_order.mpr ⟨fun _ he => .of_forall fun _ => he.trans_le (norm_nonneg _),hh⟩)
  obtain ⟨n,a,g,hg⟩ := approx f (r/4) (by positivity)
  let t := ((ringExpChar K ^ n : ℕ) : ℝ)⁻¹
  have ht' : 0 < ringExpChar K ^ n := by unfold ringExpChar; positivity
  have ht : 0 < t := inv_pos.mpr (by exact_mod_cast ht')
  have eq (z : A →ₐ[K] K) : ‖z a‖ ^ t = ‖g z‖ := by
    rw [← (hg z).1,norm_pow]
    exact Real.pow_rpow_inv_natCast (norm_nonneg _) ht'.ne'
  have lim : Tendsto (fun z => ‖g z‖) (x.cn K) (𝓝 (x a ^ t)) := by
    simp_rw [← eq]
    exact (tendsto_eval_cn a).rpow_const (.inr ht.le)
  have high : r/4 < x a ^ t := by
    by_contra! le
    apply hf
    filter_upwards [lim.eventually (gt_mem_nhds (show _ < r/2 by linarith))] with z hz
    linarith [(hg z).2,norm_sub_norm_le (eval z f) (g z), dist_eq_norm (eval z f) (g z)]
  have ha : 0 < x a := by
    refine (apply_nonneg x a).lt_of_ne ?_
    intro he
    rw [← he,Real.zero_rpow ht.ne'] at high
    linarith
  have same : ∀ᶠ z in x.cn K, ‖g z‖ = ‖eval z f‖ := by
    filter_upwards [lim.eventually (lt_mem_nhds high)] with z hz
    have lt : ‖eval z f + -g z‖ < ‖-g z‖ := by
      rw [norm_neg, ← sub_eq_add_neg, ← dist_eq_norm]
      exact (hg z).2.trans_lt hz
    simpa using (IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (lt.trans_le (le_max_right ..))).symm
  refine ⟨⟨_,lim.congr' same⟩, ((HarmAt.log a ha).const_mul t).congr ?_⟩
  filter_upwards [same, (tendsto_eval_cn (K := K) a).eventually (lt_mem_nhds ha)] with z hz hz'
  rw [← hz, ← eq, Real.log_rpow hz']

theorem lyric_limit (f : Ban K A) :
    ∃ a, Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 a) := by
  by_cases h : Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 0)
  · exact ⟨_,h⟩
  · exact (lyric_nonzero x f h).1

variable (K) in
/-- Ideal of elements vanishing (in the limit) at x. -/
def lyricIdeal : Ideal (Ban K A) where
  carrier := {f | Tendsto (fun z => eval z f) (x.cn K) (𝓝 0)}
  zero_mem' := by simp [tendsto_const_nhds]
  add_mem' := by
    intro f g hf hg
    simp only [mem_ofPred_eq, map_add] at *
    simpa using hf.add hg
  smul_mem' := by
    intro f g hg
    simp only [mem_ofPred_eq, smul_eq_mul,map_mul] at *
    rw [tendsto_zero_iff_norm_tendsto_zero] at *
    obtain ⟨_,hf⟩ := lyric_limit x f
    simpa [norm_mul] using hf.mul hg

theorem mem_lyricIdeal (f : Ban K A) : f ∈ lyricIdeal K x ↔
    Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero

variable [IsAlgClosed K]

variable (K) in
theorem lyric_cn : (x.cn K).NeBot := by
  refine comap_neBot_iff.mpr fun s hs => ?_
  obtain ⟨_,⟨y,rfl⟩,hy⟩ :=
    ((mem_closure_iff_frequently.mp (denseRange_pt (K := K) x)).and_eventually
      (eventually_mem_set.mpr hs)).exists
  exact ⟨y,hy⟩

attribute [local instance] lyric_cn

variable (K) in
theorem lyricIdeal_prop : lyricIdeal K x ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, mem_lyricIdeal]
  simp [tendsto_const_nhds_iff]

variable {x}

theorem lyric_pos {f : Ban K A} (hf : f ∉ lyricIdeal K x) :
    ∃ a > 0, Tendsto (fun z => ‖eval z f‖) (x.cn K) (𝓝 a) := by
  obtain ⟨a,h⟩ := lyric_limit x f
  exact ⟨_,(ge_of_tendsto h (.of_forall fun _ => norm_nonneg _)).lt_of_ne
    (by rintro rfl; exact hf ((mem_lyricIdeal _ _).mpr h)),h⟩

theorem lyric_harm {f : Ban K A} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ z in x.cn K, c ≤ ‖eval z f‖) :
    HarmAt x (fun z => Real.log ‖eval z f‖) :=
  (lyric_nonzero x f fun h => (ge_of_tendsto h hf).not_gt hc).2

theorem lyric_continuous {f : (A →ₐ[K] K) → ℝ}
    (h : ∀ y : Berk A, ∃ a, Tendsto f (y.cn K) (𝓝 a)) :
    ∃ g : Berk A → ℝ, Continuous g ∧ ∀ z, g (Berk.pt z) = f z := by
  choose g hg using h
  refine ⟨g, continuous_iff_continuousAt.mpr fun y => tendsto_order.mpr ⟨?_,?_⟩,?_⟩
  · intro b hb
    obtain ⟨_,hc,hd⟩ := exists_between hb
    filter_upwards [eventually_cn ((hg y).eventually (le_mem_nhds hd))] with x hx
    exact hc.trans_le (ge_of_tendsto (hg x) hx)
  · intro b hb
    obtain ⟨_,hc,hd⟩ := exists_between hb
    filter_upwards [eventually_cn ((hg y).eventually (ge_mem_nhds hc))] with x hx
    exact lt_of_le_of_lt (le_of_tendsto (hg x) hx) hd
  · intro z
    have t := hg (pt z)
    rw [cn_pt] at t
    exact tendsto_nhds_unique (t.mono_left (pure_le_nhds z)) (tendsto_pure_nhds _ _)

end OAI.AlgebraicGeometry.Langlands.Ban
