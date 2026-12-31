module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSections
import OAI.NumberTheory.Langlands.LMS.Sections.Good.SectionNorm
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.RankedGrade

/-!
# Spelling out arithmetic evaluations after completion

Compare P1 `calculus:clipping`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet

open Geometry.Langlands

open MeasureTheory Set Filter Topology
open scoped Ac
open Arith Place

private lemma nested {X : Type*} [Lattice X] [Ranked X] [BT X] (o x : X)
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    chop o (chop o x u) t = chop o x (min t u) := by
  rcases le_total t u with h | h
  · rw [min_eq_left h]
    exact grCut_grCut (shift_mono_right o (neg_le_neg h))
      (shift_mono_right o (neg_le_self ht)) (shift_mono_right o h) x
  · rw [min_eq_right h]
    exact chop_eq_self ((shift_mono_right o (neg_le_neg h)).trans (le_chop ..))
      ((chop_le _ _ hu).trans (shift_mono_right o h))

variable {R : Arith} [LMS.CompletionTheory.{0}] [LMS.RevalueAPI.{0}]
    [LMS.HaveSections.{0,0}] {v : R.Place} {A : Row R.B}

public theorem sections_dictionary [Complete R] (x : v.system A) :
    ∃ c : ℝ → v.Lat A.bdl,
    let Y (e : v.Eval) (t : ℝ) := e.pt (c t)
    let r := v.sections.rep x
    (∀ t, (c t).pt = chop 0 x t) ∧
    (∀ᵐ e ∂v.law,
      (∀ t ≥ 0, Y e t = chop 0 (r e) t) ∧ Tendsto (Y e) atTop (𝓝 (r e))) ∧
    (∀ e, ∀ t ≥ 0, ∀ u ≥ 0,
      dist (Y e (min t u)) (Y e u) ^ 2 =
        ∫ s, max (|s| - t) 0 ^ 2 ∂(displacement 0 (Y e u))) ∧
    (v.sections.Good x ↔
      ∀ ε : ℝ, 0 < ε → ∃ b, ∀ t ≥ b, ∀ u ≥ b, ∀ e, dist (Y e t) (Y e u) ≤ ε) ∧
    (v.sections.Good x →
      (∀ e t, Y e t = chop 0 (r e) t) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ e, dist (Y e t) (r e) < ε) := by
  choose c hc using fun t => (exists_pt_iff _).mpr (isScalarBound_chop 0 x t)
  refine ⟨c, ?_⟩
  intro Y r
  have Ypt e t : Y e t = v.sections.rep (chop 0 x t) e := by rw [← hc]; exact ((c t).rep_pt _).symm
  have g t : v.sections.Good (chop 0 x t) := hc t ▸ (c t).good_pt
  have src := v.sections.good_zero A
  have chopY e {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
      chop 0 (Y e u) t = Y e (min t u) := by
    rw [Ypt, Ypt, ← nested _ _ ht hu, src.rep_chop (g u), v.sections.rep_zero_exact]
  have ae : ∀ᵐ e ∂v.law,
      (∀ t ≥ 0, Y e t = chop 0 (r e) t) ∧ Tendsto (Y e) atTop (𝓝 (r e)) := by
    filter_upwards [ae_all_iff.mpr fun n : ℕ => v.sections.rep_chop 0 x n] with e he
    have C (t : ℝ) (ht : 0 ≤ t) : Y e t = chop 0 (r e) t := by
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have h := chopY e ht (ht.trans hn)
      rw [Ypt, he, v.sections.rep_zero_exact, nested _ _ ht (ht.trans hn), min_eq_left hn] at h
      exact h.symm
    refine ⟨C, (tendsto_chop 0 (r e)).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht using (C t ht).symm
  have unif (hx : v.sections.Good x) ε (hε : 0 < ε) :
      ∀ᶠ t in atTop, ∀ e, dist (Y e t) (r e) < ε := by
    simp_rw [Ypt]
    exact hx.uniform_chop hε
  refine ⟨hc, ae, ?_, ⟨?_, ?_⟩, fun hx => ⟨?_, unif hx⟩⟩
  · intro e t ht u hu
    rw [integral_tail_displacement _ _ ht, ← chopY _ ht hu, dist_chop_self _ _ ht]
  · intro hx ε hε
    obtain ⟨b, hb⟩ := eventually_atTop.mp (unif hx _ (half_pos hε))
    exact ⟨b, fun _ ht _ hu e =>
      (dist_triangle_right ..).trans
        ((add_le_add (hb _ ht e).le (hb _ hu e).le).trans (add_halves ε).le)⟩
  · refine fun h => v.sections.complete x fun ε hε => ?_
    obtain ⟨b, hb⟩ := h ε hε
    refine ⟨_, g b, ?_⟩
    filter_upwards [ae] with e he
    rw [← Ypt]
    refine le_of_tendsto (he.2.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop b] with t ht using hb _ ht _ le_rfl e
  · intro e t
    rw [Ypt, src.rep_chop hx, v.sections.rep_zero_exact]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Alphabet
