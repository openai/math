module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.Loop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Compactness steps, using trimmed limits -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

namespace Query

open Filter Topology
variable {R : Arith} {q : Query R}
local notation "f" => UFrame.omega.f

section
variable {p : Passage UFrame.omega (fun _ => R) R}
  {u : ℕ → R.Bundle} {U : R.Bundle}

private theorem cyl {a : Bridge p u U} {t T}
    (h : a.Cut t T)
    {v : ℕ → R.Bundle} {V : R.Bundle} (b : Bridge p v V) :
    (a.tensor b).Cut (fun i => (tRight (v i).gen).sub (t i)) ((tRight V.gen).sub T) := by
  have g := h.tensor b.Cut_top
  simp only [Sb.tensor_top] at g
  exact g

private theorem lower {c : Bridge p u U} {t T} (h : c.Cut t T)
    {z : ℕ → ℝ} {r : ℝ} (hz : Tendsto z f (𝓝 r)) (he : ∀ i, z i ≤ (u i).d (t i)) :
    r ≤ U.d T := by
  by_contra! lt
  obtain ⟨y, ly, yr⟩ := EReal.exists_between_coe_real lt
  rw [EReal.coe_lt_coe_iff] at yr
  obtain ⟨i, l, r⟩ := ((h.eventually_lt ly).and (hz.eventually (lt_mem_nhds yr))).exists
  exact l.not_ge ((EReal.coe_le_coe_iff.mpr r.le).trans (he i))


private theorem error_limit
    {a : Bridge p (fun _ => q.P) q.P} {b : Bridge p (fun _ => q.W) q.W}
    {c : Bridge p u U}
    (x : (a.tensor b).Cut (fun _ => q.X) q.X) {t T}
    (h : (a.tensor c).Cut t T) :
    Tendsto (fun i => q.err (t i)) f (𝓝 (q.err T)) := by
  have x' := (a.GenMor_tAssoc b c).push (cyl x c)
  have h' := (a.GenMor_tAssoc c b).push (cyl h b)
  have h'' := (a.GenMor_aid.tMap (c.GenMor_tBraid b)).push h'
  exact (x'.tendsto_dist h'').div_const _

private theorem cool [Coherent R]
    (p : Passage UFrame.omega (fun _ => R) R)
    (h : Tendsto (fun i => (u i).dAbs 0) f (𝓝 0)) (hr : ∀ i, (u i).rank = 1) :
    ∃ U : R.Bundle, U.Neutral ∧ U.rank = 1 ∧ Nonempty (Bridge p u U) := by
  have ui : UI UFrame.omega u := by
    refine ⟨⟨1, Eventually.of_forall fun i => (hr i).le⟩, fun ε he => ⟨0, ?_⟩, fun ε he => ⟨0, ?_⟩⟩
    · filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
      rw [tiltSup_nil, EReal.coe_le_coe_iff]
      exact (dPlus_le_dAbs ..).trans (le_of_lt hi)
    · filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
      rw [neg_zero, tiltSup_nil, EReal.coe_le_coe_iff, zero_mul, add_zero]
      have k := ((u i).dNeg_le_dAbs 0).trans (le_of_lt hi)
      unfold dNeg at k; linarith
  let b := p.bridge ui
  refine ⟨_, ?_, ?_, ⟨b⟩⟩
  · apply (neutral_iff_dAbs _).mpr
    have plus := b.tendsto_tiltSup_nil (tendsto_const_nhds (x := 0))
    simp only [tiltSup_nil, EReal.tendsto_coe] at plus
    simp only [dAbs, dNeg, zero_mul, sub_zero] at h ⊢
    exact tendsto_nhds_unique (plus.add (plus.sub b.tendsto_deg)) h
  · have r := b.tendsto_rank
    simp only [hr] at r
    exact tendsto_nhds_unique r tendsto_const_nhds

end

private theorem tight {u : ℕ → R.Bundle} {z : ℕ → ℝ} {r : ℝ}
    (hz : Tendsto z atTop (𝓝 r)) {t : ∀ i, (u i).Cut}
    (he : ∀ i, z i ≤ (u i).d (t i)) :
    Tight UFrame.omega u t := by
  obtain ⟨x, hx⟩ := exists_lt r
  exact tight_of_bdd t x (((hz.mono_left UFrame.omega_le_atTop).eventually (lt_mem_nhds hx)).mono
    (fun i hi => (EReal.coe_le_coe_iff.mpr (le_of_lt hi)).trans (he i)))

variable [LimitsAPI] [DiagonalAPI] {Λ} (ec : EC R Λ)
include ec

/-- Passing simultaneously a lower bound on degree and an upper bound on error. -/
theorem frontier_limit {d e : ℝ} {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 d)) (hb : Tendsto b atTop (𝓝 e))
    (h : ∀ i, ∃ Y, a i ≤ q.P.d Y ∧ q.e Y ≤ b i) :
    ∃ Y, d ≤ q.P.d Y ∧ q.e Y ≤ e := by
  choose t ht h' using h
  obtain ⟨_, u, v, x⟩ := q.loop ec
  obtain ⟨Y, g⟩ := u.exists_Cut_of_tight (tight ha ht)
  exact ⟨Y, lower g (ha.mono_left UFrame.omega_le_atTop) ht,
    le_of_tendsto_of_tendsto' (((cyl g v).tendsto_dist x).div_const _)
      (hb.mono_left UFrame.omega_le_atTop) h'⟩

variable {l m r : ℝ}

theorem post_limit (hl : 0 ≤ l)
    {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 m)) (hb : Tendsto b atTop (𝓝 r))
    {u : ℕ → R.Bundle}
    (cooling : Tendsto (fun i => (u i).dAbs 0) atTop (𝓝 0))
    (ranks : ∀ i, (u i).rank = 1)
    (h : ∀ i, ∃ T, q.Fit l (a i) (u i) T ∧ b i ≤ rk T) :
    q.Post l m r := by
  have := ec.full
  obtain ⟨p, vp, vw, x⟩ := q.loop ec
  obtain ⟨U, hu, hr, ⟨c⟩⟩ := cool p (cooling.mono_left UFrame.omega_le_atTop) ranks
  choose t ht nr using h
  have lowerSeq (i) :
      ↑(a i + l * q.err (t i) : ℝ) ≤ (q.P.tensor (u i)).d (t i) := by
    apply le_trans _ (ht i)
    rw [EReal.coe_le_coe_iff, ranks, mul_one]
    exact add_le_add (le_add_of_nonneg_right
      (mul_nonneg (nonneg_rank _) (dPlus_nonneg ..))) le_rfl
  have tightSeq : Tight UFrame.omega (fun i => q.P.tensor (u i)) t :=
    tight ha (fun i => le_trans (EReal.coe_le_coe_iff.mpr
      (le_add_of_nonneg_right (mul_nonneg hl (q.err_nonneg _)))) (lowerSeq i))
  obtain ⟨T, gt⟩ := (vp.tensor c).exists_Cut_of_tight tightSeq
  refine ⟨U, T, hu, hr, ?_, le_of_tendsto_of_tendsto'
    (hb.mono_left UFrame.omega_le_atTop) gt.tendsto_rk nr⟩
  rw [Fit, hr, dPlus_zero hu, mul_one, mul_zero, add_zero]
  exact lower gt ((ha.mono_left UFrame.omega_le_atTop).add
    ((error_limit x gt).const_mul _)) lowerSeq

theorem post_closed (hl : 0 ≤ l)
    {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 m)) (hb : Tendsto b atTop (𝓝 r))
    (h : ∀ i, q.Post l (a i) (b i)) :
    q.Post l m r := by
  have := ec.full
  choose u t n ranks ht using h
  exact post_limit ec hl ha hb
    (by
      have z (i) := (neutral_iff_dAbs _).mp (n i)
      simp only [z]
      exact tendsto_const_nhds)
    ranks (fun i => ⟨t i, ht i⟩)

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
