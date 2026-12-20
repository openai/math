module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Basic
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good

/-!
# Static properties from the dynamics

In this file we derive the properties at zero shift (including the first-variation
bound from grading by lanes) without using comparisons.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {O : Orchard v}

namespace Shift

variable {S : O.Shift}

namespace Terms

variable (h : S.Terms)
include h

lemma zero_mem : 0 ∈ S.dom := by
  refine ⟨le_rfl, ?_⟩
  simpa using h.radius_pos.le

lemma small_mem {D : Form v} (hD : 0 ≤ D) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, s • D ∈ S.dom := by
  have hm : Tendsto (fun s : ℝ => s * D.dot 1) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using h0.mul_const (D.dot 1)
  filter_upwards [self_mem_nhdsWithin, hm.eventually (gt_mem_nhds h.radius_pos)] with s hs hm
  refine ⟨smul_nonneg (show 0 < s from hs).le hD, ?_⟩
  simpa using hm.le

lemma quotient {i : O.Stage} {U : O.Term} (hU : O.Fresh i U) {D : Form v} (hD : 0 ≤ D) :
    Tendsto (fun s => (S.r (s • D) i U - O.r i U) / s) (𝓝[>] 0)
      (𝓝 (D.dot (O.d i U))) := by
  have hc : Tendsto (fun _ : ℝ => D) (𝓝[>] 0) (𝓝[Set.Ici 0] D) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall (fun _ => hD)⟩
  exact ((h.expansion hU hD).comp (tendsto_id.prodMk hc) : _)
end Terms

private lemma sq_eq_smul (p : Probe v) {s : ℝ} (hs : 0 ≤ s) :
    (Real.sqrt s • p).sq = s • p.sq := by
  change Form.sq v p.idx (Real.sqrt s • p.vec) = _
  simp [-Form.xy_self, Form.sq, Probe.sq, map_smul, smul_smul, Real.mul_self_sqrt hs]

namespace Lanes

variable (h : S.Lanes)
include h

lemma update_smul {X : Form v} (p : Probe v) {s : ℝ} (hs : 0 ≤ s) (hx : X ∈ S.dom)
    (hy : X + s • p.sq ∈ S.dom) (a : O.Lane) :
    S.w (X + s • p.sq) a = S.w X a * (1 + s * p.sq.dot (S.g X a)) := by
  rw [← sq_eq_smul p hs] at hy ⊢
  rw [h.update _ hx hy, sq_eq_smul p hs]
  simp

lemma w_smul (hT : S.Terms) (p : Probe v) {s : ℝ} (hs : 0 ≤ s)
    (hy : s • p.sq ∈ S.dom) (a : O.Lane) :
    S.w (s • p.sq) a = O.w a * (1 + s * p.sq.dot (O.g a)) := by
  simpa only [zero_add, h.w_zero, h.g_zero] using
    h.update_smul p hs hT.zero_mem (by simpa) a

end Lanes

private lemma probes_eq {X Y : Form v} (h : ∀ p : Probe v, p.sq.dot X = p.sq.dot Y) : X = Y :=
  Form.ext_ev fun b v => by simpa only [Probe.mk_sq, Form.sq_dot] using h ⟨b, v⟩

private lemma probes_le {X Y : Form v} (h : ∀ p : Probe v, p.sq.dot X ≤ p.sq.dot Y) : X ≤ Y :=
  sub_nonneg.mp (Form.nonneg_iff_ev.mpr fun b v => by
    rw [← Form.sq_dot, map_sub]
    exact sub_nonneg.mpr (h ⟨b, v⟩))

section

variable (hO : O.Setup) (h : S.Terms) (hg : S.Lanes)
include h hg

private lemma ranks0 : O.Ranks O.r O.w := by
  simpa only [h.r_zero, hg.w_zero] using h.ranks h.zero_mem

include hO

private lemma d_bot (i : O.Stage) : O.d i ⊥ = 0 := by
  apply probes_eq
  intro p
  refine tendsto_nhds_unique_of_eventuallyEq (h.quotient (hO.fresh_bot i) p.sq_nonneg)
    tendsto_const_nhds ?_
  filter_upwards [h.small_mem p.sq_nonneg] with s hs
  simp [(h.ranks hs).r_bot, (ranks0 h hg).r_bot]

private lemma d_stable {i j : O.Stage} (hij : i ≤ j) {U : O.Term} (hU : O.Fresh i U) :
    O.d j U = O.d i U := by
  apply probes_eq
  intro p
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.quotient (hO.fresh_mono hij hU) p.sq_nonneg) (h.quotient hU p.sq_nonneg) ?_
  filter_upwards [h.small_mem p.sq_nonneg] with s hs
  rw [(h.ranks hs).r_stable hij hU, (ranks0 h hg).r_stable hij hU]

private lemma d_val {i : O.Stage} {U V : O.Term} (hU : O.Fresh i U) (hV : O.Fresh i V) :
    O.d i (U ⊓ V) + O.d i (U ⊔ V) = O.d i U + O.d i V := by
  apply probes_eq
  intro p
  have hp := p.sq_nonneg
  rw [map_add, map_add]
  refine tendsto_nhds_unique_of_eventuallyEq
    ((h.quotient (hO.fresh_inf hU hV) hp).add (h.quotient (hO.fresh_sup hU hV) hp))
    ((h.quotient hU hp).add (h.quotient hV hp)) ?_
  filter_upwards [h.small_mem hp] with s hs
  rw [← add_div, ← add_div]
  exact congrArg (· / s) (by
    linarith only [(h.ranks hs).r_val i U V, (ranks0 h hg).r_val i U V])

private lemma d_piece (i : O.Stage) (a : O.Lane) :
    O.d i (O.piece {a}) = O.w a • O.g a := by
  apply probes_eq
  intro p
  refine tendsto_nhds_unique_of_eventuallyEq
    (h.quotient (hO.fresh_piece i {a}) p.sq_nonneg) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin, h.small_mem p.sq_nonneg] with s hs hy
  change 0 < s at hs
  rw [(h.ranks hy).r_piece, (ranks0 h hg).r_piece, hg.w_smul h p hs.le hy, map_smul,
    smul_eq_mul]
  apply (div_eq_iff hs.ne').mpr
  ring

private lemma d_le [LinearOrder O.Lane] {i : O.Stage} {U : O.Term} (hU : O.Fresh i U) :
    O.d i U ≤ ∑ a, O.grade (O.r i) U a • O.g a := by
  apply probes_le
  intro p
  refine le_of_tendsto (h.quotient hU p.sq_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin, h.small_mem p.sq_nonneg] with s hs hy
  change 0 < s at hs
  have hF := h.fraction h.zero_mem hy hy.1 hU
  rw [h.r_zero, hg.w_zero] at hF
  have hw := ranks0 h hg
  rw [div_le_iff₀ hs, sub_le_iff_le_add]
  refine hF.trans_eq ?_
  rw [map_sum, Finset.sum_mul, ← hw.grade_sum hO i U, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [hg.w_smul h p hs.le hy, mul_div_cancel_left₀ _ (hw.w_pos a).ne', map_smul, smul_eq_mul]
  ring

/-- Derive the static properties, in fact without comparisons. -/
lemma Terms.basic : O.Basic where
  toSetup := hO
  toRanks := ranks0 h hg
  d_bot := d_bot hO h hg
  d_val := d_val hO h hg
  d_stable hij hU := d_stable hO h hg hij hU
  d_piece := d_piece hO h hg
  d_le hU := d_le hO h hg hU

end

lemma Fits.basic (h : S.Fits) : O.Basic :=
  h.toTerms.basic h.toSetup h.toLanes

end Shift

lemma Good.basic (h : O.Good) : O.Basic := by
  obtain ⟨_, h⟩ := h
  exact h.basic

end OAI.NumberTheory.BSD.RADCOM.Orchard
