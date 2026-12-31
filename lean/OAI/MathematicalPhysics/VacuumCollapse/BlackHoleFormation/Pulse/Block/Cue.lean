module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Ease
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinBasic

/-!
# Cue operations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {K : Set P} {d h : Cue P}

lemma good_const {T : ℝ} (ht : 0 < T) {b : Shift}
    (hb : ∀ u : Q, u ≠ 0 → 0 < aim b (n u)) : (const T b).Good K :=
  ⟨ht, contDiff_const, fun _ => hb,
    ⟨1, zero_lt_one, fun _ _ => rfl, fun _ _ => rfl,
      .of_forall fun _ _ _ _ _ => rfl⟩,
    .of_forall fun _ _ _ => contDiffAt_const,
    .of_forall fun _ _ => spin_zero 2⟩

lemma Good.live (hd : d.Good K) : ∀ᶠ p in 𝓝ˢ K, Live d.L (d.S p) univ := by
  filter_upwards [hd.cdS, hd.weight] with p hp hw
  refine ⟨fun _ => hd.cdL.contDiffAt, fun _ => hd.tilt_pos _, ?_, hw⟩
  intro v _ u hu
  exact (hp (v, u) hu).comp (v, u) (f := fun z => (p, z)) (contDiffAt_const.prodMk contDiffAt_id)

lemma Good.amp (hd : d.Good K) {r : P → ℝ} (hr : ContDiff ℝ ∞ r) :
    (d.amp r).Good K := by
  refine ⟨hd.pos, hd.cdL, hd.tilt_pos, ?_, ?_, ?_⟩
  · obtain ⟨δ, hδ, hl, hr, hs⟩ := hd.ends
    refine ⟨δ, hδ, hl, hr, hs.mono fun p hp v hv u hu => ?_⟩
    change (r p : ℂ) * d.S p (v, u) = 0
    rw [hp v hv u hu, mul_zero]
  · refine hd.cdS.mono fun p hp z hz => ?_
    change ContDiffAt ℝ ∞ (fun y : P × Sky => (r y.1 : ℂ) * d.S y.1 y.2) (p, z)
    exact ((Complex.ofRealCLM.contDiff.comp (hr.comp contDiff_fst)).contDiffAt).mul
      (hp z hz)
  · exact hd.weight.mono fun p hp v => (hp v).const_mul (r p : ℂ)

/-- Good after time compression. -/
lemma good_pulse_of_amp {r : ℝ} (hd : (d.amp (fun _ => r)).Good K) (hr : r ≠ 0) :
    (d.pulse r).Good K := by
  have hpos := sq_pos_of_ne_zero hr
  refine ⟨mul_pos hpos hd.pos,
    hd.cdL.comp (contDiff_id.div_const _), fun v => hd.tilt_pos (v / r ^ 2),
    ?_, ?_, hd.weight.mono fun p hp v => hp (v / r ^ 2)⟩
  · obtain ⟨δ, hδ, hl, he, hs⟩ := hd.ends
    have low (v : ℝ) (hv : v ≤ r ^ 2 * δ) : v / r ^ 2 ≤ δ :=
      (div_le_iff₀' hpos).mpr hv
    have high (v : ℝ) (hv : r ^ 2 * d.T - r ^ 2 * δ ≤ v) : d.T - δ ≤ v / r ^ 2 := by
      rw [← mul_sub] at hv
      exact (le_div_iff₀' hpos).mpr hv
    refine ⟨r ^ 2 * δ, mul_pos hpos hδ, ?_, ?_,
      hs.mono fun p hp v hv => hp _ (hv.imp (low v) (high v))⟩
    · intro v hv
      rw [start_pulse]
      exact hl _ (low v hv)
    · intro v hv
      rw [finish_pulse _ hr]
      exact he _ (high v hv)
  · refine hd.cdS.mono fun p hp z hz => ?_
    exact (hp (z.1 / r ^ 2, z.2) hz).comp (p, z)
      (f := fun y : P × Sky => (y.1, y.2.1 / r ^ 2, y.2.2))
      (contDiffAt_fst.prodMk ((contDiffAt_snd.fst.div_const _).prodMk contDiffAt_snd.snd))

/-! ### Concatenation -/

lemma Good.small (hd : d.Good K) : ∀ᶠ δ in 𝓝 (0 : ℝ), d.Ends K δ := by
  obtain ⟨δ, hδ, hl, hr, hs⟩ := hd.ends
  filter_upwards [ge_mem_nhds hδ] with t ht
  have hl' : d.T - δ ≤ d.T - t := by gcongr
  refine ⟨fun _ hv => hl _ (hv.trans ht), fun _ hv => hr _ (hl'.trans hv),
    hs.mono fun p hp v hv => hp v (hv.imp (fun h => h.trans ht) hl'.trans)⟩

structure Overlap (d h : Cue P) (K : Set P) (δ : ℝ) : Prop where
  before : ∀ v ≤ d.T + δ, (d.concat h).L v = d.L v
  after : ∀ v ≥ d.T - δ, (d.concat h).L v = h.L (v - d.T)
  before_S : ∀ᶠ p in 𝓝ˢ K, ∀ v ≤ d.T + δ, ∀ u, u ≠ 0 →
    (d.concat h).S p (v, u) = d.S p (v, u)
  after_S : ∀ᶠ p in 𝓝ˢ K, ∀ v ≥ d.T - δ, ∀ u, u ≠ 0 →
    (d.concat h).S p (v, u) = h.S p (v - d.T, u)

omit [NormedSpace ℝ P] in
lemma Ends.overlap {δ : ℝ} (hd : d.Ends K δ) (hh : h.Ends K δ)
    (hm : d.finish = h.start) (hδ : 0 < δ) : d.Overlap h K δ := by
  have he (v : ℝ) (hl : d.T - δ ≤ v) (hr : v ≤ d.T + δ) :
      d.L v = h.L (v - d.T) := by
    rw [hd.right _ hl, hh.left _ (sub_le_iff_le_add'.mpr hr), hm]
  constructor
  · intro v hv
    change (if v < d.T then _ else _) = _
    split
    · rfl
    · rename_i hn
      exact (he v ((sub_le_self _ hδ.le).trans (le_of_not_gt hn)) hv).symm
  · intro v hv
    change (if v < d.T then _ else _) = _
    split
    · rename_i ht
      exact he v hv (ht.le.trans (le_add_of_nonneg_right hδ.le))
    · rfl
  · refine hh.quiet.mono fun p hp v hv u hu => ?_
    change d.S p (v, u) + h.S p (v - d.T, u) = _
    rw [hp _ (.inl (sub_le_iff_le_add'.mpr hv)) u hu, add_zero]
  · refine hd.quiet.mono fun p hp v hv u hu => ?_
    change d.S p (v, u) + h.S p (v - d.T, u) = _
    rw [hp _ (.inr hv) u hu, zero_add]

private lemma small_pair (hd : d.Good K) (hh : h.Good K) :
    ∃ δ > (0 : ℝ), d.Ends K δ ∧ h.Ends K δ :=
  (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ d.Ends K δ ∧ h.Ends K δ from
    Eventually.and self_mem_nhdsWithin
      ((hd.small.and hh.small).filter_mono nhdsWithin_le_nhds)).exists

lemma Good.concat (hd : d.Good K) (hh : h.Good K) (hm : d.finish = h.start) :
    (d.concat h).Good K := by
  obtain ⟨δ, hδ, h₁, h₂⟩ := small_pair hd hh
  have ho := h₁.overlap h₂ hm hδ
  have either (v : ℝ) : v < d.T + δ ∨ d.T - δ < v := by
    apply or_iff_not_imp_left.mpr
    intro hn
    exact lt_of_lt_of_le (lt_trans (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ))
      (le_of_not_gt hn)
  refine ⟨add_pos hd.pos hh.pos, ?_, ?_, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro v
    rcases either v with hv|hv
    · exact hd.cdL.contDiffAt.congr_of_eventuallyEq
        (Eventually.mono (ge_mem_nhds hv) ho.before)
    · exact (hh.cdL.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
        (Eventually.mono (le_mem_nhds hv) ho.after)
  · intro v u hu
    change 0 < aim ((d.concat h).L v) (n u)
    rcases either v with hv|hv
    · rw [ho.before v hv.le]
      exact hd.tilt_pos _ _ hu
    · rw [ho.after v hv.le]
      exact hh.tilt_pos _ _ hu
  · have hl : δ ≤ d.T + δ := le_add_of_nonneg_left hd.pos.le
    have hr : d.T - δ ≤ (d.concat h).T - δ := by
      change d.T - δ ≤ d.T + h.T - δ
      gcongr
      exact le_add_of_nonneg_right hh.pos.le
    have he (v : ℝ) (hv : (d.concat h).T - δ ≤ v) : h.T - δ ≤ v - d.T := by
      rw [le_sub_iff_add_le', ← add_sub_assoc]
      exact hv
    refine ⟨δ, hδ, ?_, ?_, ?_⟩
    · intro v hv
      rw [ho.before v (hv.trans hl), start_concat d h hd.pos, h₁.left _ hv]
    · intro v hv
      rw [ho.after v (hr.trans hv), finish_concat d h hh.pos, h₂.right _ (he v hv)]
    · filter_upwards [ho.before_S, ho.after_S, h₁.quiet, h₂.quiet] with p hl' hr' h₁' h₂'
      rintro v (hv|hv) u hu
      · rw [hl' _ (hv.trans hl) _ hu, h₁' _ (.inl hv) _ hu]
      · rw [hr' _ (hr.trans hv) _ hu, h₂' _ (.inr (he v hv)) _ hu]
  · filter_upwards [hd.cdS, hh.cdS] with p h₁ h₂
    intro z hz
    exact (h₁ z hz).add ((h₂ (z.1 - d.T, z.2) hz).comp (p, z)
      (f := fun y : P × Sky => (y.1, y.2.1 - d.T, y.2.2))
      (contDiffAt_fst.prodMk
        ((contDiffAt_snd.fst.sub contDiffAt_const).prodMk contDiffAt_snd.snd)))
  · filter_upwards [hd.weight, hh.weight] with p h₁ h₂
    exact fun v => (h₁ v).add (h₂ (v - d.T))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Cue
