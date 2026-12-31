module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFoot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Weak causal barriers

A pointwise transversality test and a simple propagation result using
push-up. In particular this lets us allow causal paths *along* boundaries
with weakly temporal defining functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open SmoothBranching

variable {N : Mfd 4} {g : Lor N} {p : N} {f : N → ℝ} {I : Set ℝ}

lemma WeakAt.pos_time (h : WeakAt g f p) (hg : (g.cone p).Good)
    {v} (hv : g.time p v) : 0 < (jac N line f p *ᵥ v) 0 := by
  have hn : jac N line f p 0 ≠ 0 := by
    intro he
    apply h.2
    ext i j
    rw [Subsingleton.elim i 0, he]
    rfl
  exact hg.mono_dot_pos (fun v hv => h.1.nonneg v hv) hn hv

variable {q : ℝ → N} {t : ℝ}

private lemma germ_step (h : WeakAt g f (q t)) (hg : (g.cone (q t)).Good)
    (hq : g.TimelikeGerm q I t) (ht : t ∈ I) :
    ∀ᶠ u in 𝓝 t, u ∈ I →
      (u < t → f (q u) < f (q t)) ∧ (t < u → f (q t) < f (q u)) := by
  obtain ⟨q', he, hc, c, hc0, ht'⟩ := hq
  rw [he.eq_of_nhdsWithin ht] at h hg ⊢
  have hp := h.pos_time hg ((hg.time_smul_iff hc0).mp ht')
  have hv := (h.1.cdAt.hasJacAt le_rfl).comp_hasVelAt t (hc.hasVelAt le_rfl)
  have hd := hasVelAt_line_iff.mp hv
  have ev := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (eventually_gt_nhds hp)
  filter_upwards [eventually_nhdsWithin_iff.mp he, eventually_nhdsWithin_iff.mp ev] with u hu hs
  intro hi
  rw [hu hi]
  constructor
  · intro hut
    have := hs (show u ≠ t from hut.ne)
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hut), zero_mul] at this
    exact sub_neg.mp this
  · intro htu
    have := hs (show u ≠ t from htu.ne')
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr htu)] at this
    exact sub_pos.mp this

lemma WeakAt.step (h : WeakAt g f (q t)) (hg : (g.cone (q t)).Good)
    (hq : g.TimelikeOn q I) (ht : t ∈ I) :
    ∀ᶠ u in 𝓝[I] t,
      (u < t → f (q u) < f (q t)) ∧ (t < u → f (q t) < f (q u)) := by
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [germ_step h hg (hq.left t ht) ⟨ht, self_mem_Iic⟩,
    germ_step h hg (hq.right t ht) ⟨ht, self_mem_Ici⟩] with u hl hr
  intro hi
  exact ⟨fun e => (hl ⟨hi, e.le⟩).1 e, fun e => (hr ⟨hi, e.le⟩).2 e⟩

variable {U : Set N}

private lemma past_chron (hg : g.GoodOn U) (hf : ContinuousOn f U)
    (hw : ∀ p ∈ U, f p = 0 → WeakAt g f p)
    {x y : N} (h : g.Chron U x y) (hy : f y ≤ 0) : f x ≤ 0 := by
  obtain ⟨q, hq, m, rfl, rfl⟩ := h
  let K := Icc 0 1 ∩ (f ∘ q) ⁻¹' Iic 0
  have hc := hf.comp hq.continuousOn m
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨t, ⟨ht, hq'⟩, hmin⟩ := hk.exists_isLeast ⟨1, right_mem_Icc.mpr zero_le_one, hy⟩
  change f (q t) ≤ 0 at hq'
  obtain ht0 | ht0 := ht.1.eq_or_lt
  · exact ht0.symm ▸ hq'
  have ev : ∀ᶠ u in 𝓝[Icc 0 1] t, u < t → f (q u) ≤ 0 := by
    obtain he | he := hq'.eq_or_lt
    · exact ((hw _ (m ht) he).step (hg.good _ (m ht)) hq ht).mono
        fun _ hu e => (hu.1 e).le.trans hq'
    · exact ((hc t ht).eventually (eventually_lt_nhds he)).mono fun _ hu _ => hu.le
  have hleft : ∀ᶠ u in 𝓝[<] t, u ∈ Ico 0 t := Ico_mem_nhdsLT ht0
  obtain ⟨u, ⟨hu, hul⟩, he⟩ := (hleft.and
    ((eventually_nhdsWithin_iff.mp ev).filter_mono nhdsWithin_le_nhds)).exists
  have hm : u ∈ Icc 0 1 := ⟨hu, hul.le.trans ht.2⟩
  exact absurd (hmin ⟨hm, he hm hul⟩) hul.not_ge

lemma weak_past_nonpos [Lor.PathTheory] [Lor.PushAPI] (hg : g.Regular 1 U)
    (hf : ContinuousOn f U)
    (hw : ∀ p ∈ U, f p = 0 → WeakAt g f p) : g.PastSet U {p | f p ≤ 0} := by
  intro x y h hy
  have hu := hg.isOpen.mem_nhds h.left_mem
  refine isClosed_Iic.mem_of_frequently_of_tendsto ?_ (hf.continuousAt hu)
  exact (hg.toGoodOn.frequent_chron hu).2.mono fun _ hz =>
    past_chron hg.toGoodOn hf hw (hg.pushUp.left hz h) hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
