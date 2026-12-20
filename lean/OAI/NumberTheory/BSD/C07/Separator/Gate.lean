module

public import OAI.NumberTheory.BSD.C07.Separator.Frame
import OAI.NumberTheory.BSD.C06.Match.IntegralProj
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Integral projector gates

Sector masks from the frame theorem extend to integral morphisms.
-/

public section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory Topology

namespace OAI.NumberTheory.BSD.Masks.Bands
open AC

variable {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
  {x : RDiag A pr} {V : PlaceEnv A pr} {G : PhaseGroup}
  {M : Masks x G} {R : Rot V G} {l : Ultrafilter ℝ}
  {H : ClosedSubgroup G} {s : Set G}

variable [GenericAPI] [SlotAPI] [PropagationAPI]
variable (h : M.Bands R l H) (hs : Sector H s)
include h hs

theorem mute_nonneg (w : ℝ) : 0 ≤ (x.tape w).deg (M.mute l w s) := by
  rcases le_or_gt w 0 with hw | hw
  · rw [h.trivial hw (M.mute ..), Bundle.deg_bot]
  obtain ⟨B₀,hB₀,_⟩ := frame hw default
  -- Any negative degree threshold works; the locus is closed.
  by_contra! he
  obtain ⟨d,hde,hd⟩ := exists_between he
  lift d to ℝ using (bot_le.trans_lt hde).ne'
  have hn : d < 0 := WithBot.coe_lt_coe.mp hd
  refine hde.not_ge ?_
  change M.mute l w s ∈ {D | (d : WithBot ℝ) ≤ (x.tape w).deg D}
  rw [← ((x.tape w).deg_closed d).closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  -- Approximate by sectors for one frame; kernel lengths carry over to any frame.
  obtain ⟨F,hF,hc,sub,hlo⟩ := hs.inner (phaseMeasure M B₀) (half_pos hε)
  obtain ⟨U,hU,op,sup,hhi⟩ := hs.outer (phaseMeasure M B₀) (half_pos hε)
  have len_diff : len (M.mute l w F) - len (M.mute l w U) < ε := by
    rw [h.len_mute hF hB₀, h.len_mute hU hB₀]
    cash only [hlo, hhi]
  obtain ⟨C,hC⟩ := h.sep F U hc op (sub.trans sup) B₀.band
  -- The separator has arbitrarily low cost by choosing a sufficiently
  -- early frame.
  have ht : Tendsto (fun t => x.rho * (C * (B₀.band.shift t).lower * B₀.h^2))
      atBot (𝓝 0) := by
    simp_rw [Band.shift_lower]
    simpa using ((((Real.tendsto_exp_atBot.const_mul B₀.band.lower).const_mul C).mul_const
      (B₀.h^2)).const_mul x.rho)
  obtain ⟨t,ht⟩ := (ht.eventually (ge_mem_nhds (neg_pos.mpr hn))).exists
  let B := B₀.shift t
  have hB : B.m = w := (B₀.shift_m t).trans hB₀
  obtain ⟨P,hFP,hPU,_,hg,hcost⟩ := hC B (B₀.band.shift_ell _)
  have hPb : P ≤ B.profile G := hPU.trans (wedge_le _ _)
  refine ⟨M.tapeKer w P, ?_, ?_⟩
  · rw [Set.mem_ofPred, Bundle.deg_eq _ (h.cost.good_tapeKer _ hPb hg),
      WithBot.coe_le_coe]
    have e := h.cost.neg_price_le_slotCost hB.le hPb hg
    rw [hB] at hcost
    exact neg_le_neg_iff.mp (e.trans (hcost.trans ht))
  · rw [dist_eq_d1, d1_eq_sub, h.mute_frame hs hB]
    rw [h.mute_frame hF hB, h.mute_frame hU hB] at len_diff
    apply lt_of_le_of_lt _ len_diff
    exact sub_le_sub (len_mono (sup_le (h.tape.tapeKer_anti _ (hF.wedge_mono hs sub le_rfl))
      (h.tape.tapeKer_anti _ hFP)))
      (len_mono (le_inf (h.tape.tapeKer_anti _ (hs.wedge_mono hU sup le_rfl))
      (h.tape.tapeKer_anti _ hPU)))

theorem gate (hx : x.Full V) :
    ∃ f : x ⟶ᴰ x, ∀ B w, (f.slot B w).fiber = (M.label B w).proj (Z.g ⁻¹' s) := by
  let c (w) : Cell (x.tape w).Cut :=
    ⟨_, _, (h.mute_compl hs w).inf_eq_bot, (h.mute_compl hs w).sup_eq_top⟩
  have hi (w) : (x.tape w).Integral (x.tape w) (c w).proj := by
    apply Cell.Integral.proj
    apply Cell.integral_of_ge
    rw [Bundle.deg_top, (h.pre.tape_neutral w).1, zero_mul, WithBot.coe_zero]
    exact add_nonneg (h.mute_nonneg hs.compl w) (h.mute_nonneg hs w)
  let a (w) := (hi w).lift
  have ha (w) : (a w).fiber = (c w).proj := (hi w).lift_fiber
  let tape : x.tapeRad ⟶ᴰ x.tapeRad := .ofRad a (by
    intro p u v le
    apply Bundle.Hom.ext_fiber
    rw [Bundle.Hom.comp_fiber, Bundle.Hom.comp_fiber, ha, ha]
    have e : (c u).Intertwines (x.trad p le).fiber (c v) :=
      ⟨h.map_trad_mute hs.compl p le, h.map_trad_mute hs p le⟩
    exact e.square.symm)
  have sq (B : Box) (w : ℝ) :
      ((M.label B w).proj (Z.g ⁻¹' s)).comp (x.eval B w).fiber =
        (x.eval B w).fiber.comp (tape.app w).fiber := by
    change _ = (x.eval B w).fiber.comp (a w).fiber
    rw [ha]
    symm
    apply Cell.Intertwines.square
    refine ⟨?_, h.map_eval_mute hs B w⟩
    have e := h.map_eval_mute hs.compl B w
    rw [Set.preimage_compl, mask, (M.label B w).cell_compl hs.pre] at e
    exact e
  obtain ⟨f, _, hf⟩ := hx.extend_tape_slot h.pre tape (fun B w =>
    (M.label B w).proj (Z.g ⁻¹' s)) sq (fun B p u v le => ((h.srad B p le).square _).symm)
  exact ⟨f, hf⟩

end OAI.NumberTheory.BSD.Masks.Bands
