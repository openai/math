module

public import OAI.NumberTheory.HeckeWeil.AR.Panel
public import OAI.NumberTheory.HeckeWeil.AR.PatchLaw

/-!
# The primitive coupling

This interface is just the event laws, before moments and Boolean calculus.

To construct the coupling, take in the Stone model (`PatchLaw`)
the highest level observed in each coordinate, and push forward.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Set Filter MeasureTheory
open scoped ENNReal Topology

variable {X : Type*} [Flags X]

/-- Representation of a closed patch with compatible levels on the supported flags. -/
structure Tiles (D : Set (Obj X)) (μ : Measure (X → ℝ)) (c : ℝ) : Prop extends Panel D where
  finite : IsFiniteMeasure μ
  nonneg : 0 ≤ c
  mass {U} : U ∈ D → μ.real (seen U) = c * len U
  seen_cut {x} : x ∈ supported D → ∀ t, seen (cut x t) =ᵐ[μ] {ω | t ≤ ω x}
  seen_bot : seen (⊥ : Obj X) =ᵐ[μ] (∅ : Set _)
  seen_top : seen (⊤ : Obj X) =ᵐ[μ] univ
  seen_inf {U V} : U ∈ D → V ∈ D → seen (U ⊓ V) =ᵐ[μ] (seen U ∩ seen V : Set _)
  seen_sup {U V} : U ∈ D → V ∈ D → seen (U ⊔ V) =ᵐ[μ] (seen U ∪ seen V : Set _)

namespace Stone

def high (w : World (Obj X)) (x : X) : EReal :=
  ⨆ t : ℝ, ⨆ (_ : w ∈ holds (cut x t)), (t : EReal)

def score (w : World (Obj X)) (x : X) : ℝ := (high w x).toReal

lemma measurable_high (x : X) : Measurable (fun w => high w x) := by
  apply measurable_of_Ioi
  intro t
  refine IsOpen.measurableSet ?_
  simp only [preimage, mem_Ioi, high, lt_iSup_iff, exists_prop, Set.ofPred_exists]
  exact isOpen_iUnion fun _ => (clopen _).2.inter isOpen_const

lemma measurable_score : Measurable (score (X := X)) :=
  Measurable.of_eval fun x => (measurable_high x).ereal_toReal

lemma le_high {x : X} {t} {w} (hw : w ∈ holds (cut x t)) : (t : EReal) ≤ high w x :=
  le_iSup₂_of_le t hw le_rfl

lemma of_lt_high {x : X} {t : ℝ} {w} (hw : (t : EReal) < high w x) :
    w ∈ holds (cut x t) := by
  simp only [high, lt_iSup_iff] at hw
  obtain ⟨s, h, hs⟩ := hw
  exact mono_holds ((isFil_cut x).anti (EReal.coe_lt_coe_iff.mp hs).le) h

variable {D : Set (Obj X)} {ν : Measure (World (Obj X))} {c : ℝ} (h : Model D ν c) {x : X}
include h

lemma Model.tail (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | (t : EReal) ≤ high w x} := by
  have := h.finite
  refine ae_eq_of_subset_of_measure_ge (fun _ => le_high) ?_
    (meas _).nullMeasurableSet (measure_ne_top ν _)
  rw [← ofReal_measureReal, ← ofReal_measureReal (s := holds _), h.seen (hx t)]
  apply ENNReal.ofReal_le_ofReal
  apply ge_of_tendsto ((continuous_len.tendsto _).comp
    ((isFil_cut x).left t |>.mono Iio_subset_Iic_self) |>.const_mul c)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← h.seen (hx s)]
  exact measureReal_mono fun w hw => of_lt_high ((EReal.coe_lt_coe_iff.mpr hs).trans_le hw)

variable [CutTheory X]

lemma Model.ae_lt_top (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊤ := by
  have := h.finite
  rw [ae_iff, ← ofReal_measureReal, ENNReal.ofReal_eq_zero]
  rw [← mul_zero c, ← len_bot (L := Obj X)]
  apply ge_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_top x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  refine measureReal_mono ?_
  intro w hw
  exact of_lt_high (by rw [not_not.mp hw]; exact EReal.coe_lt_top _)

lemma Model.ae_gt_bot (hx : x ∈ supported D) : ∀ᵐ w ∂ν, high w x ≠ ⊥ := by
  have := h.finite
  suffices ({w | high w x ≠ ⊥} : Set _) =ᵐ[ν] univ from this.symm.mono
    fun w hw => Eq.mp hw trivial
  refine ae_eq_of_subset_of_measure_ge (subset_univ _) ?_
    (measurable_high x (measurableSet_singleton _).compl |>.nullMeasurableSet)
    (measure_ne_top ν _)
  rw [← holds_top, ← ofReal_measureReal, ← ofReal_measureReal (s := {w | high w x ≠ ⊥}),
    h.seen h.top_mem]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_tendsto (((continuous_len.tendsto _).comp (tendsto_cut_bot x)).const_mul c)
  filter_upwards with t
  rw [Function.comp_apply, ← h.seen (hx t)]
  exact measureReal_mono fun w hw => ((EReal.bot_lt_coe _).trans_le (le_high hw)).ne'

lemma Model.iff_score (hx : x ∈ supported D) (t : ℝ) :
    holds (cut x t) =ᵐ[ν] {w | t ≤ score w x} := by
  refine (h.tail hx t).trans ?_
  filter_upwards [h.ae_gt_bot hx, h.ae_lt_top hx] with w bw tw

  rw [score, ← EReal.coe_le_coe_iff, EReal.coe_toReal tw bw]

omit [CutTheory X] in
lemma Model.preimage_seen (U : Obj X) : score ⁻¹' AR.seen U =ᵐ[ν] holds U := by
  classical
  filter_upwards [h.ae_bot] with w bw
  let t : ℝ := if _ : w ∈ holds U then 1 else 0
  have e : high w (ind U) = (t : EReal) := by
    apply le_antisymm
    · refine iSup₂_le fun s hs => EReal.coe_le_coe_iff.mpr ?_
      rw [cut_ind] at hs
      split_ifs at hs with h0 h1
      · exact h0.trans (by unfold t; split <;> norm_num)
      · simpa [t, hs] using h1
      · exact False.elim (bw hs)
    · apply le_high
      rw [cut_ind]
      unfold t
      split <;> norm_num [*, holds_top]
  change (score w (ind U) = 1) = (w ∈ holds U)
  simp [score, e, t]

omit h [CutTheory X] in
lemma lift {A B : Set (X → ℝ)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (g : score ⁻¹' A =ᵐ[ν] score ⁻¹' B) : A =ᵐ[ν.map score] B := by
  suffices ∀ᵐ ω ∂ν.map score, ω ∈ A ↔ ω ∈ B from this.mono fun _ => propext
  exact (ae_map_iff measurable_score.aemeasurable (ha.iff hb)).mpr
    (g.mono fun _ => Iff.of_eq)

lemma Model.tiles (d : Panel D) : Tiles D (ν.map score) c where
  toPanel := d
  finite := by have := h.finite; infer_instance
  nonneg := h.nonneg
  mass hu := by
    rw [map_measureReal_apply measurable_score (measurableSet_seen _),
      measureReal_congr (h.preimage_seen _), h.seen hu]
  seen_cut hx t := lift (measurableSet_seen _)
    (measurableSet_le measurable_const (measurable_pi_apply _))
    ((h.preimage_seen _).trans (h.iff_score hx t))
  seen_bot := lift (measurableSet_seen _) .empty <|
    (h.preimage_seen _).trans (h.ae_bot.mono fun _ => eq_false)
  seen_top := lift (measurableSet_seen _) .univ <| (h.preimage_seen _).trans (by simp [holds_top])
  seen_inf _ _ :=
    lift (measurableSet_seen _) ((measurableSet_seen _).inter (measurableSet_seen _)) <|
    (h.preimage_seen _).trans (by
      rw [holds_inf, preimage_inter]
      exact ((h.preimage_seen _).inter (h.preimage_seen _)).symm)
  seen_sup hu hv :=
    lift (measurableSet_seen _) ((measurableSet_seen _).union (measurableSet_seen _)) <|
    (h.preimage_seen _).trans <| (h.ae_sup hu hv).trans (by
      rw [preimage_union]
      exact ((h.preimage_seen _).union (h.preimage_seen _)).symm)

end Stone

lemma Panel.tiles [CutTheory X] {D : Set (Obj X)} (d : Panel D) {c : ℝ} (hc : 0 ≤ c) :
    ∃ μ, Tiles D μ c := by
  obtain ⟨ν, h⟩ := Stone.model d.toPatch hc
  exact ⟨_, h.tiles d⟩

end OAI.NumberTheory.HeckeWeil.AR
