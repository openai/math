module

public import OAI.NumberTheory.BSD.Prob.Threshold
import OAI.NumberTheory.BSD.Prob.Label.Joint

/-!
# Threshold realization

If an antitone function from ℝ into cells in a rank lattice has
exhaustive limits at both infinities, its thresholds can be realized
by a label (`ofThreshold_cell_Ici`, `ofThreshold_cell_Ioi`).
On the joint label of all bit measurements take the supremal
rational threshold; its tails give back the left and right limits of
the original cells.
-/

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal Topology

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace Cell

@[simp] lemma bit_cell_true (p : Cell L) : p.bit.cell {true} = p := by
  rw [← Label.raw_eq _ (measurableSet_singleton _)]
  simp [bit]

@[simp] lemma bit_cell_false (p : Cell L) : p.bit.cell {false} = pᶜ := by
  rw [← Label.raw_eq _ (measurableSet_singleton _)]
  simp [bit]

variable {p q : Cell L}

lemma bit_all {P : Cell L → Prop} (h : Closed P) (hp : P p) :
    p.bit.All P := by
  apply Label.all_of_meas
  intro s hs
  rw [← Label.raw_eq _ hs]
  simp only [bit]
  split
  · split
    · exact h.top
    · exact hp
  · split
    · exact h.compl hp
    · exact h.bot

lemma Comm.bit (h : p.Comm q) : p.bit.Comm q.bit :=
  bit_all (Label.closed_comm q.bit) (fun s => (bit_all (closed_comm p) h.symm s).symm)

end Cell

namespace Label

/-- With bits realizing the given cells on a joint label. -/
structure BitRead (x : Label L (ℝ → Bool)) (u : ℝ → Cell L) : Prop where
  anti : Antitone u
  read (t : ℝ) : x.cell {b | b t = true} = u t

private def sample : (ℝ → Bool) → ℝ := EReal.toReal ∘ thresholdSup

private theorem measurable_sample : Measurable sample :=
  measurable_thresholdSup.ereal_toReal

variable {u : ℝ → Cell L}

namespace BitRead

variable {x : Label L (ℝ → Bool)} (h : BitRead x u)

include h

private theorem gt (t : ℝ) :
    x.cell {b | (t : EReal) < thresholdSup b} ≤ u t := by
  let Q := {q : ℚ // t < q}
  refine le_trans (x.cell_mono (t := ⋃ q : Q, {b | b q.val = true}) ?_)
    ((x.cell_iUnion_le _).mpr ?_)
  · intro b hb
    change (t : EReal) < thresholdSup b at hb
    obtain ⟨q, hq⟩ := lt_iSup_iff.mp hb
    split at hq
    next e => exact mem_iUnion.mpr ⟨⟨q, EReal.coe_lt_coe_iff.mp hq⟩, e⟩
    exact (not_lt_bot hq).elim
  · intro q
    rw [h.read]
    exact h.anti q.property.le

private theorem lt (t : ℝ) :
    x.cell {b | thresholdSup b < (t : EReal)} ≤ (u t)ᶜ := by
  let Q := {q : ℚ // (q:ℝ) < t}
  refine le_trans (x.cell_mono (t := ⋃ q : Q, ({b | b q.val = true})ᶜ) ?_)
    ((x.cell_iUnion_le _).mpr ?_)
  · intro b hb
    obtain ⟨q, hq, ht⟩ := EReal.exists_rat_btwn_of_lt hb
    refine mem_iUnion.mpr ⟨⟨q, EReal.coe_lt_coe_iff.mp ht⟩, fun hbq => ?_⟩
    apply hq.not_ge
    exact le_iSup_of_le q (le_of_eq (ite_eq_left hbq).symm)
  · intro q
    rw [x.cell_compl (measurableSet_eq_fun (measurable_pi_apply _) measurable_const), h.read,
      Cell.compl_le_compl]
    exact h.anti q.property.le

variable
  (hl : Tendsto (fun t => len (u t).yes) atBot (𝓝 (total L)))
  (hr : Tendsto (fun t => len (u t).yes) atTop (𝓝 0))

include hl hr

private theorem finite_ae :
    ∀ᵐ b ∂x.mass, (sample b : EReal) = thresholdSup b := by
  have hp : ∀ᵐ b ∂x.mass, thresholdSup b ≠ ⊤ := by
    simp only [ae_iff, not_ne_iff, ← x.ev_eq_bot, ← len_eq_zero]
    refine le_antisymm (ge_of_tendsto' hr fun t => len_mono ?_) (len_nonneg _)
    refine le_trans (x.ev_mono ?_) (h.gt t).1
    intro b hb
    change thresholdSup b = _ at hb
    change (t : EReal) < thresholdSup b
    rw [hb]; exact EReal.coe_lt_top _
  have hn : ∀ᵐ b ∂x.mass, thresholdSup b ≠ ⊥ := by
    have hl' : Tendsto (fun t => len (u t).no) atBot (𝓝 0) := by
      rw [← sub_self (total L)]
      exact (hl.const_sub _).congr
        (fun t => (eq_sub_of_add_eq' (u t).len_add).symm)
    simp only [ae_iff, not_ne_iff, ← x.ev_eq_bot, ← len_eq_zero]
    refine le_antisymm (ge_of_tendsto' hl' fun t => len_mono ?_) (len_nonneg _)
    refine le_trans (x.ev_mono ?_) (h.lt t).1
    intro b hb
    change thresholdSup b = _ at hb
    change thresholdSup b < (t : EReal)
    rw [hb]; exact EReal.bot_lt_coe _
  filter_upwards [hp, hn] with b bp bn using EReal.coe_toReal bp bn

private theorem sandwich (t : ℝ) :
    (x.map sample).cell (Ioi t) ≤ u t ∧ u t ≤ (x.map sample).cell (Ici t) := by
  constructor
  · rw [x.cell_map measurable_sample measurableSet_Ioi]
    refine le_trans (x.cell_mono_ae ?_) (h.gt t)
    filter_upwards [h.finite_ae hl hr] with b hb
    intro hb'
    exact lt_of_lt_of_eq (EReal.coe_lt_coe_iff.mpr hb') hb
  · rw [← Cell.compl_le_compl, ← cell_compl _ measurableSet_Ici, compl_Ici,
      x.cell_map measurable_sample measurableSet_Iio]
    refine le_trans (x.cell_mono_ae ?_) (h.lt t)
    filter_upwards [h.finite_ae hl hr] with b hb
    intro hb'
    exact lt_of_eq_of_lt hb.symm (EReal.coe_lt_coe_iff.mpr hb')

end BitRead

private lemma ici_of_cont {y : Label L ℝ}
    (hs : ∀ t, y.cell (Ioi t) ≤ u t ∧ u t ≤ y.cell (Ici t))
    (t : ℝ) (ht : ContinuousWithinAt (fun r => len (u r).yes) (Iic t) t) :
    y.cell (Ici t) = u t := by
  refine (Cell.eq_of_le_of_len (hs t).2 ?_).symm
  refine ge_of_tendsto (ht.mono Iio_subset_Iic_self) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using
    len_mono ((y.cell_mono (Ici_subset_Ioi.mpr hr)).trans (hs r).1).1

private lemma ioi_of_cont {y : Label L ℝ}
    (hs : ∀ t, y.cell (Ioi t) ≤ u t ∧ u t ≤ y.cell (Ici t))
    (t : ℝ) (ht : ContinuousWithinAt (fun r => len (u r).yes) (Ici t) t) :
    y.cell (Ioi t) = u t := by
  refine Cell.eq_of_le_of_len (hs t).1 ?_
  refine le_of_tendsto (ht.mono Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using
    len_mono ((hs r).2.trans (y.cell_mono (Ici_subset_Ioi.mpr hr))).1


private lemma compatible_bit (h : Antitone u) : Compatible (fun t => (u t).bit) := by
  intro s t
  apply Cell.Comm.bit
  rcases le_total t s with h'|h'
  · exact Cell.comm_of_le (h h')
  · exact (Cell.comm_of_le (h h')).symm

private lemma joint_read (h : Antitone u) : BitRead (joint fun t => (u t).bit) u := by
  refine ⟨h, fun t => ?_⟩
  rw [← (u t).bit_cell_true, ← (compatible_bit h).eval t]
  exact (cell_map _ (measurable_pi_apply _) (measurableSet_singleton _)).symm

variable (h : Antitone u)
include h

lemma ofThreshold_all {P : Cell L → Prop} (hp : Cell.Closed P)
    (ha : ∀ t, P (u t)) : (ofThreshold u).All P :=
  ((compatible_bit h).all_joint hp fun t => Cell.bit_all hp (ha t)).map measurable_sample

variable
  (hl : Tendsto (fun t => len (u t).yes) atBot (𝓝 (total L)))
  (hr : Tendsto (fun t => len (u t).yes) atTop (𝓝 0))
include hl hr

lemma ofThreshold_sandwich (t : ℝ) :
    (ofThreshold u).cell (Ioi t) ≤ u t ∧ u t ≤ (ofThreshold u).cell (Ici t) :=
  (joint_read h).sandwich hl hr t

lemma ofThreshold_cell_Ici (t : ℝ)
    (ht : ContinuousWithinAt (fun r => len (u r).yes) (Iic t) t) :
    (ofThreshold u).cell (Ici t) = u t :=
  ici_of_cont (ofThreshold_sandwich h hl hr) t ht

lemma ofThreshold_cell_Ioi (t : ℝ)
    (ht : ContinuousWithinAt (fun r => len (u r).yes) (Ici t) t) :
    (ofThreshold u).cell (Ioi t) = u t :=
  ioi_of_cont (ofThreshold_sandwich h hl hr) t ht

end Label

end OAI.NumberTheory.BSD
