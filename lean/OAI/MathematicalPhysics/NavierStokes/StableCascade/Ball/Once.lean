module
import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.OneSlotEstimatesCriterion
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage

/-!
# Through a slot: one primitive

Registration pinning on columns, and slotting clocks at the straight
pose. Both use a single primitive bound on the incoming regular port.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Ball

open Analysis.AsymptoticField FrameRegistration RegularStages Age MCad Set
open Tests (I_epoch zero_lt_left left_lt_one)
open scoped FastCol DelayedFeedback.FastGL
open PressureLaw (cost)

variable [Scale] {s t : Tm}

lemma epoch_life : Ico 0 1 ⊆ life :=
  Ico_subset_Ico_right good.one_lt_last.le

lemma col_life (ht : t ∈ life) : t.col ≤ C.last :=
  (slow_of_life ht).moderate.represents.le projectsTo_last ht.2.le

lemma life_range : life ⊆ Hyper.colRange (uIcc 0 C.last) :=
  fun _ ht =>
    let m := (slow_of_life ht).moderate
    ⟨m, Icc_subset_uIcc ⟨m.col_nonneg ht.1, col_life ht⟩⟩

private lemma left_late : 0.12 ≤ Tests.left.col := by
  rw [Tests.left, Hyper.col_ofScientific]; norm_num

lemma left_life : Tests.left ∈ life := epoch_life ⟨zero_lt_left.le, left_lt_one⟩

/-!
## Pose prices

* Convert primitive tests `IILe` into `Thin` for beacon and registry.
* For quiet input, the resulting pose charges are exactly zero on the prefix.
* For the weighted test of a regular port, at each test time we have a
  primitive test inversely proportional to weight (peak exceptions thin),
  so can pay the registration fee at this same weight.
* Any single column test gets a cheap pose price throughout.
-/

section Prices
variable [Params]

lemma I_life : Tests.I ⊆ life := I_epoch.trans epoch_life

lemma I_stamp : Tests.I ⊆ stamp :=
  fun _ h => ⟨le_trans (by unfold Tests.left; norm_num) h.1, (I_life h).2⟩

section
variable {k : Fields} {A : ℝ}

lemma thin_of_iiLe (hs : s.Moderate) (h : IILe 0 s k A) {t : 𝓡} (ht : t ≤ s.col) :
    Thin k t A := by
  intro u hu
  apply h.ii_col Hyper.slow_zero.moderate hs <;> rw [Hyper.col_zero]
  · exact left_mem_uIcc
  · exact Icc_subset_uIcc ⟨hu.1, hu.2.trans ht⟩

lemma quiet_iiLe (hq : Quiet Tests.left k) : IILe 0 Tests.left k 0 := by
  refine (IILe.zero le_rfl).congr Hyper.slow_zero.moderate
    (slow_of_life left_life).moderate ?_
  rw [uIoo_of_le zero_lt_left.le]
  exact fun t ht => by rw [MCad.zero_apply, hq t ⟨ht.1.le, ht.2⟩]

lemma price_beat [Beacon] [Beacon.Price] (hs : s.Moderate)
    (hs' : 0.12 ≤ s.col) (h : IILe 0 s k A) : ‖Beacon.beat k‖ ≤ PressureLaw.cost 545 * A :=
  Beacon.Price.price (thin_of_iiLe hs h hs')

lemma beat_quiet [Beacon] [Beacon.Price] (hq : Quiet Tests.left k) :
    Beacon.beat k = 0 :=
  norm_le_zero_iff.mp <| (price_beat (slow_of_life left_life).moderate
    left_late (quiet_iiLe hq)).trans_eq (mul_zero _)

variable [Score] [Anchor] [Beacon] [Registry] [Registry.Law]

private lemma price_pin (hs : s.Moderate) (hs' : s.col ∈ Icc 0.12 C.last)
    (h : IILe 0 s k A) (ht : t ∈ stamp) (hle : t ≤ s) :
    Registry.Pin k t (PressureLaw.cost 547 * A) :=
  Registry.Law.pin hs' (thin_of_iiLe hs h le_rfl) t ht
    ((View.moderate ht).col_le hs hle)

lemma pin_quiet (hq : Quiet Tests.left k) (ht : t ∈ stamp) (hle : t ≤ Tests.left) :
    Registry.Pin k t 0 := by
  rw [← mul_zero (PressureLaw.cost 547)]
  exact price_pin (slow_of_life left_life).moderate
    ⟨left_late, col_life left_life⟩
    (quiet_iiLe hq) ht hle

end

section

open Tests
variable [Cuts] [Weight] [Weight.OK]

lemma G_pos (t : Tm) : 0 < G t := zero_lt_one.trans_le (Weight.OK.lo t)

variable [HarmonicTransfer.FarApart] {k : Fields}

lemma Sun.iiLe (h : Sun k) (ht : t ∈ I) :
    IILe 0 t k (G t)⁻¹ := by
  have hp := G_pos t
  refine dust_maskK.iiLe_slow Hyper.slow_zero (slow_of_life (I_life ht)) (by positivity) ?_
  rw [uIoo_of_le (I_life ht).1]
  intro u hu
  rw [le_inv_mul_iff₀ hp]
  rcases lt_or_ge u left with hu' | hu'
  · rw [h.1 u ⟨hu.1.le, hu'⟩, norm_zero, mul_zero]
    exact (height_pos ..).le
  · exact (mul_le_mul_of_nonneg_right (Weight.OK.anti hu.2.le) (norm_nonneg _)).trans
      (h.2 u ⟨hu', hu.2.trans ht.2⟩)

variable [Score] [Anchor] [Beacon] [Registry] [Registry.Law]

lemma Sun.pin (h : Sun k) (ht : t ∈ I) :
    Registry.Pin k t (PressureLaw.cost 547 / G t) := by
  rw [div_eq_mul_inv]
  have hm := (slow_of_life (I_life ht)).moderate
  refine price_pin hm ⟨?_, col_life (I_life ht)⟩ (h.iiLe ht) (I_stamp ht) le_rfl
  exact le_trans left_late
    ((slow_of_life left_life).moderate.col_le hm ht.1)

/-- The pose-registered field still meets the weighted-peak budget
(after paying the registration fee). -/
lemma Sun.pinnedG (h : Sun k) (ht : t ∈ I) :
    G t * ‖Registry.y k t‖ ≤ PressureLaw.cost 547 * kHeight t := by
  trop [G_pos t, (h.pin ht).y, h.2 t ht, kHeight_one t]

end

section

variable [Width] [Width.Poly] {B : VS} {c : Case B} {D : ℝ} {l : Kind} [Beacon]

omit [Params] [Width] [Width.Poly] [Beacon] in
private lemma le_last : 0.12 ≤ last.col := by
  rw [projectsTo_last.col]
  exact le_trans (by norm_num) C.good.one_lt_last.le

lemma Column.beat [Beacon.Price] (h : Column D c l) :
    ‖Beacon.beat c.k‖ ≤ PressureLaw.cost 545 / PressureLaw.cost 566 :=
  price_beat slow_last.moderate le_last h.prim

variable [Score] [Anchor] [Registry] [Registry.Law]

lemma Column.pin (h : Column D c l) (ht : t ∈ stamp) :
    Registry.Pin c.k t (PressureLaw.cost 547 / PressureLaw.cost 566) :=
  price_pin slow_last.moderate ⟨le_last, projectsTo_last.col.le⟩ h.prim ht ht.2.le

lemma Column.pinned [HarmonicTransfer.FarApart] (h : Column D c l) (ht : t ∈ stamp) :
    ‖Registry.y c.k t‖ ≤ kHeight t ∧ ‖Registry.h c.k t‖ ≤ kHeight t :=
  have b : max ‖c.k t‖ (PressureLaw.cost 547 / PressureLaw.cost 566) ≤ kHeight t :=
    max_le (h.k t) (le_trans (by trop []) (kHeight_one t))
  ⟨(h.pin ht).y.trans b, (h.pin ht).h.trans b⟩

end
end Prices

/-! ## Primitive in child time -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : CCad E}

/-- Change from slot to child time; equality on the cavity part suffices. -/
lemma ii_dn (h : ∀ s ∈ life, f (dn s) = g s) (ht : t ∈ Icc 0 last) :
    (C.n ^ 2)⁻¹ • ii 0 t.col g = ii 1 (dn t).col f := by
  have hm := slow_last.moderate.of_le ht.1 ht.2
  have hr := (projectsTo_n.pow 2).inv C.good.sq_pos.ne'
  have hp := (inv_pos.mpr good.sq_pos).le
  have e := ii_retime Hyper.slow_one.moderate hr.moderate hp 0 t.col f
  have e' : 1 + (C.n ^ 2)⁻¹ * t.col = (dn t).col := by
    rw [(projectsTo_dn hm.represents).col, mul_comm, ← div_eq_mul_inv]
    rfl
  rw [hr.col, Hyper.col_one, mul_zero, add_zero, e'] at e
  rw [← e, ← Hyper.col_zero]
  congr 1
  apply ii_congr_hyper Hyper.slow_zero.moderate hm
  rw [uIoo_of_le ht.1]
  intro s hs
  rw [retime_apply, max_eq_left hp, mul_comm, ← div_eq_mul_inv]
  exact (h s ⟨hs.1.le, hs.2.trans_le ht.2⟩).symm

end

section
variable {d r : MCad 𝓡}

lemma lag_zero (t : Tm) : lag 0 t = 0 := by
  rw [lag, map_zero, zero_div, ite_self]

lemma lag_shift (h : ∀ s ∈ Ico 1 last, r s = d (up s))
    (ht : t ∈ Ico 1 last) : lag d t = ii 1 t.col r := by
  have h' (s) (hs : s ∈ life) : r (dn s) = d s := by
    rw [h _ ((good.dn_lifespan s).mpr hs), up, good.up_dn]
  have e := ii_dn h' (Ico_subset_Icc_self ((good.up_lifespan t).mpr ht))
  rw [dn, good.dn_up, smul_eq_mul] at e
  rw [← e, lag, ite_eq_left ht.1, div_eq_mul_inv, mul_comm]

lemma lag_ii (h : ∀ s ∈ life, r s = rush d s)
    (ht : t ∈ life) : lag d t = ii 0 t.col r := by
  have he (t : Tm) (ht : t ∈ Icc 0 1) : ii 0 t.col r = 0 := by
    refine ii_epoch_zero (fun s hs => ?_) ht
    rw [h s (epoch_life hs), rush, ite_eq_right hs.2.not_ge]
  by_cases hc : 1 ≤ t
  · rw [← ii_add 0 (1 : Tm).col, he 1 ⟨zero_le_one, le_rfl⟩, Hyper.col_one, zero_add]
    refine lag_shift (fun s hs => ?_) ⟨hc, ht.2⟩
    rw [h s ⟨zero_le_one.trans hs.1, hs.2⟩, rush, ite_eq_left hs.1]
  · rw [lag, ite_eq_right hc, he t ⟨ht.1, le_of_not_ge hc⟩]

end

/-!
## The slotting tangent clock

Given the slotting form of outgoing clock ports, check the desired
`Rate`. Speed variation is billed through beacon (plus copied pulses
from the child). Verify exactly the displacement variation is its
primitive: for the ramp term, FTC (in Col); for pulses, use the change
of variables above. The clock input ports needn't themselves obey a
primitive relation.
-/

private lemma ramp_bound (θ : Θ) (ht : t ∈ life) : ‖Ramp.rate θ t.col‖ ≤ ‖θ‖ := by
  apply ((Ramp.jet θ t.col).cd (v := 1) norm_one.le).norm.trans
  rw [max_eq_left (slow_of_life ht).norm_col, mul_one]

private lemma ramp_intervalIntegral (θ : Θ) (z : 𝓡) :
    intervalIntegral 0 z (Ramp.rate θ) = Ramp.clock θ z := by
  have h := Ramp.reg θ
  apply (intervalIntegral_eq_sub_of_derivWithin ordConnected_univ h.ni
    (fun t ht => (h.diff t ht).hasFDerivWithinAt.hasDerivWithinAt) trivial trivial).trans
  rw [(Ramp.off θ (by norm_num : (0 : 𝓡) ≤ 0.126)).1, sub_zero]

lemma motion (θ : Θ) (d out : MCad 𝓡)
    (h : ∀ t ∈ life, out t = Ramp.rate θ t.col + rush d t)
    (ht : t ∈ life) :
    Ramp.clock θ t.col + lag d t = ii 0 t.col out := by
  have hr := ((Ramp.reg θ).cd uniqueDiffOn_univ 1).ni
  let r := ofCurve 0 C.last (Ramp.rate θ)
  have traceRate : Traces r (Ramp.rate θ) life :=
    (traces_ofCurve (hr.mono (subset_univ _))).mono life_range
  have path : uIcc 0 t ⊆ life :=
    ordConnected_Ico.uIcc_subset ⟨le_rfl, ht.1.trans_lt ht.2⟩ ht
  have e := (traceRate.mono path).ii_eq_intervalIntegral Hyper.slow_zero.moderate
    (slow_of_life ht).moderate
  rw [Hyper.col_zero, ramp_intervalIntegral] at e
  rw [← e, lag_ii (r := out - r) _ ht, map_sub, add_sub_cancel]
  intro s hs
  rw [MCad.sub_apply, traceRate s hs, h s hs, add_sub_cancel_left]

variable [Params] [Width] [Width.Poly] [HarmonicTransfer.FarApart] [Beacon] [Beacon.Price]

lemma slot_rate {B : VS} (c : Case B) (o : Output)
    (hd : ∀ t ∈ life, o.d t = Ramp.rate (Beacon.beat c.k) t.col + rush c.d t)
    (hw : ∀ t ∈ life, o.w t = Ramp.clock (Beacon.beat c.k) t.col + lag c.d t) :
    Rate c o := by
  have small {A} (h : IILe 0 1 c.k A) : ‖Beacon.beat c.k‖ ≤ price * A :=
    (price_beat Hyper.slow_one.moderate (by rw [Hyper.col_one]; norm_num) h).trans
      (mul_le_mul_of_nonneg_right (by trop []) h.nonneg)
  have early (t) (ht : t ∈ Ico 0 1) : ‖o.d t‖ ≤ ‖Beacon.beat c.k‖ := by
    rw [hd t (epoch_life ht), rush, ite_eq_right ht.2.not_ge, add_zero]
    exact ramp_bound _ (epoch_life ht)
  refine ⟨fun h t ht => (early t ht).trans (small h), ?_, ?_, ?_⟩
  · intro A h t ht
    have hc := (good.dn_lifespan _).mpr ht
    have hm : dn t ∈ life := ⟨zero_le_one.trans hc.1, hc.2⟩
    rw [hd _ hm, rush, ite_eq_left hc.1, up, dn, good.up_dn]
    exact um_add' ((ramp_bound _ hm).trans (small h)) le_rfl
  · exact fun t ht => (hw t ht).trans (motion _ _ _ hd ht)
  · intro h t ht
    apply norm_le_zero_iff.mp
    exact (early t ht).trans (by rw [beat_quiet h, norm_zero])

end StableCascade.Ball

end

end OAI.MathematicalPhysics.NavierStokes
