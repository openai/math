module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Segment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HorizontalRegularityOfLowPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Taylor
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Short evolution axial and time resolutions

Both vary with era; axial rate also varies with axial zone.
The far rates may be much slower than the uniform cap; `square`
allows interpolation at these rates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace HarmonicTransfer.ThroughLayer.Segment
open Analysis.AsymptoticField Set Zone
open scoped FastPack

variable [Scale] {s : Segment} {t u z w : 𝓡} {x y : 𝓡 × 𝓡}

private theorem tp : 0 < ‖emissionTimescale‖ := by tfast

namespace Focusing

theorem le (h : s.Focusing t) (ht : t ∈ s.tile.dom) : ‖emissionTimescale‖ ≤ ‖t‖ := by
  rcases h with rfl | h
  · exact norm_pre_ge ht
  · exact h.norm_le

theorem pos (h : s.Focusing t) (ht : t ∈ s.tile.dom) : 0 < ‖t‖ := tp.trans_le (h.le ht)

theorem time (h : s.Focusing t) : s.tFreq t = ‖B‖ / ‖t‖ :=
  (tFreq.eq_def ..).trans (ite_eq_left h)

theorem axial (h : s.Focusing t) :
    s.zFreq t z = ‖B‖ / max ‖t‖ (min ‖P‖ ‖z‖) :=
  (zFreq.eq_def ..).trans (ite_eq_left h)

theorem z_le_t (h : s.Focusing t) (ht : t ∈ s.tile.dom) : s.zFreq t z ≤ s.tFreq t := by
  rw [h.time, h.axial]
  exact div_le_div_of_nonneg_left bp'.le (h.pos ht) (le_max_left ..)

end Focusing

theorem pre_focus (t : 𝓡) : pre.Focusing t := Or.inl rfl

theorem t_lo (ht : t ∈ s.tile.dom) : ‖B‖ / ‖Dawn‖ ≤ s.tFreq t := by
  unfold tFreq
  split
  next h => exact div_le_div_of_nonneg_left bp'.le (h.pos ht) (norm_le ht)
  · tfast

theorem t_pos (ht : t ∈ s.tile.dom) : 0 < s.tFreq t :=
  (div_pos bp' norm_dawn_pos).trans_le (t_lo ht)

theorem t_le (ht : t ∈ s.tile.dom) : s.tFreq t ≤ ‖Om‖ := by
  unfold tFreq
  split
  next h => exact (div_le_div_of_nonneg_left bp'.le tp (h.le ht)).trans (by tfast)
  · exact le_rfl

theorem t_one (ht : t ∈ s.tile.dom) : s.tFreq t ≤ 1 :=
  (t_le ht).trans Width.wide.tRate_lt_one.le

theorem t_inv (ht : t ∈ s.tile.dom) : (s.tFreq t)⁻¹ < ‖Dawn‖ :=
  (inv_anti₀ (div_pos bp' norm_dawn_pos) (t_lo ht)).trans_lt
    (by rw [inv_div]; exact div_lt_self norm_dawn_pos bp)

theorem z_lo (ht : t ∈ s.tile.dom) : ‖B‖ / ‖Dawn‖ ≤ s.zFreq t z := by
  have hp : ‖P‖ ≤ ‖Dawn‖ := by tfast
  unfold zFreq
  split
  next h =>
    exact div_le_div_of_nonneg_left bp'.le ((h.pos ht).trans_le (le_max_left ..))
      (max_le (norm_le ht) ((min_le_left ..).trans hp))
  · exact le_trans (div_le_div_of_nonneg_left bp'.le Width.wide.zFar_pos hp) (zRate_lower ..)

theorem z_pos (ht : t ∈ s.tile.dom) : 0 < s.zFreq t z :=
  (div_pos bp' norm_dawn_pos).trans_le (z_lo ht)

theorem z_le (ht : t ∈ s.tile.dom) : s.zFreq t z ≤ zRate .wide z := by
  by_cases h : s.Focusing t
  · refine le_min ((h.z_le_t ht).trans (t_one ht)) ?_
    rw [h.axial]
    refine div_le_div₀ (Width.wide.zNum_pos _).le (Width.wide.le_zNum _)
      (lt_min Width.wide.zFar_pos (lt_max_of_lt_left one_pos)) ?_
    rw [inf_sup_left]
    exact max_le_max ((min_le_right ..).trans
      ((by tfast : 1 ≤ ‖emissionTimescale‖).trans (h.le ht))) le_rfl
  rw [zFreq, ite_eq_right h]

theorem z_one (ht : t ∈ s.tile.dom) : s.zFreq t z ≤ 1 := (z_le ht).trans (zRate_le ..)

theorem z_boost (ht : t ∈ s.tile.dom) : ‖U‖ * s.zFreq t z ≤ s.tFreq t := by
  by_cases h : s.Focusing t
  · exact (mul_le_of_le_one_left (z_pos ht).le (by tfast)).trans (h.z_le_t ht)
  rw [tFreq, ite_eq_right h]
  exact (mul_le_of_le_one_right (norm_nonneg _) (z_one ht)).trans (by tfast)

/-! ## Shifts -/

theorem early_shift (e : Early t) (h : ‖u - t‖ < ‖t‖) : Early u := by
  rcases e.norm_le.eq_or_lt with k | k
  · exact e.shift_small (k.symm ▸ h)
  have less : u - t - Time.start < -t :=
    col_lt (neg_nonneg.mpr e.neg.le)
      ((um_sub_max ..).trans_lt (by rw [norm_neg]; exact max_lt h (Time.norm_start.trans_lt k)))
  exact early_start.mono (by simpa using (sub_lt_iff_lt_add'.mp less).le)

theorem Focusing.t_inv (h : s.Focusing t) (ht : t ∈ s.tile.dom) :
    (s.tFreq t)⁻¹ < ‖t‖ := by
  rw [h.time, inv_div]
  exact div_lt_self (h.pos ht) bp

theorem early_iff (ht : t ∈ s.tile.dom) (hu : ‖u - t‖ ≤ (s.tFreq t)⁻¹) :
    Early u ↔ Early t := by
  by_cases h : s.Focusing t
  · have hd := hu.trans_lt (h.t_inv ht)
    exact ⟨fun e => early_shift e (by rwa [norm_sub_rev, um_eq_of_near hd]),
      fun e => early_shift e hd⟩
  rw [tFreq, ite_eq_right h] at hu
  have hd := hu.trans_lt (by tfast : ‖Om‖⁻¹ < ‖emissionTimescale‖)
  exact ⟨fun e => e.shift_small (by rwa [norm_sub_rev]), fun e => e.shift_small hd⟩

theorem focus_iff (ht : t ∈ s.tile.dom) (hu : ‖u - t‖ ≤ (s.tFreq t)⁻¹) :
    s.Focusing u ↔ s.Focusing t := or_congr Iff.rfl (early_iff ht hu)

theorem t_shift (ht : t ∈ s.tile.dom) (hu : ‖u - t‖ ≤ (s.tFreq t)⁻¹) :
    s.tFreq u = s.tFreq t := by
  by_cases h : s.Focusing t
  · rw [h.time, ((focus_iff ht hu).mpr h).time, um_eq_of_near (hu.trans_lt (h.t_inv ht))]
  rw [tFreq, tFreq, ite_eq_right h, ite_eq_right (mt (focus_iff ht hu).mp h)]

theorem z_shift (ht : t ∈ s.tile.dom) (hu : ‖u - t‖ ≤ (s.tFreq t)⁻¹)
    (hw : ‖w - z‖ ≤ (s.zFreq t z)⁻¹) :
    s.zFreq u w = s.zFreq t z := by
  by_cases h : s.Focusing t
  · rw [h.axial, ((focus_iff ht hu).mpr h).axial, um_eq_of_near (hu.trans_lt (h.t_inv ht))]
    rw [h.axial, inv_div] at hw
    have hw := hw.trans_lt (div_lt_self ((h.pos ht).trans_le (le_max_left ..)) bp)
    rcases le_total ‖t‖ ‖z‖ with k | k
    · rw [um_eq_of_near (hw.trans_le (max_le k (min_le_right ..)))]
    rw [max_eq_left ((min_le_right ..).trans k)] at hw ⊢
    rw [max_eq_left]
    exact min_le_of_right_le (um_pass hw.le k)
  rw [zFreq, ite_eq_right h] at hw
  rw [zFreq, zFreq, ite_eq_right h, ite_eq_right (mt (focus_iff ht hu).mp h)]
  exact zRate_shift _ hw

theorem shift (ht : x.1 ∈ s.tile.dom) (hd : y - x ∈ s.directions x) :
    s.tFreq y.1 = s.tFreq x.1 ∧ s.zFreq y.1 y.2 = s.zFreq x.1 x.2 :=
  ⟨t_shift ht hd.1, z_shift ht hd.1 hd.2⟩

private theorem Kinv : ‖K‖⁻¹ ≤ 1 := by tfast

theorem of_small (ht : x.1 ∈ s.tile.dom) (hu : ‖y.1‖ ≤ 1) (hz : ‖y.2‖ ≤ 1) :
    y ∈ s.directions x :=
  ⟨hu.trans (one_le_inv₀ (t_pos ht) |>.mpr (t_one ht)),
    hz.trans (one_le_inv₀ (z_pos ht) |>.mpr (z_one ht))⟩

theorem of_cap (ht : x.1 ∈ s.tile.dom) : s.slab.cap ⊆ s.directions x :=
  fun _ h => of_small ht (le_trans h.1 Kinv) (le_trans h.2 Kinv)

/-! ## Interpolation -/

theorem inward {r : ℝ} (hr : 0 < r) (hr' : r < ‖Dawn‖) (ht : t ∈ s.tile.dom) :
    ∃ d : 𝓡, ‖d‖ = r ∧ ∀ a ∈ Icc (0 : 𝓡) 1, t + a * d ∈ s.tile.dom :=
  col_inward s.win.ordConnected s.win.lo_mem s.win.hi_mem hr (hr'.le.trans_eq s.length.symm) ht

theorem jetStep (s : Segment) : JetStep s.tile.dom {v | ‖v‖ ≤ ‖Dawn‖} :=
  .of_ordConnected s.win.ordConnected (fun _ h =>
    ⟨_, s.win.lo_mem, _, s.win.hi_mem, le_trans h s.length.ge⟩)

theorem rate_t (s : Segment) : s.tile.RateOK 1 s.tFreq where
  pos _ ht := t_pos ht
  step t ht := by
    obtain ⟨d, hd, he⟩ := inward (inv_pos.mpr (t_pos ht)) (t_inv ht) ht
    refine ⟨d, hd, fun a ha => ?_⟩
    rw [smul_eq_mul, mul_one]
    refine ⟨he a ha, (t_shift ht ?_).le⟩
    rw [add_sub_cancel_left]
    exact um_mul_left (col_unit_le ha) hd.le
  stable t ht v hv a ha := by
    refine (t_shift ht ?_).le
    rw [add_sub_cancel_left]
    exact um_smul_left ha.le (le_trans hv (Kinv.trans ((one_le_inv₀ (t_pos ht)).mpr (t_one ht))))

theorem rate_t_slab (s : Segment) : s.slab.RateOK (1, 0) (fun x => s.tFreq x.1) :=
  s.rate_t.left

theorem rate_z_slab (s : Segment) : s.slab.RateOK (0, 1) (fun x => s.zFreq x.1 x.2) where
  pos _ hx := z_pos hx.1
  step x hx := by
    obtain ⟨d, hd⟩ := exists_norm_col_eq (inv_pos.mpr (z_pos (z := x.2) hx.1))
    refine ⟨d, hd, fun a ha => ⟨⟨by simpa using hx.1, trivial⟩, ?_⟩⟩
    refine (shift hx.1 ?_).2.le
    rw [add_sub_cancel_left]
    exact ⟨by simp [(t_pos hx.1).le], by simpa using um_mul_left (col_unit_le ha) hd.le⟩
  stable x hx v hv a ha := by
    refine (shift hx.1 ?_).2.le
    rw [add_sub_cancel_left]
    exact of_cap hx.1 ⟨um_smul_left ha.le hv.1, um_smul_left ha.le hv.2⟩

theorem square (s : Segment) :
    s.slab.SquareOK (fun x => s.tFreq x.1) (fun x => s.zFreq x.1 x.2) :=
  ⟨rate_t_slab s, rate_z_slab s, fun _ hx _ _ h k => shift hx.1 ⟨h.le, k.le⟩⟩

theorem directions_eq (s : Segment) (x) :
    s.directions x = s.slab.square (fun x => s.tFreq x.1) (fun x => s.zFreq x.1 x.2) x := by
  rw [Tile.square_base]; rfl

variable {f : TrigonometricField s.slab}

theorem jet (ht : f.Rate (1, 0) fun x => s.tFreq x.1)
    (hz : f.Rate (0, 1) fun x => s.zFreq x.1 x.2)
    (hx : x ∈ s.slab.dom) : JetBound (s.directions x) f x ‖f‖ := by
  rw [directions_eq]
  exact TrigonometricField.promote_square s.square ht hz hx fun _ _ _ _ => f.norm_apply_le _

theorem rates_iff :
    f.Rate (1, 0) (fun x => s.tFreq x.1) ∧ f.Rate (0, 1) (fun x => s.zFreq x.1 x.2) ↔
      ∃ a, ∀ x ∈ s.slab.dom, JetBound (s.directions x) f x a := by
  refine ⟨fun h => ⟨_, fun _ => jet h.1 h.2⟩, ?_⟩
  simp_rw [directions_eq]
  rintro ⟨a, ha⟩
  exact ⟨⟨a, fun x hx =>
            TrigonometricField.rateAt_of_jet hx (t_pos hx.1) (ha x hx) fun _ => s.square.et_mem hx⟩,
         ⟨a, fun x hx =>
            TrigonometricField.rateAt_of_jet hx (z_pos hx.1) (ha x hx) fun _ => s.square.ez_mem hx⟩⟩

end HarmonicTransfer.ThroughLayer.Segment

end

end OAI.MathematicalPhysics.NavierStokes
