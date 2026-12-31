module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face

/-!
# Comparisons for the relative-change tests

A sleeve is locally read by comparing a signed depth `d` against a
small positive width `w`. The relative-change tests used in motion
normalize by the *radius* `|d| + w`, not necessarily `w`.

When the width decreases for the next Year, it is typically possible
to pass a motion certificate **backward** to the bigger sleeve. To go
**forward**, here we identify the role of activation (a witnessed
positive depth compared to the width); the maneuver can work even when
the *available* motion allowance has not improved with the sleeve.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.Gauge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room.Zones

variable [Zoom]

variable {d d' e e' w w' u : K} {p : ℝ}

private theorem high_div (h : High p d) (g : Low p w) : High 0 (d / w) :=
  sub_self p ▸ h.div g

/-- Unscale by a priced denominator. -/
theorem unscale (hw : 0 < w) (pw : Price p w) (h : High 0 (d / w)) : High p d := by
  simpa only [zero_add, div_mul_cancel₀ _ hw.ne'] using h.mul_price pw

private theorem radius_pos (hw : 0 < w) : 0 < |d| + w :=
  add_pos_of_nonneg_of_pos (abs_nonneg _) hw

private theorem radius_width (hw : 0 < w) (pw : Price p (|d|+w)) : Price p w :=
  pw.of_abs_le <| by
    rw [abs_of_pos hw, abs_of_pos (radius_pos hw)]
    exact le_add_of_nonneg_left (abs_nonneg _)

private theorem radius_depth (hw : 0 < w) (pw : Price p (|d|+w)) : Price p d :=
  pw.of_abs_le <| by
    rw [abs_of_pos (radius_pos hw)]
    exact le_add_of_nonneg_right hw.le

private theorem gap {a b : ℝ} (hw : 0 < w)
    (h : Low p (|d|+w)) (hab : a < b) (hd : d ≤ K.real a * w) :
    Low p (K.real b * w - d) := by
  have t : 0 < K.real (b-a) := map_zero K.real ▸ K.real_strictMono (sub_pos.mpr hab)
  have bound : K.real (b-a) * w ≤ K.real b * w - d := by
    rw [map_sub, sub_mul]
    exact sub_le_sub_left hd _
  by_cases pw : Low p w
  · have : Low p (K.real (b-a)*w) :=
      zero_add p ▸ (ExactPrice.real (sub_ne_zero.mpr hab.ne')).low.mul pw
    exact this.of_abs_le (by rw [abs_of_pos (mul_pos t hw)]; exact bound.trans (le_abs_self _))
  · have sw := not_low_iff.mp pw
    have sd : Low p d := fun h' => h (h'.abs.add sw)
    rw [sub_eq_add_neg, add_comm]
    exact sd.neg.add (zero_add p ▸ (Price.real b).mul_high sw)

/-- Under relative motion and relative width control, upper halo
bounds are preserved. The sign is unrestricted. -/
theorem shift_bound {t : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : capped (d / w) t)
    (dr : High 0 ((d'-d) / (|d|+w)))
    (wd : High 0 ((w'-w) / w)) :
    capped (d' / w') t := by
  obtain ⟨p,hp⟩ := exists_exact (radius_pos (d := d) hw).ne'
  have hd := unscale (radius_pos hw) hp.price dr
  have hw₁ := unscale hw (radius_width hw hp.price) wd
  intro b hb
  obtain ⟨a,ha,ab⟩ := exists_between hb
  have he := (div_le_iff₀ hw).mp (h _ ha)
  have ha' : K.real a * w ≤ K.real b * w :=
    mul_le_mul_of_nonneg_right (K.real_strictMono ab).le hw.le
  have hc : High p (K.real b * (w'-w)) :=
    zero_add p ▸ (Price.real b).mul_high hw₁
  have hx := (hd.sub hc).abs_lt (gap hw hp.low ab he)
  rw [abs_of_nonneg (sub_nonneg.mpr (he.trans ha')), mul_sub] at hx
  rw [div_le_iff₀ hw']
  have hy := (le_abs_self _).trans hx.le
  rwa [sub_sub_sub_comm, sub_le_iff_le_add, ← neg_sub d, neg_add_cancel, sub_nonpos] at hy

private theorem compare (hw : 0 < w) (wp : Price p (|d|+w))
    (h : High 0 ((e-d) / w)) (s : High 0 (u / w)) :
    Price p (|e|+u) :=
  let wc := radius_width hw wp
  have ec : Price p e := sub_add_cancel e d ▸
    (unscale hw wc h).price.add (radius_depth hw wp)
  ec.abs.add (unscale hw wc s).price

private theorem edits (hw : 0 < w) (hw' : 0 < w') (wp : Price p (|d|+w))
    (wd : High 0 ((w'-w) / w))
    (h : High 0 ((e-d) / w)) (h' : High 0 ((e'-d') / w')) :
    High p ((e'-e) - (d'-d)) := by
  have wc := radius_width hw wp
  have wc' : Price p w' := sub_add_cancel w' w ▸ (unscale hw wc wd).price.add wc
  rw [sub_sub_sub_comm]
  exact (unscale hw' wc' h').sub (unscale hw wc h)

/-- Relative motion at a narrowed reading suffices for the original. -/
theorem backward (hw : 0 < w) (hw' : 0 < w') (hu : 0 < u)
    (wd : High 0 ((w'-w) / w))
    (h : High 0 ((e-d) / w)) (h' : High 0 ((e'-d') / w'))
    (s : High 0 (u / w))
    (dr : High 0 ((e'-e) / (|e|+u))) :
    High 0 ((d'-d) / (|d|+w)) := by
  obtain ⟨p,hp⟩ := exists_exact (radius_pos (d := d) hw).ne'
  have he := unscale (radius_pos hu) (compare hw hp.price h s) dr
  have hd := he.sub (edits hw hw' hp.price wd h h')
  rw [sub_sub_cancel] at hd
  exact high_div hd hp.low

/-- Once the depth dominates the original width, relative motion
will work at the narrowed width too. -/
theorem forward (hw : 0 < w) (hw' : 0 < w') (hu : 0 < u)
    (wd : High 0 ((w'-w) / w))
    (h : High 0 ((e-d) / w)) (h' : High 0 ((e'-d') / w'))
    (dr : High 0 ((d'-d) / (|d|+w)))
    (lit : w ≤ d) :
    High 0 ((e'-e) / (|e|+u)) := by
  obtain ⟨p,hp⟩ := exists_exact (hw.trans_le lit).ne'
  have wc : Price p w :=
    hp.price.of_abs_le (by rw [abs_of_pos hw]; exact lit.trans (le_abs_self _))
  have wp := hp.price.abs.add wc
  have he : Low p e := by
    rw [← sub_add_cancel e d, add_comm]
    exact hp.low.add (unscale hw wc h)
  have hs : Low p (|e|+u) := he.of_abs_le (by
    rw [abs_of_pos (radius_pos hu)]
    exact le_add_of_nonneg_right hu.le)
  have hd := unscale (radius_pos hw) wp dr
  have he := (edits hw hw' wp wd h h').add hd
  rw [sub_add_cancel] at he
  exact high_div he hs

/-- Bounded-above at the narrower width implies essentially
nonpositive at the original width. -/
theorem cap_zero (hw : 0 < w) (hw' : 0 < u)
    (h : High 0 ((e-d) / w)) (s : High 0 (u / w))
    {t : ℝ} (hc : e / u ≤ K.real t) :
    capped (d / w) 0 := by
  intro b hb
  have hd : d / w ≤ K.real t * (u / w) - (e-d)/w := by
    rw [le_sub_iff_add_le, ← add_div, add_sub_cancel, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hw').mp hc) hw.le
  have hi : High 0 (K.real t * (u / w)) :=
    by simpa only [zero_add] using (Price.real t).mul_high s
  have hp : 0 < K.real b := map_zero K.real ▸ K.real_strictMono hb
  have hx := (hi.sub h).abs_lt (ExactPrice.real hb.ne').low
  exact hd.trans ((le_abs_self _).trans ((abs_of_pos hp) ▸ hx.le))

/-- Relative motion test via an absolute motion width when
either value or width has the requisite size. -/
theorem from_absolute (hw : 0 < w) (dr : High p (d'-d))
    (h : Low p d ∨ Low p w) :
    High 0 ((d'-d) / (|d|+w)) := by
  apply high_div dr
  rcases h with h | h
  · apply h.of_abs_le
    rw [abs_of_pos (radius_pos hw)]
    exact le_add_of_nonneg_right hw.le
  · apply h.of_abs_le
    rw [abs_of_pos hw, abs_of_pos (radius_pos hw)]
    exact le_add_of_nonneg_left (abs_nonneg _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.Gauge
