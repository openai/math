module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldBand
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Key and reed estimates

Conversion estimates between the hard note pitch and the
corresponding slope chamber coordinates. ADS jfabric/jbelt.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open scoped DPrice

variable [Zoom] [Request] [Design] [Forecast] [PlaneTheory]
variable {s : Stage} {r : Reed} {n : Note}

lemma baseKey_price (hs : s.Valid) (hq : Price (-s.bandN) r.q)
    (hq' : Low 0 r.q)
    (hy : Price (-s.pitchR) (r.B / r.q)) (spin : Price 0 r.spin)
    (hl : Price (-s.bandN) r.level) :
    Price (-s.bandN - 2 * s.pitchR) (s.baseKey r) := by
  have g : Plane.Bounds s.toPlane := hs.frame.plane.bounds
  have hc : Price 0 s.c := g.c.price
  have hr : Price 0 (|r.q| / r.q) := by
    apply Price.of_abs_le (Price.one (A := K))
    rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr hq'.ne_zero), abs_one]
  have hy' : Price (-s.bandN - 2 * s.pitchR) (s.c * r.B ^ 2 / r.q) := by
    rw [show s.c * r.B ^ 2 / r.q = s.c * r.q * (r.B / r.q)^2 by
      field_simp [hq'.ne_zero]]
    dprice s.weight_pos [hc, hq, hy]
  unfold Plane.baseKey
  dprice s.weight_pos [hy', spin, g.Ω.price, g.Φ.price, hr, hl]

lemma Tuned.key (hn : s.Tuned n) (hs : s.Valid) :
    Price (-s.bandN - 2 * s.pitchR) n.key := by
  rw [← sub_add_cancel n.key (s.baseKey n.flat)]
  have spin : Price 0 n.flat.spin := by
    rcases hn.valid.spin with h | h
    · rw [h]; exact .one
    · rw [h]; exact Price.one.neg
  exact (hn.near.mono (by eprice [s.weight_pos])).add
    (baseKey_price hs hn.audible.top hn.audible.low hn.audible.pitch spin hn.level)

lemma Tuned.b_reed (hn : s.Tuned n) (hs : s.Valid) :
    Price (s.fy 0.49) (n.b - (s.frame.reed n).B) := by
  unfold Frame.reed Reed.B
  change Price _ (n.b - (n.b - s.frame.α * s.frame.ct / s.frame.τ * n.key))
  rw [sub_sub_cancel, div_eq_mul_inv]
  have ha : Price (s.fy ((1-s.β)/2)) s.frame.α := .mon _
  dprice s.weight_pos [ha, hs.frame.drift.ct_price, hs.frame.drift.τ_inv_price, hn.key hs]

lemma Tuned.pitch_reed (hn : s.Tuned n) (hs : s.Valid) :
    Price (s.fy 0.49) (n.pitch - (s.frame.reed n).B / n.q) := by
  simpa only [Note.pitch, ← sub_div, sub_zero] using! (hn.b_reed hs).div hn.audible.low

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
