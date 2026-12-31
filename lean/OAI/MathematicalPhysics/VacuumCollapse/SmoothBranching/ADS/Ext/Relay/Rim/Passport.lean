module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Environment

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash

/-!
# Rim price budget

Accounting facts we keep as we pass from launching geometry to
reading the crops.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Silo

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar]

open Calendar
open scoped Short

/-- Precision price for angles, tangents etc. -/
@[expose] def wear := dw * s 630

theorem wear_nonneg : 0 ≤ wear := by unfold wear; price [dw_nonneg]

theorem wear_le {w : ℝ} (hw : 0 ≤ w) : wear ≤ fare w := by
  unfold wear fare; price [dw_nonneg, hw]

/-- Price of the lower cutoff. In the lower crop we don't include W. -/
@[expose] def surf (b : Brochure) : Crop → ℝ
  | .lower => wear
  | _ => b.slip.dialPrices.W

/-- Ingredient price for the paint in addition to the shooting. -/
@[expose] def toll (b : Brochure) (w : ℝ) (k : Crop) :=
  fare w + b.slip.dialPrices.Δ + surf b k

namespace Ground

/-- Essential bookkeeping during one call on the rim.
See also `Weather` for shooting. -/
structure Lives (p : Ground) (b : Brochure) (w : ℝ) : Prop where
  d : Stamp dw p.hall.d
  nonneg : 0 ≤ w
  models : Lifts (Function.uncurry b.nom)
  hall : p.hall.Link b.print.hall
  leaflet : b.slip.leaflet.Good b.slip.year
  year : b.slip.leaflet.Link b.print.year.leaflet
  dial : D.Dial.Renders b.slip.dial b.print.year.dial
  gap : 1e99 * (dw * s 650) < b.slip.dialPrices.Δ
  W : 1e99 * b.slip.dialPrices.Δ < b.slip.dialPrices.W
  charge : 1e80 * (fare w + b.slip.dialPrices.W) < b.slip.year.charge
  pitch (i) : 1e99 * b.slip.year.charge < b.slip.year.pen i 20000

@[expose] def tide (p : Ground) (b : Brochure) := (p.annual b).u.tide

omit [Request] [Design] [Forecast] [Block] [Desk] [Calendar] in
private theorem smaller {e f : ℝ} {a b : K} (ha : Stamp e a) (hb : Stamp f b)
    (h : f < e) : a ≤ b := by
  simpa only [abs_of_pos ha.pos, abs_of_pos hb.pos] using ((ha.price.high h).abs_lt hb.low).le

namespace Lives
variable {p : Ground} {b : Brochure} {w : ℝ} (h : p.Lives b w)
include h

theorem fare_nonneg : 0 ≤ fare w := wear_nonneg.trans (wear_le h.nonneg)

theorem gap_pos : 0 < b.slip.dialPrices.Δ := by price [h.gap, dw_nonneg]

theorem wear_gap : 1e99 * wear < b.slip.dialPrices.Δ := by
  unfold wear; price [h.gap, dw_nonneg]

theorem charge_pos : 0 < b.slip.year.charge := by
  price [h.charge,h.fare_nonneg,h.W,h.gap_pos]

theorem ε (q) : Stamp (dw * s q) (p.park.ε q) := h.d.pow (s q)

theorem stamp (q) : ExactPrice (dw * s q) (p.park.ε q) := (h.ε q).exactPrice

omit [Block] [Desk] [Calendar] h in
theorem gap_stamp (b : Brochure) : Stamp b.slip.dialPrices.Δ b.slip.dial.Δ :=
  Tag.of_exact (.mon _) (mon_pos _)

theorem Δ : 0 < b.slip.dial.Δ ∧ b.slip.dial.Δ ≤ p.park.ε 650 :=
  ⟨(gap_stamp b).pos, smaller (gap_stamp b) (h.ε 650) (by price [h.gap,h.gap_pos])⟩

omit [Block] [Desk] [Calendar] h in
theorem Hdiam_stamp (b : Brochure) : Stamp b.slip.dialPrices.W b.slip.dial.Hdiam := by
  have f : Stamp 0 ((c 42 : K) / 2) := by
    have hc : (0:ℝ) < c 42 / 2 := by price []
    simpa only [map_div₀, map_natCast, map_ofNat] using
      (Tag.of_exact (ExactPrice.real hc.ne') (by simpa using K.real_strictMono hc))
  simpa only [zero_add] using! f.mul (Tag.of_exact (.mon b.slip.dialPrices.W) (mon_pos _))

theorem Hdiam : 0 < b.slip.dial.Hdiam ∧ b.slip.dial.Hdiam ≤ p.park.ε 650 :=
  ⟨(Hdiam_stamp b).pos, smaller (Hdiam_stamp b) (h.ε 650) (by price [h.gap,h.gap_pos,h.W])⟩

theorem tide_stamp (k) : Stamp (surf b k) (p.tide b k) := by
  cases k <;> first | exact (Hdiam_stamp b) | exact h.ε 630

theorem tide_pos (k) : 0 < p.tide b k := (h.tide_stamp k).pos

theorem tide_le (k) : p.tide b k ≤ p.park.ε 630 := by
  cases k
  all_goals first | exact le_refl (p.park.ε 630) | exact h.Hdiam.2.trans (by ks p.park [])

theorem surf_nonneg (k) : 0 ≤ surf b k := by
  unfold surf
  split
  · exact wear_nonneg
  · price [h.W,h.gap_pos]

theorem reads_flood : Reads (p.park.ε 630) (issue b.print).flood :=
  h.hall.d.pow _

theorem reads_tide (k) : Reads (p.tide b k) ((issue b.print).tide k) := by
  have f : Reads b.slip.dial.Hdiam (issue b.print).dial.Hdiam :=
    ((Reads.natCast (c 42)).div (.ofNat 2) (by norm_num)).mul h.dial.W
  cases k <;> first | exact h.reads_flood | exact f

theorem link (c : p.park.Coastline) :
    p.park.m.Link (issue b.print).m :=
  have unit : (0:K) < p.park.m.b.pocketUnit :=
    lt_of_lt_of_le (h.ε 602).pos c.unit.1
  { ann := h.hall.ann
    L := h.hall.d.pow _
    yaw := h.hall.d.pow _
    H := (h.hall.d.pow _).inv (h.ε 606).pos.ne'
    a_ne := by
      intro e
      simp [T.Glide.Spine.pocketUnit, e] at unit
    red_ne := (lt_of_lt_of_le zero_lt_one c.red.1).ne'
    unit_ne := unit.ne'
    L_ne := p.park.L_pos.ne'
    H_ne := inv_ne_zero (h.ε 606).pos.ne' }

variable (i : Year.Cell)

theorem tau_stamp : Stamp (b.slip.year.pen i 20000) (b.slip.leaflet.tau i) :=
  Tag.of_exact (h.leaflet.knob ..) (h.leaflet.knob_pos ..)

theorem tau_pos : 0 < b.slip.leaflet.tau i := (h.tau_stamp i).pos

theorem reads_tau : Reads (b.slip.leaflet.tau i) ((issue b.print).y.tau i) :=
  h.year.knob h.leaflet ..

theorem pitch_fare : 1e40 * fare w < b.slip.year.pen i 20000 := by
  price [h.pitch i,h.charge,h.fare_nonneg,h.W,h.gap_pos]

theorem fine : Geod.Fine (fare w) ((issue b.print).y.tau i) :=
  ⟨_,_,h.reads_tau i,(h.tau_stamp i).exactPrice, by price [h.pitch i,h.charge_pos],
    by price [h.pitch_fare i,h.fare_nonneg]⟩

theorem tau_high : High (1e18 * fare w) (b.slip.leaflet.tau i) :=
  (h.tau_stamp i).price.high (by price [h.pitch_fare i,h.fare_nonneg])

theorem tau_small : p.park.M 603 ≤ (b.slip.leaflet.tau i)⁻¹ := by
  apply inv_anti₀
  · exact h.tau_pos i
  apply smaller (h.tau_stamp i) (h.ε 603)
  have t := h.pitch_fare i
  unfold fare at t
  price [t,h.nonneg,dw_nonneg]

theorem precision : Price (-wear/4) (p.park.M 602) :=
  (h.stamp 602).inv.price.mono (by unfold wear; price [dw_nonneg])

theorem fare_le (k) : fare w ≤ toll b w k := by
  unfold toll; price [h.gap_pos,h.surf_nonneg k]

end Lives

/-- Room in the charge, and cheaper allowances for the geometry.
The t.η, cap, wide relations are in Means. -/
structure Credit (b : Brochure) (w : ℝ) (k : Crop) (t : Toll) : Prop extends
    Means b.slip w k 3 t where
  toll : 1e90 * Rim.toll b w k < t.charge
  fee_eq : t.fee = t.η

section
variable {b : Brochure} (h : Capital b.slip)
include h

private theorem gap_bound : 1e99 * (dw * s 650) < b.slip.dialPrices.Δ := by
  price [h.η,h.Δ,dw_nonneg]

private theorem finer : 0 < b.slip.fee.finer := by
  price [h.patterns.deep_lb,h.tailored.deep_finer,dw_nonneg]

private theorem covers {w k t} (hw : 0 ≤ w) (m : Means b.slip w k 3 t) :
    Credit b w k t := by
  refine ⟨m, ?_, m.fee.resolve_right (fun a => (by decide : ¬6 ≤ (3:Year.Rank)) a.1)⟩
  unfold toll fare surf
  split
  · unfold wear
    price [m.charge,gap_bound h,finer h,hw,dw_nonneg]
  next k n =>
    price [m.W (by decide) n,m.charge,gap_bound h,h.W,finer h,hw,dw_nonneg]

end

variable [Aperture] [Vista] [Bell] [AlmanacTables] [Rider] [Cash]
variable {p : Ground} (hp : p.OK) {i b w} (h : Event p.toProvince i b w)
include hp h

theorem credit {t k} (f : Fees t i b.slip w k 3) : Credit b w k t :=
  let a := Cash.audit (s := ⟨i,b,w⟩) hp h
  covers a.capital h.nonneg (a.means f)

theorem lives : p.Lives b w := by
  have a := Cash.audit (s := ⟨i,b,w⟩) hp h
  have c : Capital b.slip := a.capital
  have m := credit hp h (.inl (a.base .full _))
  have t : 1e90 * (fare w + b.slip.dialPrices.Δ + b.slip.dialPrices.W) <
      b.slip.year.charge := lt_of_lt_of_le m.toll m.upper
  have f : 0 ≤ fare w := wear_nonneg.trans (wear_le h.nonneg)
  have g : 0 < b.slip.dialPrices.Δ := by price [gap_bound c,dw_nonneg]
  exact {
    d := hp.conditions.coins.d
    nonneg := h.nonneg
    models := h.taut.width.lifts
    hall := by rw [← h.hall]; exact h.edition.link
    leaflet := c.leaflet
    year := h.edition.date.leaflet
    dial := a.dial
    gap := gap_bound c
    W := by price [c.W,g]
    charge := by price [t,f,c.W,g]
    pitch i := by price [c.pitch i,t,f,c.W,g]
  }

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
