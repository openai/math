module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon.Annum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Equatorial motion rates

More preparatory estimates, after `Annum`.

* Turning lantern earnings into sharp collar control for the
  equatorial inverse (`breezy`). Note that the spatial width
  requested by the vane has higher fee than when buying the
  lantern profile. We use the bought width to pay holomorphy
  but can follow the precision of even the finer motion with
  just the elementary geometry (`LitDay.land`).
* Comparing the depth from one year to the next.
* Basic payment involving the harmonic adjustment `floorE`, given
  the tax price. In particular: it pays movement on sharp profiles;
  we also give the standalone version of the motion estimates for
  this depth/width pair (`floorD_uniform`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section

open Ultra ZoomCalc

open Silo Stage Lantern Room Room.Zones DSL Stave

open Drizzle (Profile)

variable [Zoom]

private lemma cart_arc [ElemTheory] (σ : K) {z : K → KV 4} (hz : Arc z)
    (turn : ∀ t ∈ delta, Price 0 (z t 1 - z 0 1))
    (lat : ∀ t ∈ delta, Price 0 (z t 3 - z 0 3)) :
    Arc (fun t => cart σ (z t)) := by
  have r := (Arc.const 3).add ((Arc.const σ).mul (hz.apply 2))
  intro i
  fin_cases i
  · exact hz.apply 0
  · exact r.mul (((hz.apply 3).cos lat).mul ((hz.apply 1).cos turn))
  · exact r.mul (((hz.apply 3).cos lat).mul ((hz.apply 1).sin turn))
  · exact r.mul ((hz.apply 3).sin lat)

variable [Request] [Design] [Forecast] [Block] [Tube] [Grain]
variable {dw : ℝ} {μ : K} {b : Brochure} {P : Profile} {e : Bool} {i : Stick}

namespace LitDay

/-- Pulling a Cartesian arc through an accessible profile. -/
lemma arc_root [GenericTheory] [ElemTheory] [Drizzle.Theory] (day : LitDay i dw μ b)
    (k : Access i dw μ b P) {v : K → K} {z q : K → KV 4}
    (warm₀ : warm i b e (v 0) (q 0))
    (run : ∀ t ∈ delta, (bulb i b e (v t)).run (q t) = z t)
    (mv : ∀ t ∈ delta, Moves P (v 0) (q 0) (v t) (q t))
    (mz : ∀ t ∈ delta, Moves P (v 0) (z 0) (v t) (z t))
    (hv : Arc v) (hz : Arc z) :
    Arc q := by
  let a (t) : Heel.Step := (v t, enc b.hall.s e (q t))
  have h : Heated i b e (a 0) := by
    unfold Heated a
    rw [day.toSeason.decode]
    exact warm₀
  have pay := day.trust h k
  have m (t) (ht : t ∈ delta) : P.run (ruler b.hall.s e) (a 0) (a t) :=
    (run_enc day.coins.s.ne_zero).mpr (mv t ht)
  have post : Arc (fun t => Drizzle.post (pose i b e) (a t)) := by
    have cart := cart_arc b.hall.s hz
      (fun t ht => ((mz t ht).turn.mono k.sharp.valid.j).price)
      (fun t ht => ((mz t ht).aff.mono k.sharp.valid.t).price)
    refine (hv.pair cart).congr fun t ht => Prod.ext rfl ?_
    have w := h.box day.coins.s.ne_zero k.sharp.valid (m t ht)
    change Bridge.cart _ (z t) = pose _ _ _ _
    rw [day.pose_eq w, show decode b e (a t) = q t from day.toSeason.decode .., ← run t ht]
  obtain ⟨r, hr, root⟩ := pay.pull post (fun _ ht => pay.bij.mapsTo (m _ ht))
  have ha : Arc a :=
    hr.congr fun t ht => pay.bij.injOn (root _ ht).1 (m _ ht) (root _ ht).2
  exact (dec_arc b.hall.s e ha.snd).congr fun _ _ => day.toSeason.decode ..

/-- Inverse to `drive`, just using a baseline. -/
lemma land [GenericTheory] (day : LitDay i dw μ b) (p : Basic dw b P)
    {v w : K} {q r x y : KV 4} (hq : q ∈ i.plate.slab 0) (hr : r ∈ i.plate.slab 0)
    (hx : (bulb i b e v).run q = x) (hy : (bulb i b e w).run r = y)
    (mv : Moves P v x w y) : Moves P v q w r := by
  have h : High P.T (r - shift (y 0-x 0) (y 1-x 1) q) := by
    rw [day.drift_iff (e:=e) (v:=v) (w:=w) p.cost _ hq hr, hx, hy, high_pi_iff]
    · intro j
      fin_cases j
      · simp [shift]
      · simp [shift]
      · exact mv.start
      · exact mv.aff
    intro l
    refine ⟨mv.spectator.mono p.valid.j, ?_, mv.turn.mono p.valid.j⟩
    have h := (mv.time.mono p.valid.j).div (p.late l)
    rwa [sub_zero, mul_div_cancel_left₀ _ (p.late l).ne_zero] at h
  refine ⟨mv.spectator, ?_, ?_, h.apply 2, h.apply 3⟩
  · have k : High P.J (r 0 - (q 0 + _)) := (h.apply 0).mono P.J_le_T
    rw [← sub_sub] at k
    have n := p.valid.mu.mul_high k
    rw [zero_add] at n
    simpa only [← mul_add, sub_add_cancel] using n.add mv.time
  · have k : High P.J (r 1 - (q 1 + _)) := (h.apply 1).mono P.J_le_T
    rw [← sub_sub] at k
    simpa only [sub_add_cancel] using k.add mv.turn

end LitDay

open Wind

lemma breezy [GenericTheory] [ElemTheory] [Drizzle.Theory]
    (plate : i.plate = .eq) {c : Coupon} {τ tax}
    (day : LitDay i c.dw μ c.z)
    (sun : AblazeOn i c.z (sunbeam c.dw c.z.hall.s μ))
    (bank : ∀ v z, (vane i c μ τ tax).Collar z →
      Bank i c.z v z ∧ warm i c.z false v (foot i c.z v z)) :
    Breezy (vane i c μ τ tax) := by
  intro v z hv hz motion
  let b := vane i c μ τ tax
  let q (t) := foot i c.z (v t) (z t)
  let P := Profile.wind ⟨c.z.hall.s, b.spatialFee⟩ ⟨b.hubFee, μ⟩
  let Q := sunbeam c.dw c.z.hall.s μ
  have le : feeSpace c.dw ≤ b.spatialFee := by
    change _ ≤ c.dw * (T.sVal + s 272.6)
    unfold feeSpace
    eprice [day.toSeason.dw_nn]
  have t : P.T = b.spatialFee := max_eq_left (day.toSeason.angles.2.trans le)
  have p : Basic c.dw c.z P := by
    refine ⟨⟨day.toSeason.angles.1, day.toSeason.spin, day.coins.s.ne_zero, day.price⟩,
      rfl, ?_, day.late⟩
    rw [t]
    change c.dw * _ ≤ _
    eprice [day.toSeason.dw_nn]
  have k (s) (hs : s ∈ delta) := bank (v s) (z s) (motion s hs).1
  have z₀ : (0:K) ∈ delta := zero_mem_delta
  have run (s) (hs : s ∈ delta) := (k _ hs).1.run
  have slab (s) (hs : s ∈ delta) : q s ∈ i.plate.slab 0 := plate.symm ▸ (k _ hs).1.slab
  have mz (s) (hs : s ∈ delta) : Moves P (v 0) (z 0) (v s) (z s) := by
    obtain ⟨a,c,d,e,f⟩ := (motion s hs).2
    exact ⟨a,c,d,e.mono t.le,f.mono t.le⟩
  have mv (s) (hs : s ∈ delta) : Moves P (v 0) (q 0) (v s) (q s) :=
    day.land p (slab _ z₀) (slab _ hs) (run _ z₀) (run _ hs) (mz _ hs)
  constructor
  · have le : Q.T ≤ P.T := day.toSeason.sun_T.le.trans (le.trans t.ge)
    have mono {v q w r} (h : Moves P v q w r) : Moves Q v q w r :=
      ⟨h.spectator,h.time,h.turn,h.start.mono le,h.aff.mono le⟩
    have arc : Arc q :=
      day.arc_root (day.toSeason.access_sun sun) (k _ z₀).2 run
        (fun _ h => mono (mv _ h)) (fun _ h => mono (mz _ h)) hv hz
    exact fun j => arc.apply j.castSucc
  · intro s hs
    exact ⟨(mv _ hs).time, (mv _ hs).turn, (mv _ hs).start.mono t.ge⟩

end

open Ultra ZoomCalc Silo Stage Lantern Room Room.Zones

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-! ## Evolution of equatorial edits -/

/-- Pair of seasons linked by change of year. -/
structure Evolving (dw : ℝ) (μ : K) (y z : Brochure) : Prop where
  left : Season dw μ y
  right : Season dw μ z
  change : Change y z
  lace : y.slip.Interlace z.slip
  first : y.slip.age = 0 → y.slip.fee.wide = s 274

lemma evolving [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
    [Forecast.Ready] {p : Province} {g : Ensemble}
    (hp : p.OK) (hg : g.OK p) (e : g.pair) :
    Evolving Calendar.dw Calendar.slow g.y.b g.z.b := by
  obtain ⟨i, _, ch⟩ := hg.pair e
  refine ⟨season hp hg.y, season hp hg.z, ch, lace hp hg e, ?_⟩
  rw [hg.y.edition.slip, i]
  intro a
  have := hp.compact
  have y : Calendar.yr 0 = 0 := by have := Calendar.yr_age Calendar.today; omega
  simpa [y] using Calendar.fee_wide_mild hp.main Calendar.today.next (by omega)

variable {dw : ℝ} {μ : K} {y z b : Brochure}
variable {v w : K} {q r : KV 4}

lemma Season.high_error [GenericTheory] (sd : Season dw μ b)
    {l} (lt : l < dw * s 288) (v q) :
    High l (floorD b v q - (0.24 - q 2)) ∧ High l (offset b v q) := by
  have lt' : l < dw * s 800 := by eprice [lt,sd.dw_nn]
  refine ⟨?_, (sd.offset_price ..).high lt'⟩
  exact (((sd.coins.d.pow (s 288)).price.high lt).add
    (sd.coins.m.price.high lt')).of_abs_le
      ((sd.floorD_approx ..).trans (le_abs_self _))

namespace Evolving

variable (h : Evolving dw μ y z)
include h

lemma drift [GenericTheory] (v q) :
    High y.slip.fee.wide (floorD z v q - floorD y v q) ∧
    High y.slip.fee.wide (offset z v q - offset y v q) := by
  by_cases a : y.slip.age = 0
  · have lt : y.slip.fee.wide < dw * s 288 := by eprice [h.first a,h.left.age a]
    obtain ⟨d,n⟩ := h.right.high_error lt v q
    obtain ⟨f,m⟩ := h.left.high_error lt v q
    exact ⟨d.sub_trans f.sub_symm, n.sub m⟩
  unfold floorD offset
  rw [h.change.graze a v]
  simp

lemma compare [GenericTheory] [IntegrationTheory] [ArcTheory]
    (vw : High y.slip.fee.wide (w-v)) (step : High y.slip.fee.wide (r-q)) :
    High y.slip.fee.wide (floorD z w r - floorD y v q) ∧
    High y.slip.fee.wide (offset z w r - offset y v q) :=
  have m := h.right.shift_high vw step
  have n := h.drift v q
  ⟨m.1.sub_trans n.1, m.2.sub_trans n.2⟩

lemma newer : y.slip.fee.wide < z.slip.fee.wide := by
  rw [← h.lace.past_fee]
  eprice [h.right.card.order,h.right.card.past_wide]

end Evolving

/-- Against even next year's wide fee. -/
lemma Evolving.cost (h : Evolving dw μ y z) :
    z.slip.fee.wide < Lantern.depth y := by
  unfold Lantern.depth
  eprice [h.lace.wide_narrow,h.left.card.bound,h.left.card.motion.1,y.slip.pos]

lemma LitDay.year_iff [Tube] [Grain] {i : Stick} {e}
    (day : LitDay i dw μ z) (ab : Abides i y z)
    (hq : q ∈ i.plate.slab 0) (hr : r ∈ i.plate.slab 0)
    {l} (lt : l < Lantern.depth y) :
    High l (r-q) ↔
    High l ((bulb i z e v).run r - (bulb i y e v).run q) := by
  rw [day.nearby e v hr hq]
  have k := (ab.run e v hq).high lt
  exact ⟨fun h => h.sub_trans k, fun h => h.sub_trans k.sub_symm⟩

/-! ## Width at bridge top

The harmonic term in the width is a discounted adjustment when
there is an offset already at the preceding width. The important
estimate here:

* it pays even for measuring by the simpler `wide + tax * offset`,
  when offset is no larger than order of preceding width;
* it always costs little relative to the preceding width
  (no matter what the offset).
-/

structure Taxed (b : Brochure) (t : K) : Prop where
  pos : 0 < t
  exact_price : ExactPrice ((s 260 : ℝ) / s 800 * b.slip.fee.past) t

abbrev charge (w p t a : K) := w + t * p * a / (p + a)

abbrev floorE (b : Brochure) (t v : K) (q : KV 4) :=
  charge b.slip.width.wide b.slip.width.past t (offset b v q)

namespace charge
open scoped KArith

omit [Request] [Design] [Forecast] [Block]
variable {w p t a c : K}
variable (hp : 0 < p) (ht : 0 < t) (ha : 0 ≤ a)
include hp ht ha

lemma le : w ≤ charge w p t a :=
  le_add_of_nonneg_right (by positivity)

lemma past : charge w p t a ≤ w + t*p := by
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) (by positivity)

lemma extra : charge w p t a ≤ w + t*a := by
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by positivity), mul_right_comm t p]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (by positivity)

lemma pays (hw : 0 ≤ w) (h : a ≤ 99*p) : w + t*a ≤ 100 * charge w p t a := by
  rw [charge, mul_add]
  apply add_le_add (by karith [hw])
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ t * a * (100*p) := mul_le_mul_of_nonneg_left (by karith [h]) (by positivity)
    _ = _ := by ring

omit ht in
lemma sub (hc : 0 ≤ c) :
    charge w p t c - charge w p t a =
      t * (p/(p+c)) * (p/(p+a)) * (c-a) := by
  rw [charge, charge, add_sub_add_left_eq_sub]
  field_simp
  ring

lemma lip (hc : 0 ≤ c) :
    |charge w p t c - charge w p t a| ≤ t * |c-a| := by
  rw [sub hp ha hc, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_assoc]
  apply mul_le_of_le_one_right ht.le
  exact (mul_le_of_le_one_left
    (by positivity)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right hc))).trans ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right ha))

lemma relative (hc : 0 ≤ c) (hw : 0 < w)
    {e} (he : High 0 e) (ce : c = a * (1+e)) :
    High 0 ((charge w p t c - charge w p t a) / charge w p t a) := by
  have q : charge w p t c - charge w p t a =
      (t*p*a/(p+a)) * (p/(p+c)) * e := by
    rw [sub hp ha hc, show c-a = a*e by rw [ce]; ring]
    ring
  have pos : 0 < charge w p t a := hw.trans_le (le hp ht ha)
  rw [q]
  exact he.of_abs_le <| by
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm |e|, abs_mul,
      abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_trans _ (le_add_of_nonneg_left hw.le)
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right hc))

end charge

omit [Request] [Design] [Forecast] [Block] in
lemma arc_ratio [ArcTheory] {f g : K → K} (hf : Arc f) (hg : Arc g)
    {d : K} (hd : d ≠ 0) (rel : ∀ t ∈ delta, High 0 ((g t - d) / d)) :
    Arc (fun t => f t / g t) := by
  have k (t) (ht : t ∈ delta) : ExactPrice 0 (g t * d⁻¹) := by
    have h := rel t ht
    rw [sub_div,div_self hd,div_eq_mul_inv] at h
    zprice [h]
  have h := (hf.mul (.const d⁻¹)).div (hg.mul (.const d⁻¹))
    (fun t ht => (k _ ht).price) (k _ zero_mem_delta).low
  exact h.congr fun _ _ => mul_div_mul_right _ _ (inv_ne_zero hd)

omit [Request] [Design] [Forecast] [Block] in
lemma charge.arc [ArcTheory] {w p t d : K} (hp : 0 < p) (hd : 0 ≤ d)
    {a : K → K} (ha : Arc a)
    (rel : ∀ x ∈ delta, ∃ e, High 0 e ∧ a x = d * (1 + e)) :
    Arc (fun x => charge w p t (a x)) := by
  refine (Arc.const _).add (arc_ratio ((Arc.const _).mul ha) ((Arc.const _).add ha)
    (add_pos_of_pos_of_nonneg hp hd).ne' (fun x hx => ?_))
  obtain ⟨e,h,k⟩ := rel x hx
  rw [add_sub_add_left_eq_sub,k,mul_add,mul_one,add_sub_cancel_left]
  zprice +sign [hp,hd,h]

namespace Season

variable (sd : Season dw μ b) {t : K} (tax : Taxed b t)
include sd tax

lemma tax_high : High 0 t :=
  tax.exact_price.price.high (by
    exact mul_pos (by eprice []) sd.card.past_pos)

lemma floorE_ge (v q) : b.slip.width.wide ≤ floorE b t v q :=
  charge.le sd.card.stamps.past.pos tax.pos (sd.offset_nonneg ..)

lemma floorE_pos (v q) : 0 < floorE b t v q :=
  sd.card.stamps.wide.pos.trans_le (sd.floorE_ge tax ..)

lemma floorE_le (v q) : floorE b t v q ≤ b.slip.width.wide + offset b v q := by
  have ht : t ≤ 1 := by
    simpa [abs_of_pos tax.pos] using ((sd.tax_high tax).abs_lt ExactPrice.one.low).le
  exact (charge.extra sd.card.stamps.past.pos tax.pos (sd.offset_nonneg ..)).trans
    (add_le_add le_rfl (mul_le_of_le_one_left (sd.offset_nonneg ..) ht))

lemma floorE_low (v q) : Low b.slip.fee.wide (floorE b t v q) := by
  apply sd.card.stamps.wide.low.of_abs_le
  rw [abs_of_pos sd.card.stamps.wide.pos]
  exact (sd.floorE_ge tax ..).trans (le_abs_self _)

lemma floorE_high (v q) : High b.slip.fee.past (floorE b t v q) := by
  have hw := sd.card.stamps.wide.price.high
    (show b.slip.fee.past < _ from by eprice [sd.card.order,sd.card.past_wide])
  have h := (sd.tax_high tax).mul_price sd.card.stamps.past.price
  rw [zero_add] at h
  apply (hw.add h).of_abs_le
  rw [abs_of_pos (sd.floorE_pos tax ..)]
  exact (charge.past sd.card.stamps.past.pos tax.pos (sd.offset_nonneg ..)).trans (le_abs_self _)

lemma floorE_lip (v q w r) :
    |floorE b t w r - floorE b t v q| ≤ t * |offset b w r - offset b v q| :=
  charge.lip sd.card.stamps.past.pos tax.pos (sd.offset_nonneg ..) (sd.offset_nonneg ..)

lemma floorE_relative
    (h : ∃ e, High 0 e ∧ offset b w r = offset b v q * (1+e)) :
    High 0 ((floorE b t w r - floorE b t v q) / floorE b t v q) :=
  let ⟨_,e,k⟩ := h
  charge.relative sd.card.stamps.past.pos tax.pos (sd.offset_nonneg ..)
    (sd.offset_nonneg ..) sd.card.stamps.wide.pos e k

lemma floorE_dawn [GenericTheory] (a : b.slip.age = 0) (v q w r) :
    High 0 ((floorE b t w r - floorE b t v q) / floorE b t v q) := by
  have d (x y) : High b.slip.fee.wide (offset b x y) :=
    (sd.offset_price ..).high (by eprice [sd.cheap_wide a,sd.age a])
  have p := (sd.tax_high tax).price.mul_high ((d w r).sub (d v q)).abs
  rw [zero_add] at p
  have s := p.of_abs_le ((sd.floorE_lip tax ..).trans (le_abs_self _))
  simpa using s.div (sd.floorE_low tax v q)

variable {P : Drizzle.Profile}

lemma floorE_moves (h : Sharp dw μ b P) (mv : Moves P v q w r) :
    High 0 ((floorE b t w r - floorE b t v q) / floorE b t v q) :=
  sd.floorE_relative tax (sd.relative h mv)

omit tax in
lemma floorE_arc [ArcTheory] (h : Sharp dw μ b P)
    {w : K → K} {r : K → KV 4} (hw : Arc w) (hr : Arc r)
    (mv : ∀ x ∈ delta, Moves P v q (w x) (r x)) :
    Arc (fun x => floorE b t (w x) (r x)) :=
  charge.arc sd.card.stamps.past.pos (sd.offset_nonneg ..) (sd.arc h hw hr mv).2
    (fun _ hx => sd.relative h (mv _ hx))

end Season

namespace Season
/-! ## Isotropic versions -/

variable (sd : Season dw μ b)
include sd

open Drizzle (Profile)

lemma pace {l} (k : feeSpace dw ≤ l) :
    Sharp dw μ b (.pace ⟨b.hall.s,l⟩) where
  valid := ⟨sd.angles.1.trans (sd.angles.2.trans k), sd.spin, sd.coins.s.ne_zero, .one⟩
  scale := rfl
  dial := le_trans (by unfold feeSpace; eprice [sd.dw_nn]) k
  clock := by
    intro t j ht
    rw [Profile.μ, one_mul] at ht
    simpa only [zero_add] using sd.price.mul_high ht
  angular := le_add_of_nonneg_left (by eprice [sd.dw_nn])
  either := Or.inl ⟨sd.angles.2.trans k,k⟩

omit sd [Request] [Design] [Forecast] [Block] in
lemma walks {l σ} (vw : High l (w-v)) (step : High l (r-q)) :
    Moves (.pace ⟨σ,l⟩) v q w r :=
  ⟨vw, by rw [Profile.μ, one_mul]; exact step.apply 0, step.apply 1, step.apply 2, step.apply 3⟩

lemma floorE_step {l t} (tax : Taxed b t) (k : feeSpace dw ≤ l)
    (vw : High l (w-v)) (step : High l (r-q)) :
    High 0 ((floorE b t w r - floorE b t v q) / floorE b t v q) :=
  sd.floorE_moves tax (sd.pace k) (walks vw step)

open Function

lemma lifts :
    Lifts (uncurry (floorD b)) ∧ Lifts (uncurry (offset b)) := by
  have p : Lifts (id : K × KV 4 → _) := LiftsOn.id
  have q : Lifts (uncurry (query μ)) := by
    apply LiftsOn.pi; intro i; fin_cases i
    · exact p.fst
    · exact (LiftsOn.const μ).mul (p.snd.apply 0)
    · exact p.snd.apply 1
    · exact p.snd.apply 2
  have e := sd.fair.lifts.comp q (fun _ _ => trivial)
  unfold uncurry
  simp_rw [sd.floorD_eq, ← sd.bias_query]
  exact ⟨(e.fst.add ((LiftsOn.const _).sub (p.snd.apply 2))).sub e.snd.snd,e.snd.snd⟩

lemma floorD_uniform : UniformZ (feeSpace dw) (uncurry (floorD b)) where
  lifts := sd.lifts.1
  hol _ _ hp h := (sd.arc (sd.pace le_rfl) hp.fst hp.snd fun _ k =>
    walks (mem_disc.mp (h k)).fst (mem_disc.mp (h k)).snd).1

lemma floorE_uniform [ArcTheory] (t) : UniformZ (feeSpace dw) (uncurry (floorE b t)) where
  lifts :=
    (LiftsOn.const _).add
      (((LiftsOn.const _).mul sd.lifts.2).div ((LiftsOn.const _).add sd.lifts.2)
        (fun _ _ => (add_pos_of_pos_of_nonneg sd.card.stamps.past.pos (sd.offset_nonneg ..)).ne'))
  hol _ _ hp h := sd.floorE_arc (sd.pace le_rfl) hp.fst hp.snd fun _ k =>
    walks (mem_disc.mp (h k)).fst (mem_disc.mp (h k)).snd

end Season

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Aeon
