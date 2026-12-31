module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineAuroraShowtime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Seat geometry for the annual show

First part of the geometry theory of `Showtime`. Given an atlas
record, or just the geometric hypotheses (`Rig`), we want to
derive the Geometry package. This file establishes:

* geometry of the pocket chart and lit region (`Aperture`),
* cell localization by angle and pulse slot (`Atlas.Seating`),
* recognition of occupied slots (`Jar.Seating`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Reading the pocket coordinates

Conversion of chart equivalence to pocket-coordinate deck equivalence.
Descending lifts through a surjective chart. Used for the aperture limit.
-/

section
namespace Curtain

open ZoomCalc T.Glide Ultra

variable [Zoom] {b : Ann K} {w : ℝ} {p q : KV 4}

theorem chart_eq (h : b.Regular w) (p₀ : p ∈ b.pocketBand) (q₀ : q ∈ b.pocketBand) :
    b.pocketChart p = b.pocketChart q ↔
    p 0 = q 0 ∧ Turn (b.pocketUnit * (p 1 - q 1) / 3) ∧
    p 2 = q 2 ∧ Turn ((p 3 - q 3) / b.a) := by
  refine (h.chart_eq (q := b.pocket p) (r := b.pocket q) p₀ q₀).trans ?_
  change
    (_ * b.red - _ * b.red = 0 ∧ Turn (_ / 3 - _ / 3) ∧
      (b.pdag + _ - (b.pdag + _) = 0) ∧ Turn _) ↔ _
  rw [sub_eq_zero, mul_left_inj' h.red_pos.ne', mul_left_inj' h.pocketUnit_pos.ne',
    ← sub_div, ← sub_mul, mul_comm _ b.pocketUnit,
    sub_eq_zero, add_right_inj, div_left_inj' h.a.pos.ne', sub_div]
  rfl

theorem lifts_level (h : b.Regular w) : Lifts b.level :=
  (LiftsOn.const _).mul (h.pitch_lifts.sub (.const _))

theorem lifts_chart (h : b.Regular w) : LiftsOn b.pocketChart b.pocketBand := by
  have L : Lifts b.pocket := by
    unfold Ann.pocket
    simp only [Ann.atDepth, div_eq_mul_inv]
    refine .pi fun i => ?_
    fin_cases i
    · exact ((LiftsOn.id.apply 0).mul (.const _)).mul (.const _)
    · exact ((LiftsOn.id.apply 1).mul (.const _)).mul (.const _)
    · exact (LiftsOn.const _).add ((LiftsOn.id.apply 2).mul (.const _))
    · exact (LiftsOn.id.apply 3).mul (.const _)
  exact h.chart_reg.lifts.comp (L.restrict _) (fun _ h => h)

theorem band (h : b.pocket p ∈ b.band) : p ∈ b.pocketBand := h

/-- Descend through a chart on a part of the tube. -/
theorem descent {A R B S : Type} [Reps A R] [Reps B S] [Geo.Locate]
    (h : b.Regular w) {U : Set (A × KV 4)} {f : A × KV 4 → B}
    (tube : ∀ z ∈ U, z.2 ∈ b.tube)
    (L : LiftsOn (fun z => f (z.1, b.pocketChart z.2))
        {z : A × KV 4 | z.2 ∈ b.pocketBand ∧ (z.1, b.pocketChart z.2) ∈ U}) : LiftsOn f U := by
  obtain ⟨r, hr⟩ := h.toRegular.exists_reader
  have up : Lifts b.unpocket := by
    unfold Ann.unpocket
    simp only [Ann.x, div_eq_mul_inv]
    refine .pi fun i => ?_
    fin_cases i
    · exact ((LiftsOn.id.apply 0).mul (.const _)).mul (.const _)
    · exact ((LiftsOn.id.apply 1).mul (.const _)).mul (.const _)
    · exact (LiftsOn.const _).mul ((LiftsOn.id.apply 2).sub (.const _))
    · exact (LiftsOn.id.apply 3).mul (.const _)
  refine ⟨fun x => L.model (x.1, up.model (r x.2)), fun z hz x hx => ?_⟩
  obtain ⟨q, hq, eq, y⟩ := hr _ (tube z hz) hx.snd
  have : ∃ p ∈ b.pocketBand, b.pocketChart p = z.2 ∧ Reads p (up.model (r x.2)) := by
    refine ⟨_, ?_, (congrArg b.chart (h.pocket_unpocket _)).trans eq, up.models.reads_univ y⟩
    apply band
    rwa [h.pocket_unpocket]
  obtain ⟨p, hu, eq, ry⟩ := this
  have e : (z.1, b.pocketChart p) = z := Prod.ext rfl eq
  exact e ▸ L.models (a := (z.1, p)) ⟨hu, e.symm ▸ hz⟩ (hx.fst.pair ry)

end Curtain
end

/-!
## Fractional part and nearest distances

Fractional part lifts away from its seam. For detection, use absolute
nearest distance instead. Though representatives at the seam may change
their integer reading, this absolute distance lifts there as well.
-/

section

open ZoomCalc Ultra

variable [Zoom]

def wrap (x : K) := x - x.floor

namespace wrap

theorem int (x : K) : IntK (x - wrap x) := by
  simpa only [wrap, sub_sub_cancel] using IntK.floor x

theorem range (x : K) : wrap x ∈ Set.Ico 0 1 :=
  ⟨sub_nonneg.mpr x.floor_le, sub_lt_iff_lt_add'.mpr x.lt_floor_add_one⟩

theorem eq {x y : K} (hi : IntK (x-y)) (hy : y ∈ Set.Ico 0 1) : wrap x = y := by
  have hle := hi.le_floor_iff.mpr (sub_le_self x hy.1)
  have hlt : x.floor < (x-y)+1 := x.floor_le.trans_lt (sub_lt_iff_lt_add'.mp (by simpa using hy.2))
  exact sub_eq_iff_eq_add'.mpr (by
    rcases hle.eq_or_lt with h | h
    · exact sub_eq_iff_eq_add.mp h
    · exact (hlt.not_ge (hi.add_one_le (.floor _) h)).elim)

theorem eq_wrap {x y : K} (hi : IntK (x-y)) : wrap x = wrap y :=
  eq (by simpa using hi.add (int y)) (range y)

private theorem reads {x : K} {z : Hy ℝ} (h : Reads x z) :
    Reads (wrap x) (Int.fract z) ∨ (wrap x = 0 ∧ Reads (1 : K) (Int.fract z)) := by
  have m : Moderate (Int.fract z) :=
    (Moderate.const 1).of_bound (.of_le (.of_forall (Int.fract_nonneg _))
      (.of_forall (Int.fract_lt_one _).le))
  obtain ⟨a, r⟩ := m.exists_value
  have h0 := Reads.zero.le r (.of_forall (Int.fract_nonneg _))
  have h1 := r.le Reads.one (.of_forall (Int.fract_lt_one _).le)
  have hi : IntK (x-a) := ⟨⌊z⌋, (h.sub r).congr (.of_forall (Int.self_sub_fract _))⟩
  rcases h1.eq_or_lt with rfl | h1
  · exact .inr ⟨eq (by simpa using hi.add .one) (Set.left_mem_Ico.mpr zero_lt_one), r⟩
  · exact .inl ((eq hi ⟨h0, h1⟩).symm ▸ r)

theorem lifts : LiftsOn wrap {x | wrap x ≠ 0} :=
  ⟨Int.fract, fun _ hx _ r => (reads r).resolve_right (fun h => hx h.1)⟩

/-- Postcomposition hiding the seam. -/
theorem lifts_post {A R B S : Type} [Reps A R] [Reps B S] {U : Set A}
    {x : A → K} (hx : LiftsOn x U) (g : A → K → B)
    (hg : LiftsOn (Function.uncurry g) (U ×ˢ Set.univ)) (period : ∀ a ∈ U, g a 0 = g a 1) :
    LiftsOn (fun a => g a (wrap (x a))) U := by
  refine ⟨fun z => hg.model (z, Int.fract (hx.model z)), fun a ha z rz => ?_⟩
  rcases reads (hx.models ha rz) with r | ⟨h, r⟩
  · exact hg.models ⟨ha, trivial⟩ (rz.pair r)
  · dsimp only
    rw [h, period _ ha]
    exact hg.models ⟨ha, trivial⟩ (rz.pair r)

/-- Absolute nearer-half distance lifts. -/
theorem lifts_half : Lifts (fun x => |wrap x - 1/2|) :=
  lifts_post .id (fun _ y => |y - 1/2|) ((LiftsOn.id.snd.sub (.const _)).abs)
    (fun _ _ => by rw [abs_eq_abs]; exact .inr (by ring))

theorem lifts_clip {A R : Type} [Reps A R] {U : Set A}
    {x p : A → K} (hx : LiftsOn x U) (hp : LiftsOn p U) {d : K}
    (mid : ∀ a ∈ U, d ≤ p a ∧ d ≤ 1 - p a) :
    LiftsOn (fun a => min |wrap (x a) - p a| d) U := by
  refine lifts_post hx (fun a y => min |y - p a| d)
    (((LiftsOn.id.snd.sub (hp.comp (.fst .id) (fun _ h => h.1))).abs).min (.const _))
    (fun a ha => ?_)
  obtain ⟨l, r⟩ := mid a ha
  rw [zero_sub, abs_neg, min_eq_right (l.trans (le_abs_self _)),
    min_eq_right (r.trans (le_abs_self _))]

variable {A R : Type} [Reps A R] {U : Set A}
    {x p : A → K} (hx : LiftsOn x U) (hp : LiftsOn p U) {d : K}
    (mid : ∀ a ∈ U, d ≤ p a ∧ d ≤ 1 - p a) (hd : 0 ≤ d) (ld : Low 0 d)
include hx hp mid hd ld

theorem in_clip {r : ℝ} (hr : 0 ≤ r) : DetectOn U (fun a => High r (wrap (x a) - p a)) := by
  refine (DetectOn.highK (lifts_clip hx hp mid) r).congr fun a _ => ?_
  rcases le_total |wrap (x a) - p a| d with l|l
  · rw [min_eq_left l, high_abs_iff]
  · rw [min_eq_right l]
    exact iff_of_false (ld.mono hr)
      (fun h => (h.abs_lt (ld.mono hr)).not_ge (by rwa [abs_of_nonneg hd]))

theorem out_clip {r : ℝ} (hr : 0 < r) :
    DetectOn U (fun a => ¬Price r (wrap (x a) - p a)) := by
  refine (DetectOn.not_priceK (lifts_clip hx hp mid) r).congr fun a _ => not_congr ?_
  rcases le_total |wrap (x a) - p a| d with l|l
  · rw [min_eq_left l, price_abs_iff]
  · rw [min_eq_right l]
    exact iff_of_false (fun h => ld (h.high hr))
      (fun h => ((h.high hr).abs_lt ld).not_ge (by rwa [abs_of_nonneg hd]))

end wrap
end

open scoped KArith

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

/-!
## Assumptions for show geometry

Keep the parts of the atlas record actually used in this development,
away in particular from the details of the probe assays. Record the
exponent comparisons we'll need.
-/

section

/-- The physical geometric hypotheses from the atlas record. -/
structure Rig (a : Atlas b) : Prop extends a.Venue where
  ready : b.Ready
  tariff : a.Tariff
  meter : a.Meter
  view : a.View
  gap {c j} : a.works c j → a.Gap c j

theorem Rig.of_record [FrameTheory] {r} {s : Sprite b r} {o tests}
    (h : a.Record s o tests) : Rig a :=
  { h with }

namespace Rig
variable (h : Rig a)
include h

theorem d : 0 < b.d := h.tariff.d
theorem small_w : 10^8 * b.w < b.d := h.clear.small
theorem regular : b.ann.Regular b.w := h.ready.regular

end Rig

namespace Rates
open scoped XPay
variable (b : Book)

-- Relevant aperture and ambient width prices, written here
-- without their small/large factors.

abbrev zone := b.yr.nextDialPrices.W
abbrev slit := b.yr.nextDialPrices.Δ

theorem zone_lt : zone b < b.d := by
  have h := b.yr.nextLadder
  exact (lt_mul_of_one_lt_left h.W_pos (show (1:ℝ) < 1e12 by norm_num)).trans_le h.W_δ

theorem slit_lt : slit b < 0.8 * b.d := by
  simp only [slit, Slip.nextDialPrices, Dial.fees]
  xpay b.yr.pos []

theorem zone_wide : 3 * Book.fare b.yr < zone b := by
  unfold zone Book.fare Slip.nextDialPrices
  simp only [Dial.fees, Bool.false_eq_true, ↓reduceIte]
  xpay b.yr.pos []

theorem narrow_pos : 0 < b.narrow := by xpay b.yr.pos []

theorem narrow_le : b.narrow ≤ 0.2*b.d := by xpay b.yr.pos []

theorem band_clock : b.band + b.clock < b.narrow := by xpay b.yr.pos []

theorem clock_pos : 0 < b.clock := by xpay b.yr.pos []

theorem band_pos : 0 < b.band := by xpay b.yr.pos []

theorem blank_pos : 0 < b.blank := by xpay b.yr.pos []

theorem pad {w : Widths} {u} (m : w.Moderate b u) : 2*b.pad ≤ w.x := by
  refine le_trans ?_ m.x.1
  xpay b.yr.pos []

theorem pad_pos : 0 < 2*b.pad := by xpay b.yr.pos []

theorem pulse : 2*b.pulse ≤ b.blank := by xpay b.yr.pos []

theorem postage : b.postage < b.pulse/2 := by xpay b.yr.pos []

end Rates

end

/-!
## The aperture and lift descent

The floor and angular criteria in a shutter point are stable relative
to their scales. In particular one can go a short distance *towards*
larger depth. Here we show these criteria describe the corresponding
lit region in Cartesian coordinates. Joint lifts of expressions computed
in pocket coordinates will descend to lifts on ordinary spacetime when
supported on lit points or even more generally at the same depth scale.
-/

section

namespace Floor

omit [Request] [Design] [Forecast] in
private theorem bridge {x l : K} {c : ℝ} (hl : 0 ≤ l) (hc : c ≠ 0) :
    max (K.real c * l - x) 0 ≺ₖ₀ l ↔ Fuzzy (K.real c * l) x := by
  rw [klittle_base_iff, Fuzzy.lower hl hc]
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  have h : 0 ≤ K.real r := by simpa using K.real_strictMono.monotone hr.le
  rw [abs_of_nonneg hl, abs_of_nonneg (le_max_right ..), max_le_iff,
    and_iff_left (mul_nonneg h hl), map_sub, sub_mul, sub_le_comm]

theorem l_pos (b : Book) : 0 < b.dial.Ldiam :=
  b.yr.nextScale.Ldiam_pos

theorem l_price (b : Book) : ExactPrice (2*b.d) b.dial.Ldiam :=
  b.yr.nextScale.Ldiam

theorem base_pos (b : Book) : 0 < b.baseboard :=
  mul_pos (by norm_num) (l_pos b)

omit [Request] [Design] [Forecast] in
private theorem factor : K.real (1e-20) = 1e-20 := by norm_num [map_ofNat]

theorem base_low (b : Book) : Low (2*b.d) b.baseboard := by
  unfold Book.baseboard
  rw [← factor]
  simpa only [zero_add] using (ExactPrice.real (show (1e-20:ℝ) ≠ 0 by norm_num)).low.mul
    (l_price b).low

theorem iff (b : Book) {x : K} :
    max (b.baseboard - x) 0 ≺ₖ₀ b.dial.Ldiam ↔ Fuzzy b.baseboard x := by
  unfold Book.baseboard
  rw [← factor, bridge (l_pos b).le (by norm_num)]

end Floor

namespace Rig
open scoped RealArith
variable (h : Rig a)
include h

theorem shallow {x : K} (hx : High (2*b.w) x) :
    |x| ≤ b.ann.a*b.ann.quiet/2 := by
  have qa : Low b.w b.ann.quiet := by
    have q := h.regular.quiet
    simpa using q.inv.inv (inv_ne_zero q.pos.ne')
  have l := (h.tariff.a_low.mul qa).div (Price.ofNat 2) (by norm_num)
  rw [sub_zero, ← two_mul] at l
  have g := hx.abs_lt l
  rw [abs_of_pos (half_pos (mul_pos h.regular.a.pos h.regular.quiet.pos))] at g
  exact g.le

theorem tube {X} (p : High b.d (b.ann.level X)) : X ∈ b.ann.tube :=
  Door.tube h.regular (h.shallow (p.mono (by rarith [h.d, h.small_w])))

theorem wide : b.orifice ⊆ b.ann.pocketBand := fun _ hp =>
  Door.band h.regular (h.shallow (High.mono hp (by rarith [h.d, h.small_w])))

theorem shutter {p} (s : b.Shutter p) : p ∈ b.orifice :=
  s.depth.high (by rarith [h.d])

theorem level {p} (hp : p ∈ b.orifice) : b.ann.level (b.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular (h.wide hp)

omit h in
theorem halo {t y z} (ap : b.dial.Ap b.ann t y) (p : Price (0.8*b.d) (z-y)) :
    b.dial.Ap b.ann t z :=
  ap.perturb b.yr.nextScale.Δ_pos.le b.yr.nextScale.Δ.low (p.high (Rates.slit_lt b))

omit h in
theorem fuzzy {p q : KV 4} (s : b.Shutter p) (hq : Price (2*b.d) (q 2))
    (f : Fuzzy (p 2) (q 2)) (y : Price (0.8*b.d) (q 3-p 3)) : b.Shutter q :=
  ⟨halo s.ap y, hq, (Floor.iff b).mpr (((Floor.iff b).mp s.floor).trans f)⟩

omit h in
theorem depth {p} (s : b.Shutter p) :
    Fuzzy b.baseboard (p 2) ∧ 0 < p 2 ∧ Low (2*b.d) (p 2) :=
  have f := (Floor.iff b).mp s.floor
  ⟨f, f.pos (Floor.base_pos b), f.low (Floor.base_pos b).le (Floor.base_low b)⟩

theorem lit_iff (X) :
    b.Lit X ↔ b.dial.Admit b.ann 600 X ∧ Price (2*b.d) (b.ann.level X) ∧
      Fuzzy b.baseboard (b.ann.level X) := by
  constructor
  · rintro ⟨p, s, rfl⟩
    have hp := h.shutter s
    rw [h.level hp, Dial.admit_pocket h.regular (h.wide hp)]
    exact ⟨s.ap, s.depth, (depth s).1⟩
  · rintro ⟨u, v, w⟩
    obtain ⟨p, hp, rfl⟩ := Door.exists_pocket h.regular (h.tube (v.high (by rarith [h.d])))
    rw [Door.level_chart h.regular hp] at v w
    exact ⟨p, ⟨(Dial.admit_pocket h.regular hp).mp u, v, (Floor.iff b).mpr w⟩, rfl⟩

theorem shutter_iff {p} (hp : p ∈ b.orifice) :
    b.Lit (b.ann.pocketChart p) ↔ b.Shutter p := by
  refine ⟨?_, fun s => ⟨_, s, rfl⟩⟩
  rw [h.lit_iff, h.level hp, Dial.admit_pocket h.regular (h.wide hp)]
  exact fun ⟨u, v, w⟩ => ⟨u, v, (Floor.iff b).mpr w⟩

private theorem pocket_fly (v : KV 3) (p) :
    b.ann.pocket (b.fly v p) = slide (v 0) (v 1) (b.ann.pocket p) := by
  funext i
  fin_cases i
  · change (_ + _ / _ / _)*_*_ = _ + v 0
    rw [add_mul, add_mul, div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
      div_mul_cancel₀ _ h.regular.red_pos.ne']
    rfl
  · change (_ + _ * 3 / _) * _ / 3 = _ + v 1
    rw [add_mul, add_div, div_mul_cancel₀ _ h.regular.pocketUnit_pos.ne',
      mul_div_cancel_right₀ _ (by norm_num)]
    rfl
  · change b.ann.atDepth (_ + 0) = _ + 0
    rw [add_zero, add_zero]
    rfl
  · change (p 3 + 0) / _ = _ + 0
    rw [add_zero, add_zero]
    rfl

theorem fly {p} (hp : p ∈ b.orifice) (v) :
    b.ann.pocketChart (b.fly v p) = flight v (b.ann.pocketChart p) := by
  have hm : b.ann.pocket p ∈ b.ann.band := h.wide hp
  rw [Ann.pocketChart, Function.comp_apply, h.pocket_fly, h.regular.chart_slide hm]
  rfl

theorem aperture_descent [Geo.Locate] {A R B S : Type} [Reps A R] [Reps B S] [Zero B]
    {U : Set A} {f : A → KV 4 → B} :
    (∀ a ∈ U, ∀ X, f a X ≠ 0 → Price (1.9*b.d) (b.ann.level X)) →
    LiftsOn (fun z : A × KV 4 => f z.1 (b.ann.pocketChart z.2)) (U ×ˢ b.orifice) →
    LiftsOn (Function.uncurry f) (U ×ˢ Set.univ) := by
  intro supp L
  have lvl : LiftsOn (fun z : A × KV 4 => b.ann.level z.2) (U ×ˢ Set.univ) :=
    LiftsOn.id.snd.post (Curtain.lifts_level h.regular)
  refine .glue₂ (.highK lvl b.d) (.not_priceK lvl (1.9*b.d))
    (fun _ _ => or_iff_not_imp_left.mpr fun hn v => hn (v.high (by karith [h.d]))) ?_ ?_
  · refine Curtain.descent h.regular (fun _ hz => h.tube hz.2) (L.mono ?_)
    rintro ⟨a, p⟩ ⟨hp, ⟨ha, _⟩, v⟩
    refine ⟨ha, ?_⟩
    change High b.d (b.ann.level (b.ann.pocketChart p)) at v
    rw [Door.level_chart h.regular hp] at v
    exact v
  · refine (LiftsOn.const 0).congr fun z hz => ?_
    exact (not_ne_iff.mp (fun hf => hz.2 (supp _ hz.1.1 _ hf))).symm

theorem aperture [Geo.Locate] : b.Aperture where
  wide := h.wide
  shutter := h.shutter
  ap := halo
  level := h.level
  lit := h.shutter_iff
  lit_iff := h.lit_iff
  depth := depth
  fuzzy := fuzzy
  cart := (Curtain.lifts_chart h.regular).mono h.wide
  fly := h.fly
  descent supp := h.aperture_descent (fun a m X v =>
    (supp a m X v).mono (by karith [h.d]))

end Rig

end

/-!
## Window geometry

A pocket point near one of the eyes can be pulled back to the preferred
pitch-angle lift at that eye using nearest turn. This lifts on a suitably
enlarged domain; membership/nonmembership at (slightly different) price
thresholds can be detected even globally. The pulse dial enjoys a similar
property. The rest of this section concerns deck actions.
-/

section

omit [Request] [Design] [Forecast] [Zoom] in
theorem look {A R B S I : Type} [Reps A R] [Reps B S] [Reps I I] [StandardZ I]
    {U : Set A} {f : A → I → B} {i : A → I}
    (lf : LiftsOn f U) (li : LiftsOn i U) : LiftsOn (fun x => f x (i x)) U := by
  refine ⟨fun z => lf.model z (li.model z), fun x hx z rz =>
    ((lf.models hx rz).apply _).congr ?_⟩
  exact (StandardZ.reads_iff.mp (li.models hx rz)).mono fun e => congrArg _ e.symm

namespace Rig
variable (h : Rig a)
include h

variable {c : a.Cell} {p q : KV 4}

theorem win_head (m : p ∈ a.window c) : b.dial.Ap b.ann 600 (p 3) :=
  halo (h.angle c) (m.2.mono (by karith [h.d]))

theorem win_here (m : p ∈ a.window c) : p ∈ b.orifice :=
  m.1.high (by karith [h.d])

theorem chart_eq (p₀ : p ∈ b.orifice) (q₀ : q ∈ b.orifice) :
    b.ann.pocketChart p = b.ann.pocketChart q ↔
    p 0 = q 0 ∧ Turn (b.ann.pocketUnit * (p 1 - q 1) / 3) ∧
    p 2 = q 2 ∧ Turn ((p 3 - q 3) / b.ann.a) :=
  Curtain.chart_eq h.regular (h.wide p₀) (h.wide q₀)

theorem win_neighbors {c' : a.Cell} (m : p ∈ a.window c) (n : q ∈ a.window c')
    (e : b.ann.pocketChart p = b.ann.pocketChart q) : a.Neighbors c c' := by
  refine ⟨_, ((h.chart_eq (h.win_here m) (h.win_here n)).mp e).2.2.2, ?_⟩
  rw [mul_div_cancel₀ _ h.tariff.a_low.ne_zero,
    show a.y c - (_ + _) = (q 3 - a.y c') - (p 3 - a.y c) from by abel]
  exact n.2.sub m.2

/-! ### Pull toward an eye -/

private def lap (b : Book) : K := b.ann.a * (2*K.pi)
private def readout (a : Atlas b) (c : a.Cell) (p : KV 4) :=
  (a.y c-p 3)/lap b+1/2

private theorem lap_low : Low b.w (lap b) := by
  have π : Low 0 (2*K.pi) := by
    simpa only [map_mul, map_ofNat] using!
      (ExactPrice.real (show 2*Real.pi ≠ 0 from mul_ne_zero (by karith) Real.pi_pos.ne')).low
  simpa only [add_zero] using! h.tariff.a_low.mul π

omit h in
theorem pull_at {i : Fin 4} (g : i ≠ 3) : a.pull c p i = p i := by
  simp [Atlas.pull, g]

private theorem around :
    a.pull c p 3 - a.y c = (1/2-wrap (readout a c p)) * lap b := by
  simp only [Atlas.pull, Pi.add_apply, Pi.single_eq_same, wrap, readout]
  rw [sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ h.lap_low.ne_zero]
  unfold lap; abel

private theorem lifts_readout : Lifts (Function.uncurry (readout a)) := by
  unfold Function.uncurry readout
  simp only [div_eq_mul_inv]
  exact (((LiftsOn.id.fst.post h.read.y).sub (LiftsOn.id.snd.apply 3)).mul (.const _)).add
    (.const _)

theorem lifts_radius :
    Lifts (fun z : a.Cell × KV 4 => |a.pull z.1 z.2 3 - a.y z.1|) := by
  simp only [h.around, abs_mul, abs_sub_comm (1/2 : K)]
  exact (h.lifts_readout.post wrap.lifts_half).mul (.const _)

omit h [Request] [Design] [Forecast] in
private theorem tenth : Low 0 (0.1 : K) := by
  have e : K.real 0.1 = 0.1 := by norm_num [map_ofNat]
  rw [← e]
  exact (ExactPrice.real (by karith)).low

omit h [Request] [Design] [Forecast] in
private theorem inset {x y : K} (p : High 0 (x-y)) (l : 0.1 ≤ y) (r : 0.1 ≤ 1-y) :
    0 < x ∧ x < 1 := by
  have g := p.abs_lt tenth
  rw [abs_of_pos (by karith : (0:K) < 0.1), abs_lt] at g
  exact ⟨by karith [g, l], by karith [g, r]⟩

private theorem seam (m : Price (0.1*b.d) (a.pull c p 3 - a.y c)) :
    wrap (readout a c p) ≠ 0 := by
  rw [h.around] at m
  have m := (m.div h.lap_low).neg
  rw [mul_div_cancel_right₀ _ h.lap_low.ne_zero, neg_sub] at m
  exact (inset (m.high (by karith [h.small_w, h.d])) (by karith) (by karith)).1.ne'

theorem lifts_pull : LiftsOn (Function.uncurry a.pull)
    {z | Price (0.1*b.d) ((a.pull z.1 z.2) 3 - a.y z.1)} := by
  refine LiftsOn.pi fun i => ?_
  by_cases g : i = 3
  · subst i
    refine ((((LiftsOn.const (1/2)).sub (wrap.lifts.comp (h.lifts_readout.restrict _)
      (fun _ m => h.seam m))).mul (.const (lap b))).add (LiftsOn.id.fst.post h.read.y)).congr ?_
    exact fun _ _ => (sub_eq_iff_eq_add.mp h.around).symm
  exact (LiftsOn.id.snd.apply i).congr (fun _ _ => (pull_at g).symm)

theorem pull_self (m : p ∈ a.window c) : a.pull c p = p := by
  have f : High 0 (readout a c p - 1/2) := by
    rw [readout, add_sub_cancel_right, ← neg_sub (p 3)]
    exact (m.2.neg.div h.lap_low).high (by karith [h.d, h.small_w])
  obtain ⟨l, r⟩ := inset f (by karith) (by karith)
  have e := wrap.eq (x := readout a c p) (by rw [sub_self]; exact .zero) ⟨l.le, r⟩
  have e : (readout a c p).floor = 0 := sub_eq_self.mp e
  unfold readout lap at e
  simp only [Atlas.pull, e, zero_mul, Pi.single_zero, add_zero]

theorem pull (m : p ∈ b.orifice) (c : a.Cell) :
    a.pull c p ∈ b.orifice ∧ b.ann.pocketChart (a.pull c p) = b.ann.pocketChart p := by
  have n : a.pull c p ∈ b.orifice := by
    change High _ (a.pull c p 2)
    rw [pull_at (by decide)]
    exact m
  refine ⟨n, (h.chart_eq n m).mpr ⟨pull_at (by decide), ?_, pull_at (by decide), ?_⟩⟩
  · rw [pull_at (by decide), sub_self, mul_zero, Turn, zero_div, zero_div]
    exact .zero
  · simp only [Turn, Atlas.pull, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left]
    rw [div_div]
    change IntK (_ * lap b / lap b)
    rw [mul_div_cancel_right₀ _ h.lap_low.ne_zero]
    exact .floor _

theorem pull_same (m : p ∈ b.orifice) (n : q ∈ a.window c)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) :
    a.pull c p 2 = q 2 ∧ a.pull c p 3 = q 3 := by
  obtain ⟨_, _, d, g⟩ := (h.chart_eq (h.win_here n) m).mp e.symm
  refine ⟨(pull_at (by decide)).trans d.symm, ?_⟩
  have i : IntK (readout a c p - readout a c q) := by
    rw [readout, readout, add_sub_add_right_eq_sub, ← sub_div, sub_sub_sub_cancel_left,
      lap, div_mul_eq_div_div]
    exact g
  rw [← h.pull_self n, ← sub_left_inj (a := a.y c), h.around, h.around, wrap.eq_wrap i]

theorem pull_window (m : p ∈ b.orifice) (n : q ∈ a.window c)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) : a.pull c p ∈ a.window c := by
  obtain ⟨x, y⟩ := h.pull_same m n e
  exact ⟨x.symm ▸ n.1, y.symm ▸ n.2⟩

theorem deck (m : p ∈ a.window c) (n : q ∈ a.window c)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) :
    ∃ z, Turn (b.ann.pocketUnit*z/3) ∧ Turn (b.cashUnit*z) ∧ q = slide 0 z p := by
  obtain ⟨t, r, x, _⟩ := (h.chart_eq (h.win_here n) (h.win_here m)).mp e.symm
  refine ⟨_, r, ?_, ?_⟩
  · rw [Turn, Book.cashUnit, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    exact h.ready.mz_int.mul r
  · have y := (h.pull_same (h.win_here n) m e.symm).2
    rw [h.pull_self n] at y
    funext i
    fin_cases i
    · exact t.trans (add_zero _).symm
    · exact (add_sub_cancel _ _).symm
    · exact x.trans (add_zero _).symm
    · exact y.trans (add_zero _).symm

/-! ### Dial -/

private theorem pulse_margin (c : a.Cell) (job : Job b.page) :
    0.1 ≤ a.pulse c job ∧ 0.1 ≤ 1 - a.pulse c job := by
  obtain ⟨l, r⟩ := h.pulse c job
  exact ⟨by karith [l], by karith [r]⟩

theorem pulse_zone {job ξ} (p : High 0 (ξ - a.pulse c job)) : ξ ∈ Set.Ico 0 1 :=
  let m := h.pulse_margin c job
  let z := inset p m.1 m.2
  ⟨z.1.le, z.2⟩

private theorem pulse_lift :
    Lifts (fun z : a.Cell × Job b.page × K => a.pulse z.1 z.2.1) :=
  look (LiftsOn.id.fst.post h.read.pulse) LiftsOn.id.snd.fst

/-! ### Translating between pockets and cells -/

end Rig

section
omit [Request] [Design] [Forecast]
variable (t z : K) (p : KV 4)

theorem slideT : slide t z p 0 = p 0 + t := rfl
theorem slideZ : slide t z p 1 = p 1 + z := rfl
theorem slideX : slide t z p 2 = p 2 := add_zero _
theorem slideY : slide t z p 3 = p 3 := add_zero _

theorem slide_slide (u v) :
    slide t z (slide u v p) = slide (u+t) (v+z) p := by
  funext i
  fin_cases i
  · exact add_assoc _ _ _
  · exact add_assoc _ _ _
  · exact add_zero _
  · exact add_zero _

theorem slide_zero : slide 0 0 p = p := by
  funext i
  fin_cases i <;> exact add_zero _

theorem slide_patch : slide t z p ∈ Glass.patch ↔ p ∈ Glass.patch := by
  simp only [Glass.patch, Set.mem_ofPred_eq, slideX, slideY]

end

theorem slide_window (t z : K) (p : KV 4) (c : a.Cell) :
    slide t z p ∈ a.window c ↔ p ∈ a.window c := by
  simp only [Atlas.window, Glass.window, Set.mem_ofPred_eq, slideX, slideY]

namespace Rig
variable (h : Rig a) {c : a.Cell} {p q : KV 4}
include h

theorem into (c : a.Cell) : Set.MapsTo (a.lensAt c).port Glass.patch (a.window c) := by
  have g := (h.lit c).into
  rw [h.y_eq] at g
  exact g

theorem into_back (c : a.Cell) : Set.MapsTo (a.lensAt c).back (a.window c) Glass.patch := by
  have g := (h.lit c).into_back
  rw [h.y_eq] at g
  exact g

theorem hol_back (c : a.Cell) : Hol (a.lensAt c).back (a.window c) := by
  have g := (h.lit c).hol_back
  rw [h.y_eq] at g
  exact g

theorem left (c : a.Cell) : Set.LeftInvOn (a.lensAt c).back (a.lensAt c).port Glass.patch :=
  (h.lit c).left

theorem right (c : a.Cell) : Set.LeftInvOn (a.lensAt c).port (a.lensAt c).back (a.window c) := by
  have g := (h.lit c).right
  rw [h.y_eq] at g
  exact g

theorem translate (c : a.Cell) (t z) : ∃ u v, ∀ q,
    (a.lensAt c).port (slide u v q) = slide t z ((a.lensAt c).port q) := by
  have nz (n) := pow_ne_zero n h.clear.pos.ne'
  let w := t/(a.lensAt c).A
  let v := (z - (a.lensAt c).B*w) / ((a.lensAt c).C * a.lamp.τ^10)
  let u := (w + a.lamp.τ^12*v)/a.lamp.τ^15
  have e : a.lamp.τ^15*u - a.lamp.τ^12*v = w := by
    rw [mul_div_cancel₀ _ (nz 15), add_sub_cancel_right]
  refine ⟨u, v, fun q => ?_⟩
  rw [(h.lit c).slide_eq, Glass.stepT, Glass.stepZ, e,
    mul_div_cancel₀ _ (mul_ne_zero (h.tariff.C c).ne_zero (nz 10)),
    add_sub_cancel, mul_div_cancel₀ _ (h.tariff.A c).ne_zero]

theorem translate_back (c : a.Cell) (t z) : ∃ u v, ∀ q ∈ Glass.patch,
    (a.lensAt c).back (slide t z ((a.lensAt c).port q)) = slide u v q := by
  obtain ⟨u, v, e⟩ := h.translate c t z
  refine ⟨u, v, fun q m => ?_⟩
  rw [← e]
  exact h.left c ((slide_patch ..).mpr m)

omit h in
theorem send_zero (c : a.Cell) (q) : a.send c 0 q = (a.lensAt c).port q :=
  slide_zero _

theorem tram (c : a.Cell) (q z) :
    (a.lensAt c).port (a.tram c z q) = slide 0 z ((a.lensAt c).port q) := by
  simpa only [zero_add, send_zero] using h.meter.send c 0 q 0 z

theorem same_screen (m : p ∈ Glass.patch) (n : q ∈ Glass.patch)
    (e : a.screen c p = a.screen c q) :
    ∃ z, Turn (b.cashUnit*z) ∧ q = a.tram c z p ∧
      ∀ v ∈ Glass.patch, a.screen c v = a.screen c (a.tram c z v) := by
  obtain ⟨z, r, s, f⟩ := h.deck (h.into c m) (h.into c n) e
  have mv : Set.MapsTo (a.tram c z) Glass.patch Glass.patch :=
    fun _ => (slide_patch ..).mpr
  refine ⟨z, s, (h.left c).injOn n (mv m) (f.trans (h.tram ..).symm), fun v w => ?_⟩
  have g := h.win_here (h.into c w)
  refine Eq.symm ((h.chart_eq (h.win_here (h.into c (mv w))) g).mpr ?_)
  rw [h.tram, slideT, slideZ, slideX, slideY, add_zero, add_sub_cancel_left,
    sub_self, zero_div]
  exact ⟨rfl, r, rfl, by unfold Turn; rw [zero_div]; exact .zero⟩

theorem seating : a.Seating where
  ap := h.win_head
  here := h.win_here
  neighbors := h.win_neighbors
  deck := h.deck
  pull := h.pull
  pull_window := h.pull_window
  pull_self := h.pull_self
  lifts_pull := h.lifts_pull
  in_pull r _ :=
    (DetectOn.highK h.lifts_radius r).congr (fun _ _ => high_abs_iff)
  out_pull r _ :=
    (DetectOn.not_priceK h.lifts_radius r).congr (fun _ _ => not_congr price_abs_iff)
  dial p := wrap.eq (by rw [sub_self]; exact .zero) (h.pulse_zone p)
  lifts_dial :=
    wrap.lifts.mono (fun _ m => ((by karith : (0:K) < 0.1).trans_le m.1).ne')
  in_dial _ hr :=
    wrap.in_clip LiftsOn.id.snd.snd h.pulse_lift (fun _ _ => h.pulse_margin ..)
      (by karith) tenth hr
  out_dial _ hr :=
    wrap.out_clip LiftsOn.id.snd.snd h.pulse_lift (fun _ _ => h.pulse_margin ..)
      (by karith) tenth hr
  translate := h.translate
  same_screen := h.same_screen
  lifts_screen :=
    (Curtain.lifts_chart h.regular).comp h.view.port (fun _ z =>
      h.wide (h.win_here (h.into _ z.2)))

end Rig

end

/-!
## Recognition of occupied slots

At an admissible spacetime point for a cell, the view at the seat
coincides with the view computed in that cell (up to an axial turn).
As the point varies within the cell with fixed sky and raw pulse,
this amounts to keeping the offset between pen coordinates and
clock-unrolled coordinates fixed (away from the yaw seam).

In particular, if the cell's slot is active for one job, no other
choice of cell or job could be active there, even under a different
program.
-/

section

omit [Request] [Design] [Forecast] [Zoom] in
theorem quad {P : Fin 4 → Prop} (t : P 0) (z : P 1) (x : P 2) (y : P 3) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact t
  · exact z
  · exact x
  · exact y

omit [Request] [Design] [Forecast] in
theorem flight_neg (v : KV 3) (X : KV 4) : flight (-v) (flight v X) = X := by
  apply funext
  apply quad
  · exact add_neg_cancel_right ..
  · change K.cos (-v 1) * (_ * X 1 - _ * X 2) - K.sin (-v 1) * (_ * X 1 + _ * X 2) = X 1
    rw [K.cos_neg, K.sin_neg]
    karith [K.sin_sq_add_cos_sq (v 1) * (X 1)]
  · change K.sin (-v 1) * (_ * X 1 - _ * X 2) + K.cos (-v 1) * (_ * X 1 + _ * X 2) = X 2
    rw [K.cos_neg, K.sin_neg]
    karith [K.sin_sq_add_cos_sq (v 1) * (X 2)]
  · rfl

def fT (b : Book) (v : KV 3) := v 0 / b.ann.red / b.ann.pocketUnit
def fZ (b : Book) (v : KV 3) := v 1 * 3 / b.ann.pocketUnit

theorem fly_eq (b : Book) (v) : b.fly v = slide (fT b v) (fZ b v) := rfl

theorem fly_neg (b : Book) (v : KV 3) (p : KV 4) : b.fly v (b.fly (-v) p) = p := by
  simp only [Book.fly, Pi.neg_apply, neg_mul, neg_div, slide_slide, neg_add_cancel, slide_zero]

theorem fly_shutter {p} (s : b.Shutter p) (v) : b.Shutter (b.fly v p) := by
  rw [fly_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [slideY]; exact s.ap
  · rw [slideX]; exact s.depth
  · rw [slideX]; exact s.floor

theorem intercept_slide (c : a.Cell) (r) (t z q) :
    a.intercept c r (slide t z q) = a.intercept c r q := by
  simp only [Atlas.intercept, slideX, slideY]

theorem node_slide (c : a.Cell) (t z q w n) :
    a.OnNode c (slide t z q) w n ↔ a.OnNode c q w n := by
  simp only [Atlas.OnNode, slideX, slideY]

theorem eye {X} (m : b.Lit X) :
    b.Shutter (b.eye X) ∧ b.ann.pocketChart (b.eye X) = X :=
  Classical.epsilon_spec m

theorem point_lit {c d q} (p : j.Point c d q) : b.Lit d.2.2 :=
  ⟨_, p.stalls.2, p.screen⟩

namespace Rig
variable (h : Rig j.a) {c : j.a.Cell} {d : SeatPoint} {p q : KV 4}
include h

theorem here (c : j.a.Cell) (m : b.Lit d.2.2) :
    b.Shutter (j.here c d) ∧
    b.ann.pocketChart (j.here c d) = flight d.1 d.2.2 ∧
    b.ann.level d.2.2 = j.here c d 2 := by
  obtain ⟨m', e⟩ := eye m
  obtain ⟨n, u⟩ := h.pull (h.shutter m') c
  have v := u.trans e
  unfold Jar.here
  refine ⟨fly_shutter ((h.shutter_iff n).mp (by rwa [v])) _, ?_, ?_⟩
  · rw [h.fly n, v]
  · rw [fly_eq, slideX, ← h.level n, v]

theorem point (s : b.Shutter p) (m : p ∈ j.a.window c)
    (e : b.ann.pocketChart p = flight d.1 d.2.2) :
    ∃ q, j.Point c d q ∧ j.booth c d q = p := by
  have m' : b.fly (-d.1) p ∈ j.a.window c := (slide_window ..).mpr m
  refine ⟨_, ⟨⟨h.into_back c m', ?_⟩, ?_⟩, ?_⟩
  · rw [h.right c m']; exact fly_shutter s _
  · rw [Atlas.screen, h.right c m', h.fly (h.shutter s), e, flight_neg]
  · rw [Jar.booth, h.right c m', fly_neg]

theorem unique ⦃s t : Show j⦄ (hs : s.Sound) (ht : t.Sound)
    ⦃d c c' job job'⦄ (u : s.Active d c job) (v : t.Active d c' job') :
    c = c' ∧ job = job' := by
  apply h.unique_pulse (h.win_neighbors u.slot.window v.slot.window
    ((h.here c u.lit).2.1.trans (h.here c' v.lit).2.1.symm))
  have g := (v.slot.pulse.mono ht.program.pulse.1).sub (u.slot.pulse.mono hs.program.pulse.1)
  rw [sub_sub_sub_cancel_left] at g
  exact g.high (Rates.postage b)

/-! ### Turn ambiguity in yaw -/

-- State for any atlas to avoid inference through a jar.

omit h in
theorem fly_χ (h : Rig a) (p v) :
    a.lamp.χ (b.fly v p) = a.lamp.χ p + a.lamp.M * fT b v := by
  rw [Lamp.χ, fly_eq, h.clear.slide_eq, mul_add, Lamp.χ]

omit h in
theorem yaw_deck (h : Rig a) (m : p ∈ b.orifice) (n : q ∈ b.orifice)
    (e : b.ann.pocketChart p = b.ann.pocketChart q) : IntK (a.lamp.χ p - a.lamp.χ q) := by
  obtain ⟨t, _, x, r⟩ := (h.chart_eq m n).mp e
  have g := h.clear.period q r
  rw [mul_div_cancel₀ _ h.tariff.a_low.ne_zero] at g
  have k : q + Pi.single 3 (p 3 - q 3) = slide 0 (q 1 - p 1) p := by
    apply funext
    apply quad
    · rw [slideT, t]; rfl
    · rw [slideZ, add_sub_cancel]; exact add_zero _
    · rw [slideX, x]; exact add_zero _
    · rw [slideY]; exact add_sub_cancel ..
  rwa [k, Lamp.χ, h.clear.slide_eq, add_zero] at g

theorem yaw (v) (s : b.Shutter p) :
    IntK (j.yaw v (b.ann.pocketChart p) - j.a.lamp.χ (b.fly v p)) := by
  have m : b.Lit (b.ann.pocketChart p) := ⟨_, s, rfl⟩
  obtain ⟨n, e⟩ := eye m
  rw [Jar.yaw, ite_eq_left m, h.fly_χ, h.fly_χ, add_sub_add_right_eq_sub]
  exact h.yaw_deck (h.shutter n) (h.shutter s) e

/-! ### Patron motion -/

variable {job : Job b.page}

theorem beat_step {d' : SeatPoint} {u : K}
    (m : High 0 (j.beat d - j.a.pulse c job)) (n : High 0 u)
    (i : IntK ((d'.2.1 + j.yaw d'.1 d'.2.2) - (d.2.1 + j.yaw d.1 d.2.2) - u)) :
    j.beat d' - j.beat d = u := by
  have g : High 0 (u + j.beat d - j.a.pulse c job) := by
    rw [add_sub_assoc]; exact n.add m
  have f : IntK ((d.2.1 + j.yaw d.1 d.2.2) - j.beat d) := wrap.int _
  refine sub_eq_iff_eq_add.mpr (wrap.eq ?_ (h.pulse_zone g))
  rw [← sub_sub, ← sub_add_sub_cancel _ (d.2.1 + j.yaw d.1 d.2.2), sub_right_comm _ u]
  exact i.add f

theorem beat_patron (a₀ : j.Point c d q) {q'} (a₁ : q' ∈ j.a.Stalls c)
    (m : High 0 (j.beat d - j.a.pulse c job))
    (n : High 0 (j.a.mark c job q' - j.a.mark c job q)) :
    j.beat (j.patron c d q') - j.beat d = j.a.mark c job q' - j.a.mark c job q := by
  apply h.beat_step m n
  simp only [Jar.patron, add_sub_add_left_eq_sub, ← a₀.screen, Atlas.mark, Atlas.reference,
    sub_sub_sub_cancel_right]
  have i := (h.yaw d.1 a₁.2).sub (h.yaw d.1 a₀.stalls.2)
  rw [sub_sub_sub_comm, h.fly_χ, h.fly_χ, add_sub_add_right_eq_sub] at i
  exact i

private theorem time_rule (c : j.a.Cell) (job d q) :
    j.time c job d q = (j.a.mark c job q - j.beat d)/j.a.lamp.M + fT b d.1 := by
  rw [Jar.time, Jar.booth, fly_eq, h.meter.time]
  rfl

theorem time_patron {q'} (e :
    j.beat (j.patron c d q') - j.beat d = j.a.mark c job q' - j.a.mark c job q) :
    j.time c job (j.patron c d q') q' = j.time c job d q := by
  rw [h.time_rule, h.time_rule, sub_eq_sub_iff_sub_eq_sub.mpr e.symm]
  rfl

omit h in
private theorem pen_rule (c : j.a.Cell) (job d q) :
    j.pen c job d q = (j.a.lensAt c).back
      (slide (fT b d.1 + -j.time c job d q) (fZ b d.1) ((j.a.lensAt c).port q)) := by
  rw [Jar.pen, Atlas.unroll, Jar.time, Jar.booth, fly_eq, slide_slide, add_zero]

theorem pen_slide (a₀ : j.Point c d q) (job) : ∃ t z, j.pen c job d q = slide t z q := by
  obtain ⟨t, z, e⟩ := h.translate_back c (fT b d.1 + -j.time c job d q) (fZ b d.1)
  rw [pen_rule, e q a₀.stalls.1]
  exact ⟨_, _, rfl⟩

theorem pen_patron (a₀ : j.Point c d q) {q'} (a₁ : q' ∈ j.a.Stalls c)
    (g : j.time c job (j.patron c d q') q' = j.time c job d q) :
    j.pen c job (j.patron c d q') q' - q' = j.pen c job d q - q := by
  obtain ⟨t, z, e⟩ := h.translate_back c (fT b d.1 + -j.time c job d q) (fZ b d.1)
  rw [pen_rule, pen_rule, g, show (j.patron c d q').1 = d.1 from rfl,
    e q a₀.stalls.1, e q' a₁.1, slide, slide, add_sub_cancel_left, add_sub_cancel_left]

/-! ### Seating -/

private theorem behind_here (a₀ : j.Point c d q)
    {z} (e : j.booth c d q = slide 0 z (j.here c d)) :
    ∃ u v, (j.a.lensAt c).back (j.here c d) = slide u v q := by
  have k : j.here c d = slide 0 (-z) (j.booth c d q) := by
    rw [e, slide_slide, zero_add, add_neg_cancel, slide_zero]
  obtain ⟨u, v, r⟩ := h.translate_back c (fT b d.1) (fZ b d.1 + -z)
  refine ⟨u, v, ?_⟩
  rw [k, Jar.booth, fly_eq, slide_slide, add_zero, r q a₀.stalls.1]

theorem seated (a₀ : j.Point c d q) : j.Seated c d q := by
  have w := h.into c a₀.stalls.1
  have m := point_lit a₀
  obtain ⟨shutter, here, level⟩ := h.here c m
  obtain ⟨n, u⟩ := eye m
  have window : j.here c d ∈ j.a.window c :=
    (slide_window ..).mpr (h.pull_window (h.shutter n) w (u.trans a₀.screen.symm))
  have view : j.booth c d q ∈ j.a.window c := (slide_window ..).mpr w
  have screen : b.ann.pocketChart (j.booth c d q) = flight d.1 d.2.2 :=
    (h.fly (h.win_here w) d.1).trans (congrArg _ a₀.screen)
  obtain ⟨z, _, r, e⟩ := h.deck window view (here.trans screen.symm)
  obtain ⟨_, _, k⟩ := h.behind_here a₀ e
  refine ⟨m, window, shutter, here, ⟨z, r, e⟩, view, screen, level, h.pen_slide a₀, ?_, ?_, ?_⟩
  · intro i; rw [k, intercept_slide]
  · intro v i; rw [k, node_slide]
  · intro job q' a₁ s t
    have f := h.beat_patron a₀ a₁ s t
    have g := h.time_patron f
    exact ⟨f, h.pen_patron a₀ a₁ g, g⟩

theorem jar : j.Seating where
  yaw v _ := h.yaw v
  seated _ _ _ := h.seated
  center {c} _ m w := h.point (h.here c m).1 w (h.here c m).2.1
  point _ _ _ := h.point
  unique := h.unique

end Rig

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Showtime
