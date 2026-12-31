module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsJump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Pulses and reading chords

Simple estimates and rules for range and plateau of marker values,
including launch-height thresholds, taper and guard pulses.
We also note interval rules for sending from an earlier point on a
short chord. And we record some facts about reading the underlying
chord of a coil on the short window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open scoped Shore

open ZoomCalc

open Set

variable [Zoom]

namespace Signals

/-! ## Single transitions -/

variable {a b x : K}

theorem rise_range (a b x : K) : rise a b x ∈ Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem rise_mono (g : a < b) : Monotone (rise a b) :=
  fun _ _ h => K.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.mpr g.le))

theorem rise_zero (g : a < b) (h : x ≤ a) : rise a b x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr g.le))

theorem rise_one (g : a < b) (h : b ≤ x) : rise a b x = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr g)).mpr (by kshore [h]))

theorem rise_support (g : a < b) (h : 0 < rise a b x) : a < x :=
  not_le.mp (fun i => h.ne' (rise_zero g i))

theorem fall_range (a b x : K) : fall a b x ∈ Icc 0 1 := by
  unfold fall
  kshore [rise_range a b x]

theorem fall_anti (g : a < b) : Antitone (fall a b) :=
  fun _ _ h => sub_le_sub le_rfl (rise_mono g h)

theorem fall_zero (g : a < b) (h : b ≤ x) : fall a b x = 0 := by
  rw [fall, rise_one g h, sub_self]

theorem fall_one (g : a < b) (h : x ≤ a) : fall a b x = 1 := by
  rw [fall, rise_zero g h, sub_zero]

theorem fall_support (g : a < b) (h : 0 < fall a b x) : x < b :=
  not_le.mp (fun i => h.ne' (fall_zero g i))

private theorem product {u v : K} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    u * v ∈ Icc 0 1 :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_left hv.1 hu.2).trans hv.2⟩

private theorem positive {u v : K} (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1)
    (h : 0 < u * v) : 0 < u ∧ 0 < v :=
  ⟨pos_of_mul_pos_left h hv.1, pos_of_mul_pos_right h hu.1⟩

/-! ## Launch thresholds -/

theorem C_range (r : Bool) : C r ∈ Icc 1e-6 1e-4 := by
  cases r <;> constructor <;> norm_num [C]

theorem M_range (r : Bool) : M r ∈ Icc 1 2 := by
  cases r <;> constructor <;> norm_num [M]

theorem fuzz_pos : 0 < fuzz :=
  inv_pos.mpr (pow_pos (by norm_num) _)

theorem fuzz_small : fuzz ≤ 1e-12 := by
  exact le_trans (b := ((2 : K)^40)⁻¹)
    (inv_anti₀ (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) (by decide)))
    (by norm_num)

theorem cut_range (r : Bool) : cut r ∈ Icc 2e-7 2e-5 := by
  unfold cut
  kshore [C_range r]

variable {r : Bool} {v : K}

private theorem span {a b c d v : K} (g : a < b) (k : c < d)
    (h : 0 < rise a b v * fall c d v) : v ∈ Icc a d :=
  let z := positive (rise_range ..) (fall_range ..) h
  ⟨(rise_support g z.1).le, (fall_support k z.2).le⟩

private theorem plateau {a b c d v : K} (g : a < b) (k : c < d)
    (h : v ∈ Icc b c) : rise a b v * fall c d v = 1 := by
  rw [rise_one g h.1, fall_one k h.2, mul_one]

theorem beam_range (r : Bool) (v : K) : beam r v ∈ Icc 0 1 :=
  product (rise_range ..) (fall_range ..)

theorem beam_support (h : 0 < beam r v) : v ∈ Icc (0.9 * C r) (M r + 0.5 * fuzz) :=
  span (by kshore [C_range r]) (by kshore [fuzz_pos]) h

theorem beam_one (h : v ∈ Icc (C r) (M r)) : beam r v = 1 :=
  plateau (by kshore [C_range r]) (by kshore [fuzz_pos]) h

theorem shell_range (r : Bool) (v : K) : shell r v ∈ Icc 0 1 :=
  product (rise_range ..) (fall_range ..)

theorem shell_support (h : 0 < shell r v) : v ∈ Icc (0.8 * C r) (M r + fuzz) :=
  span (by kshore [C_range r]) (by kshore [fuzz_pos]) h

theorem shell_one (h : v ∈ Icc (0.9 * C r) (M r + 0.5 * fuzz)) : shell r v = 1 :=
  plateau (by kshore [C_range r]) (by kshore [fuzz_pos]) h

theorem seat_range (r : Bool) (v : K) : seat r v ∈ Icc 0 1 :=
  product (rise_range ..) (fall_range ..)

theorem seat_support (h : 0 < seat r v) : v ∈ Icc (0.5 * C r) (M r + 2 * fuzz) :=
  span (by kshore [C_range r]) (by kshore [fuzz_pos]) h

theorem seat_one (h : v ∈ Icc (0.8 * C r) (M r + fuzz)) : seat r v = 1 :=
  plateau (by kshore [C_range r]) (by kshore [fuzz_pos]) h

/-! ## Taper -/

end Signals

namespace Taper.Good

variable {p : Pattern} {t : Taper K}

theorem lower (h : t.Good p) : t.lo < t.mid := by
  unfold Taper.mid
  kshore [h.gap]

theorem upper (h : t.Good p) : t.mid < t.hi := by
  unfold Taper.mid
  kshore [h.gap]

theorem cut (h : t.Good p) (r : Bool) : t.hi ≤ Signals.cut r * p.diam := by
  have hp : 0 < p.diam := by kshore [h.lo, h.gap, h.hi]
  kshore [h.hi, (Signals.cut_range r).1 * hp]

end Taper.Good

namespace Signals

theorem canvas_range (r : Bool) (t : Taper K) (v x : K) : canvas r t v x ∈ Icc 0 1 :=
  product (shell_range ..) (rise_range ..)

theorem light_range (r : Bool) (t : Taper K) (v x : K) : light r t v x ∈ Icc 0 1 :=
  product (seat_range ..) (rise_range ..)

variable {p : Pattern} {r : Bool} {t : Taper K} {v x : K}

theorem canvas_support (g : t.Good p) (h : 0 < canvas r t v x) :
    0 < shell r v ∧ t.mid < x :=
  let z := positive (shell_range ..) (rise_range ..) h
  ⟨z.1, rise_support g.upper z.2⟩

theorem light_support (g : t.Good p) (h : 0 < light r t v x) :
    0 < seat r v ∧ t.lo < x :=
  let z := positive (seat_range ..) (rise_range ..) h
  ⟨z.1, rise_support g.lower z.2⟩

theorem light_one (g : t.Good p) (h : 0 < canvas r t v x) : light r t v x = 1 := by
  obtain ⟨a,b⟩ := canvas_support g h
  rw [light, seat_one (shell_support a), rise_one g.lower b.le, mul_one]

theorem canvas_one (g : t.Good p) (h : 0 < beam r v) (a : t.hi ≤ x) :
    canvas r t v x = 1 := by
  rw [canvas, shell_one (beam_support h), rise_one g.upper a, mul_one]

private theorem rise_min {a b c x y : K} (g : a < b) (k : b ≤ c) (h : min c x ≤ y) :
    rise a b x ≤ rise a b y := by
  rcases min_le_iff.mp h with i | i
  · rw [rise_one g (k.trans i)]
    exact (rise_range ..).2
  · exact rise_mono g i

theorem canvas_mono {y : K} (g : t.Good p)
    (h : min (cut r * p.diam) x ≤ y) : canvas r t v x ≤ canvas r t v y :=
  mul_le_mul_of_nonneg_left (rise_min g.upper (g.cut _) h) (shell_range ..).1

theorem light_mono {y : K} (g : t.Good p)
    (h : min (cut r * p.diam) x ≤ y) : light r t v x ≤ light r t v y :=
  mul_le_mul_of_nonneg_left (rise_min g.lower (g.upper.le.trans (g.cut _)) h) (seat_range ..).1

theorem heights_of_beam (h : 0 < beam r v) : v ∈ Icc (0.5 * C r) 3 := by
  kshore [beam_support h, C_range r, M_range r, fuzz_small]

theorem heights_of_light (g : t.Good p) (h : 0 < light r t v x) :
    v ∈ Icc (0.5 * C r) 3 := by
  kshore [seat_support (light_support g h).1, M_range r, fuzz_small]

/-! ## Sending -/

variable {σ u v' : K}

theorem half_pos (h : p.Valid) : 0 < half p :=
  mul_pos h.χ_pos h.ℓ_pos

/-- The right-or-left condition also covers the stationary case. -/
theorem behind_iff (h : p.Valid) : u ∈ behind p σ v' ↔ sends p σ u v' := by
  unfold behind sends right left
  constructor <;> intro i <;> kshore [i, half_pos h]

theorem between {z} (h : p.Valid) (σ) (a : u ≤ z) (b : z ≤ v') :
    z ∈ behind p σ u ∨ z ∈ behind p σ v' := by
  rw [behind_iff h, behind_iff h]
  unfold sends left right
  kshore [a, b, half_pos h]

end Signals

/-! ## The swing -/

namespace Signals

variable {p : Pattern} {r : Thread K} {y v : K}

theorem swing_zero (h : v ≤ 0.99 ∨ r.ribbon.side y = 0) : swing p r y v = 0 := by
  cases h with
  | inl h => rw [swing, rise_zero (by norm_num) (by kshore [h]), mul_zero]
  | inr h => rw [swing, h, zero_mul, zero_mul]

theorem swing_sign : 0 ≤ swing p r y v * r.ribbon.side y := by
  unfold swing
  kshore [sq_nonneg (r.ribbon.side y) * K.sqrt_nonneg (0.98 / bend p.b y)
    * (rise_range 0.990 0.995 v).1]

theorem swing_energy (b : 0 < bend p.b y) :
    bend p.b y * swing p r y v ^ 2 =
      0.98 * (r.ribbon.side y * rise 0.990 0.995 v)^2 := by
  rw [swing, mul_pow, mul_pow, K.sq_sqrt (div_nonneg (by norm_num) b.le)]
  kshore (units := [b])

theorem swing_bound (b : 0 < bend p.b y) (s : |r.ribbon.side y| ≤ 1) :
    bend p.b y * swing p r y v ^ 2 ≤ 0.98 := by
  have z : r.ribbon.side y * rise 0.990 0.995 v ∈ Icc (-1) 1 := by
    kshore [(abs_le.mp s) * rise_range 0.990 0.995 v]
  rw [swing_energy b]
  kshore [z.1 * z.2]

theorem swing_full (b : 0 < bend p.b y) (s : |r.ribbon.side y| = 1) (h : 0.995 ≤ v) :
    bend p.b y * swing p r y v ^ 2 = 0.98 := by
  rw [swing_energy b, rise_one (by norm_num) h, mul_one, ← sq_abs, s, one_pow, mul_one]

end Signals

end

/-!
## Reading a coil through its chord

Some convenient consequences of tuning, including nonvacuity
of the compatible gear condition and rewriting on the short window.
Notice the distinction between having a gear here (hence wing laws
at the spike geometry) and meeting any scale hierarchy that might
be needed for other uses of a wing.
-/

section

open ZoomCalc

open DSL

namespace Coil

variable [Zoom] {c : Coil} {l : Launch K} {a : Coord K}

theorem Wavy.isPure (h : c.Wavy a) : c.Pure a.1 :=
  let ⟨y, hy, ha⟩ := h
  ⟨y, hy, ha.1⟩

namespace Tuned

variable (h : c.Tuned)
include h

theorem gear_exists : ∃ r, c.Fits r := by
  obtain ⟨u,pu⟩ := exists_exact (sub_pos.mpr h.taper.gap).ne'
  obtain ⟨v,pv⟩ := exists_exact (zero_lt_one.trans_le h.thread.mesh).ne'
  refine ⟨⟨false, 0, c.ratio, max (2*c.fee) u + c.slack, 1000*c.cost, 0, 0, 0, 0, -v⟩,
    rfl, rfl, ?_, ?_, le_rfl, le_rfl, le_rfl, ?_⟩
  · exact show ExactPrice (- -v) _ by rwa [neg_neg]
  · change c.taper.Clear _ (_ + _ - _)
    rw [add_sub_cancel_right]
    exact ⟨le_max_left .., pu.low.mono (le_max_right ..)⟩
  · change (0 : K) ≤ _
    norm_num

theorem canvas_implies_lit (ha : 0 < c.wing.canvas a) : c.wing.chart.light a = 1 := by
  obtain ⟨_, e⟩ := h.gear_exists
  exact (h.legal e (fun _ _ => rfl)).aperture.light ha

theorem pure_center (hl : c.Pure l) : c.Center (c.spindle.center l) :=
  let ⟨_, hy, e⟩ := hl
  (h.labels hy e).center.symm ▸ hy

theorem pure_at (hl : c.Pure l) : c.pure (c.spindle.center l) l :=
  let ⟨_, hy, e⟩ := hl
  (h.labels hy e).center.symm ▸ e

theorem labels_at (hl : c.Pure l) : c.Labels (c.spindle.center l) l :=
  h.labels (h.pure_center hl) (h.pure_at hl)

theorem wavy_at (ha : c.Wavy a) : c.wavy (c.spindle.center a.1) a :=
  ⟨h.pure_at ha.isPure, let ⟨_, _, e⟩ := ha; e.2⟩

theorem place_at (ha : c.Wavy a) : c.Placement (c.spindle.center a.1) a :=
  h.place (h.pure_center ha.isPure) (h.wavy_at ha)

variable {y : K}

theorem height_eq (hy : c.Center y) (hl : c.pure y l) :
    c.crest l = (c.chord y).H c.toPattern y l := by
  unfold crest Chord.H
  rw [(h.labels hy hl).crest]

theorem switch_eq (hy : c.Center y) (hl : c.pure y l) :
    c.switch l = (c.chord y).σ c.toPattern y c.toThread l := by
  unfold switch Chord.σ
  rw [(h.labels hy hl).center, h.height_eq hy hl]

theorem depth_eq (hy : c.Center y) (ha : c.wavy y a) :
    c.depth a = (c.chord y).x a :=
  congrFun (h.place hy ha).play 2

theorem Y_eq (hy : c.Center y) (ha : c.wavy y a) :
    c.Y a = (c.chord y).Y a :=
  congrFun (h.place hy ha).play 3

theorem relX_eq (hy : c.Center y) (ha : c.wavy y a) :
    c.relX a = (c.chord y).X c.toPattern a := by
  unfold relX Chord.X
  rw [h.depth_eq hy ha]

theorem relY_eq (hy : c.Center y) (ha : c.wavy y a) :
    c.relY a = (c.chord y).z c.toPattern y a := by
  unfold relY Chord.z
  rw [(h.labels hy ha.1).center, h.Y_eq hy ha]

theorem waves_together {b} (ha : c.Wavy a) (hb : c.Wavy b) (e : a.1 = b.1) :
    c.Center (c.spindle.center a.1) ∧
      c.wavy (c.spindle.center a.1) a ∧ c.wavy (c.spindle.center a.1) b :=
  ⟨h.pure_center ha.isPure, h.wavy_at ha, by rw [e]; exact h.wavy_at hb⟩

end Tuned
end Coil

end

/-!
## Pocket band and level on a coil

For the short windows.
-/

open ZoomCalc

open T.Glide DSL

variable [Zoom]

namespace Coil

theorem place_depth (c : Coil) (u : Vec K) : c.place u 2 = u 2 := by
  unfold place
  split <;> rfl

theorem pocket_depth (c : Coil) (a : Coord K) : c.pocket a 2 = c.depth a :=
  c.place_depth _

namespace Tuned

variable {c : Coil} (h : c.Tuned) {a : Coord K}
include h

theorem band (ha : c.Wavy a) : c.pocket a ∈ c.b.pocketBand := by
  obtain ⟨y,hy,f⟩ := ha
  have u := h.pattern.band_region ((h.safe hy).region (h.pattern.window f))
  change c.b.Wide (c.b.atDepth (c.pocket a 2))
  rw [pocket_depth, h.depth_eq hy f]
  exact u

theorem level (ha : c.Wavy a) : c.b.level (c.wing.chart.pos a) = c.depth a := by
  rw [(h.place_at ha).pos, cart, Cove.level h.pattern.regular (h.band ha), pocket_depth]

end Tuned

end Coil

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
