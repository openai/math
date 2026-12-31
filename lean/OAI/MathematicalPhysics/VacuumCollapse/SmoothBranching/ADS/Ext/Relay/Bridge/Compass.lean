module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Ramp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.Milestone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Suit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Buoy

/-!
# Finding our latitude on the bridge

A compass gives away-from-axis position bounds on which we can
unwrap. The zinc cut uses a cosine-type latitude, bay tests use
its absolute value (called z), and tracks and leading comparisons
use an angle. We pay here for translating between these.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KLinear ZoomCalc.KTrigBox

open Ultra Set ZoomCalc ZoomCalc.Cart

open AxK Bay Zinc
variable [Zoom]

/-- Sign on signed latitude: + in northern hemisphere. -/
def hand (x : KV 4) : K := if south x then -1 else 1

/-- Angular differential. -/
def angleDot (x u : KV 4) := difZ latitude x u

/-- Latitude speed, oriented toward nearest pole. -/
def course (x u : KV 4) := hand x * angleDot x u

lemma hand_abs (x) : |hand x| = 1 := by unfold hand; split <;> simp

lemma hand_lat (x) : hand x * z x = lat x := by
  simp only [hand, south, z, decide_eq_true_eq]
  split <;> rename_i a <;> klinear [a]

lemma course_abs (x v) : |course x v| = |angleDot x v| := by
  rw [course, abs_mul, hand_abs, one_mul]

lemma south_iff (x) : south x = true ↔ x 3 < 0 := by
  rw [south, decide_eq_true_eq, lat, div_lt_iff₀ (by klinear), zero_mul]

lemma y_nonneg (x) : 0 ≤ y x := (crownYK_bounds _).1

private lemma lat_eq {x} (h : 2 ≤ srad x) : lat x = x 3 / srad x := by
  change _ / max 2 (srad x) = _
  rw [max_eq_right h]

lemma Spool.sine [AxK.Theory] {h x q} (u : Spool h x q) :
    Zinc.lat x = K.sin (q 3) := by
  rw [lat_eq (by klinear [u.srad_bounds]), u.last]
  exact mul_div_cancel_left₀ _ (by klinear [u.srad_bounds])

lemma Spool.y_eq [AxK.Theory] {h x q} (u : Spool h x q) (a : |q 3| < 0.96) :
    y x = |q 3| := by rw [y, u.sine, crownYK_sine a]

lemma Tiny.small_s [Request] [Design] [Block] [Grain] {h} (t : Tiny h) :
    h.s ∈ Ioc 0 1e-6 :=
  ⟨t.s_pos, t.s_d.trans (t.d_small.trans (by norm_num))⟩

structure Compass (h : Hall K) (x : KV 4) : Prop where
  small : h.s ∈ Ioc 0 1e-6
  radial : |h.R x| ≤ 100
  band : y x < 0.96

lemma Spool.compass [AxK.Theory] {h x q} (u : Spool h x q) (a : |q 3| < 0.96) :
    Compass h x := ⟨u.small, u.R_eq.symm ▸ u.radial, (u.y_eq a).symm ▸ a⟩

namespace Compass

variable {h : Hall K} {x : KV 4} (c : Compass h x)
include c

lemma radius_eq : srad x = 3 + h.s * h.R x := by
  rw [R_eq, mul_div_cancel₀ _ c.small.1.ne', add_sub_cancel]

lemma radius : srad x ∈ Icc 2.99 3.01 := by
  rw [c.radius_eq]
  ktrigbox [show h.s ∈ Icc 0 1e-6 from ⟨c.small.1.le, c.small.2⟩, abs_le.mp c.radial]

lemma y_box : y x ∈ Icc 0 0.96 := ⟨y_nonneg _, c.band.le⟩

omit c in
lemma band_sine (k : y x < 0.96) : K.sin (y x) = z x := by
  have a : z x ≤ K.sin 0.96 := by
    by_contra! g
    unfold y crownYK at k
    rw [min_eq_left (show K.sin 0.96 ≤ |lat x| from g.le), K.arcsin_sin (by ktrigbox)] at k
    exact lt_irrefl _ k
  change K.sin (K.arcsin (min _ (z x))) = _
  rw [min_eq_right a]
  exact K.sin_arcsin (by klinear [show 0 ≤ z x from abs_nonneg _, a, K.abs_sin_le_one 0.96])

omit c in
lemma band_z_box (k : y x < 0.96) : z x ∈ Icc 0 0.83 :=
  ⟨abs_nonneg _, by rw [← band_sine k]; ktrigbox [And.intro (y_nonneg x) k.le]⟩

lemma sine : K.sin (y x) = z x := band_sine c.band

lemma signed_sine : K.sin (hand x * y x) = lat x := by
  rw [← hand_lat, ← c.sine]
  rcases (abs_eq (by norm_num)).mp (hand_abs x) with e | e <;> simp [e, K.sin_neg]

lemma z_box : z x ∈ Icc 0 0.83 := band_z_box c.band

lemma last : |x 3| = srad x * z x := by
  rw [z, lat_eq (by klinear [c.radius]), abs_div,
    abs_of_pos (show 0 < srad x by klinear [c.radius]),
    mul_div_cancel₀ _ (by klinear [c.radius])]

lemma off_axis : |x 3| < 2.51 := by
  rw [c.last]
  ktrigbox [c.radius, c.z_box]

variable [AxK.Theory]

lemma cyl : 1 ≤ cylrad x := by
  have k : (x 3) ^ 2 < 6.31 := by ktrigbox [abs_le.mp c.off_axis.le]
  have l : 8 ≤ srad x ^ 2 := by ktrigbox [c.radius]
  rw [srad_sq'] at l
  by_contra! h'
  have : cylrad x ^ 2 < 1.1 := by ktrigbox [And.intro (cylrad_nonneg x) h'.le]
  klinear [this, k, l]

lemma spool_signed : ∃ q, Spool h x q ∧ q 3 = hand x * y x := by
  obtain ⟨m, hm, e⟩ := exists_polar (show 0 < cylrad x from zero_lt_one.trans_le c.cyl)
  let q := vec4 (m 0) (m 1) (h.R x) (m 3)
  have r : srad x = m 2 := e ▸ srad_polar hm
  have p : physical h.s q = m := by
    change vec4 (m 0) (m 1) (3 + h.s * h.R x) (m 3) = _
    rw [← c.radius_eq, r, vec4_eta]
  have l : x 3 = m 2 * K.sin (m 3) := by rw [← e]; rfl
  have a : K.sin (m 3) = K.sin (hand x * y x) := by
    rw [c.signed_sine, lat_eq (by klinear [c.radius]), l, r, mul_div_cancel_left₀ _ hm.1.ne']
  have b : |hand x * y x| < 0.96 := by
    rw [abs_mul, hand_abs, one_mul, abs_of_nonneg (y_nonneg _)]
    exact c.band
  have k : q 3 = hand x * y x := by
    have w := congrArg K.arcsin a
    rw [K.arcsin_sin hm.2.le, K.arcsin_sin (b.le.trans (by ktrigbox))] at w
    exact w
  exact ⟨q, ⟨c.small, by rw [cart, p, e], c.radial, by klinear [k, b]⟩, k⟩

lemma unwrap : ∃ q, Spool h x q := c.spool_signed.imp (fun _ => And.left)

lemma signed : latitude x = hand x * y x := by
  obtain ⟨q, u, e⟩ := c.spool_signed
  exact u.lat.trans e

lemma unsigned : |latitude x| = y x := by
  rw [c.signed, abs_mul, hand_abs, one_mul, abs_of_nonneg (y_nonneg _)]

omit [AxK.Theory] in
lemma cos_box : K.cos (y x) ∈ Icc 0.57 1 :=
  ⟨by ktrigbox [c.y_box], (le_abs_self _).trans (K.abs_cos_le_one _)⟩

lemma cos : K.cos (latitude x) = K.cos (y x) := by
  rw [c.signed]
  rcases (abs_eq (by norm_num)).mp (hand_abs x) with e | e <;> simp [e, K.cos_neg]

end Compass

/-! ## Small spatial movements -/

/-- Cost even without controlling time. -/
structure Shifts (h : Hall K) (δ : K) (x' x : KV 4) : Prop where
  radial : |h.R x' - h.R x| ≤ δ
  spatial (i) : i ≠ 0 → |x' i - x i| ≤ δ

lemma Shifts.symm {h : Hall K} {δ : K} {x' x : KV 4} (s : Shifts h δ x' x) :
    Shifts h δ x x' where
  radial := by rw [abs_sub_comm]; exact s.radial
  spatial _ i := by rw [abs_sub_comm]; exact s.spatial _ i

lemma Shifts.nonneg {h : Hall K} {δ : K} {x' x : KV 4} (s : Shifts h δ x' x) :
    0 ≤ δ :=
  (abs_nonneg _).trans s.radial

namespace Compass

variable [AxK.Theory] [GenericTheory] {h : Hall K} {x x' : KV 4} (c : Compass h x)
include c

private lemma adjacent (b : y x ≤ 0.95) (w : |h.R x'| ≤ 100)
    (d : size (x' - x) ≤ 1e-7) :
    Compass h x' ∧ |latitude x' - latitude x| ≤ 1000 * size (x' - x) := by
  obtain ⟨q, u⟩ := c.unwrap
  have r := d.trans (show (1e-7 : K) ≤ 0.001 by norm_num)
  let q' := spool h (q 1) x'
  have l : |latitude x' - latitude x| ≤ 1000 * size (x' - x) := by
    rw [u.lat]
    exact u.shift_lip r 3 (by decide)
  have g : |latitude x'| < 0.96 := by klinear [d, l, c.unsigned, b]
  have a : Spool h x' q' := ⟨c.small, u.cart_spool r, w, g.le.trans (by norm_num)⟩
  exact ⟨a.compass g, l⟩

lemma shift (b : y x ≤ 0.95) (w : |h.R x| ≤ 1) {δ : K}
    (sh : Shifts h δ x' x) (e : δ ≤ 1e-7) :
    Compass h x' ∧ |latitude x' - latitude x| ≤ 1000 * δ ∧ |y x' - y x| ≤ 1000 * δ := by
  let m := vec4 (x 0) (x' 1) (x' 2) (x' 3)
  have d : size (m - x) ≤ δ := by
    apply by_entry_diffs
    intro i
    fin_cases i
    · change |x 0 - x 0| ≤ δ
      simpa using sh.nonneg
    · exact sh.spatial 1 (by decide)
    · exact sh.spatial 2 (by decide)
    · exact sh.spatial 3 (by decide)
  have r : Hall.radius m = Hall.radius x' := by
    have p : Hall.spatialPart m = Hall.spatialPart x' := by
      funext i; fin_cases i <;> rfl
    rw [Hall.radius, p]
    rfl
  have w' : |h.R x'| ≤ 100 := by klinear [w, sh.radial, e]
  obtain ⟨c', a⟩ := c.adjacent b (x' := m) (by rw [Hall.R, r]; exact w') (d.trans e)
  have l : |latitude x' - latitude x| ≤ 1000 * δ :=
    a.trans (mul_le_mul_of_nonneg_left d (by norm_num))
  have j : y m = y x' := by
    rw [y, lat, r]
    rfl
  have k : Compass h x' := ⟨c.small, w', j ▸ c'.band⟩
  exact ⟨k, l, by klinear [l, k.unsigned, c.unsigned]⟩

/-! ## Speeds -/

variable [ArcTheory]

lemma pace (v) :
    v 3 = lat x * (h.s * dR h x v) + srad x * K.cos (y x) * angleDot x v := by
  obtain ⟨q, u⟩ := c.unwrap
  let w := u.vel v
  have t : tangent h.s q w = v := u.tangent_vel v
  have j : v 3 =
      K.sin (q 3) * (h.s * w 2) + (3 + h.s * q 2) * K.cos (q 3) * w 3 := by
    rw [← t]
    simp [tangent, polarJac, Matrix.mulVec, dotProduct, Fin.sum_univ_four, physical, bodily]
  change _ = lat x * (h.s * difZ h.R x v) + _ * difZ latitude x v
  rw [← u.latitude_vel v, ← u.radial_vel v, u.sine, u.srad_eq, ← c.cos, u.lat]
  exact j

lemma pace_bound (v) : |angleDot x v| ≤ 1000 * size v := by
  obtain ⟨q, u⟩ := c.unwrap
  rw [angleDot, ← u.latitude_vel v]
  exact u.vel_bound _ _ (by decide)

omit [GenericTheory] [ArcTheory] c in
private lemma lat_sine (r : 2 ≤ srad x) (d : 0 < cylrad x) :
    lat x = K.sin (latitude x) := by
  rw [lat_eq r]
  obtain ⟨m, k, rfl⟩ := exists_polar d
  rw [latitude_polar k, srad_polar k]
  exact mul_div_cancel_left₀ _ k.1.ne'

omit [ArcTheory] [GenericTheory] [AxK.Theory] in
lemma tall (hy : 0.37 ≤ y x) : 1 ≤ |x 3| := by
  rw [c.last, ← c.sine]
  ktrigbox [c.radius, And.intro hy c.band.le]

omit [ArcTheory] [GenericTheory] [AxK.Theory] in
lemma south_same (hy : 0.37 ≤ y x) (b : |x' 3 - x 3| < 1) : south x' = south x := by
  apply Bool.eq_iff_iff.mpr
  rw [south_iff, south_iff]
  klinear [c.tall hy, b]

omit [GenericTheory] in
lemma latitude_dif (v) : HasDifZ latitude x v (angleDot x v) := by
  obtain ⟨q, u⟩ := c.unwrap
  let a := (u.holAt.hasDifZ v).apply 3
  rw [angleDot, ← u.latitude_vel v]
  exact a

lemma z_pace [ElemTheory] (hy : 0.37 ≤ y x) (v) :
    dz x v = K.cos (y x) * course x v := by
  suffices a : HasDifZ z x v (hand x * (K.cos (latitude x) * angleDot x v)) by
    rw [course, dz, a.difZ, c.cos, mul_left_comm]
  have a := (HasDifZ.const (hand x)).mul (c.latitude_dif v).sin
  rw [zero_mul, zero_add] at a
  refine a.congr (mem_nhdsZ.mpr ⟨0, fun w e => ?_⟩)
  have d := (high_size.mpr (mem_disc.mp e)).abs_lt
    (ExactPrice.real (c := 0.001) (by norm_num)).low
  have l : lat w = K.sin (latitude w) :=
    lat_sine (by klinear [d, c.radius, srad_lip w x]) (by klinear [d, c.cyl, cylrad_lip w x])
  have s : hand x = hand w := by
    rw [hand, hand, c.south_same (x' := w) hy (by klinear [d, entry_sub w x 3])]
  change hand x * K.sin (latitude w) = z w
  rw [s, ← l, ← hand_lat, ← mul_assoc, ← sq, ← sq_abs, hand_abs, one_pow, one_mul]

/-! ## Polar zone exclusions -/

omit [AxK.Theory] [ArcTheory] [GenericTheory]

omit c in
lemma vertical (k : 2 ≤ srad x) : Room.Zones.ray x 3 = lat x := by
  rw [lat_eq k, div_eq_inv_mul]
  rfl

lemma ray_lat : Room.Zones.ray x 3 = lat x :=
  vertical (by klinear [c.radius])

lemma lat_box : lat x ∈ Icc (-0.83) 0.83 := abs_le.mp c.z_box.2

lemma u_far [Grain] : 1 < Zinc.u x := by
  rw [Zinc.u, c.ray_lat, lt_div_iff₀ p_pos, one_mul]
  refine lt_of_le_of_lt p_small ?_
  ktrigbox [c.lat_box]

omit c in
lemma band_cut [Grain] [Peaks] (k : y x < 0.96) : Zinc.cut x = Zinc.peak x - p ^ 30 := by
  have a : p ^ 2 ≤ 1 - (lat x) ^ 2 := by
    have l : lat x ∈ Icc (-0.83) 0.83 := abs_le.mp (band_z_box k).2
    ktrigbox [show p ∈ Icc (0 : K) 0.1 from ⟨p_pos.le, p_small.trans (by norm_num)⟩, l]
  have b := (one_le_div (pow_pos p_pos 2)).mpr a
  unfold Zinc.cut Zinc.shape
  dsimp only
  rw [show (0.39 : K) ^ 2 = 0.1521 by norm_num, show (0.42 : K) ^ 2 = 0.1764 by norm_num,
    min_eq_left (by klinear (expand := [p]) [b]), max_eq_right (by klinear),
    sub_self, mul_zero, zero_add, mul_one]
  rfl

lemma cut [Grain] [Peaks] : Zinc.cut x = Zinc.peak x - p ^ 30 := band_cut c.band

end Compass

/-! ## Zinc nudges -/

lemma Shifts.mono {h : Hall K} {δ ε : K} {x' x : KV 4} (s : Shifts h δ x' x)
    (e : δ ≤ ε) : Shifts h ε x' x :=
  ⟨s.radial.trans e, fun i k => (s.spatial i k).trans e⟩

variable [Request] [Design] [Block] [Grain]

namespace Tiny
open scoped Buoy KSolve

variable {h : Hall K} (t : Tiny h)
include t

lemma dial : 0 < h.d ∧ h.d ≤ 0.5 :=
  ⟨t.d_pos, t.d_small.trans (by norm_num)⟩

variable [AxK.Theory] [GenericTheory]

lemma box_shift {x' x : KV 4} (a : size (x' - x) ≤ h.d ^ s 650) :
    Shifts h (h.d ^ s 649) x' x where
  radial := by
    apply (R_lip t.s_pos ..).trans
    rw [div_le_iff₀ t.s_pos]
    ksolve (dial := t.dial) [a, t.s_lo]
  spatial i _ := (entry_sub ..).trans (a.trans (by buoy t))

variable {q : Query} {w : Room.Pin}

omit [AxK.Theory] in
lemma low_box (l : q.high = false) (nw : w ∈ nudge h q) :
    size (w.2 - q.x.2) ≤ h.d ^ s 650 := by
  rcases nw with rfl | a | a
  · rw [sub_self, size_zero]
    exact pow_nonneg t.d_pos.le _
  · exact a.2
  · rw [l] at a
    cases a.1

lemma nudge_shift (nw : w ∈ nudge h q) : Shifts h (h.d ^ s 255) w.2 q.x.2 := by
  rcases nw with rfl | a | a
  · exact ⟨by buoy t, fun _ _ => by buoy t⟩
  · exact (t.box_shift a.2).mono (by buoy t)
  · refine ⟨a.2.2, ?_⟩
    have z := (size_le_iff.mp a.2.1).2
    intro i
    cases i using Fin.cases with
    | zero => exact fun n => False.elim (n rfl)
    | succ j => exact fun _ => z ⟨j, ⟨⟩⟩

end Tiny

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
