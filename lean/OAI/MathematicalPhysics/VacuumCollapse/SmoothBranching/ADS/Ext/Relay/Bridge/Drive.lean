module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Corridor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.DrapeVeil

/-!
# Directions on the bridge

We estimate slopes of tests and give a system for verifying
crossings using **glyphs**, easily written down for rough
geometry. Here, geometry and ruling charts give us glyphs, test
directions and signed drives (on a ruling in either direction).
Not yet assuming a particular sleeve: rather we give criteria on
aperture slopes (`Echo`), including how they reflect glyphs. In
`Account` we'll verify those criteria. For drives we give conditions
of passage (`Pass`), including for special walks ("swings")
where a dust signal is used for certain directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Buoy ZoomCalc.KLinear

open Ultra Set ZoomCalc

/-!
## The meridian glyph

On the top edge the crucial derivative is predicted, up to
positive scaling, by subtracting R-speed from angular speed
times sweep. We call this the glyph. The bottom has the
opposite prediction. In particular the ruling tangents
for this track have near-zero glyph, while those on other
tracks can give strict signs by the leading slope inequalities.

This section: basic estimates; `Echo` says there's this reflection
of a glyph in a derivative; given that reflection, we can test
slopes. We also do so throughout a very small box.
-/

section Glyphs
open scoped KSolve

open ZoomCalc.Cart

open AxK Bay Zinc
open Room.Zones (ray)

variable [Zoom]

/-! ### Radial velocity -/

namespace Compass

variable {h : Hall K} {x : KV 4} (c : Compass h x)
include c
variable [AxK.Theory] [ArcTheory]

lemma radial_hol : HolAt h.R x := by
  obtain ⟨_, f⟩ := c.unwrap
  exact f.holAt.apply 2

lemma radial_dif (v) : HasDifZ h.R x v (dR h x v) :=
  c.radial_hol.hasDifZ v

lemma radial_formula (v) : h.s * dR h x v = dr x ⬝ᵥ v := by
  have g := ((HasDifZ.const h.s).mul (c.radial_dif v)).add (HasDifZ.const 3)
  have e (y : KV 4) : h.s * h.R y + 3 = srad y := by
    rw [R_eq, mul_div_cancel₀ _ c.small.1.ne', sub_add_cancel]
  have k := (g.congr (Filter.Eventually.of_forall e)).difZ
  rw [difZ_srad (by klinear [c.radius])] at k
  simpa using k.symm

lemma scale_radial (a v) : dR h x (a • v) = a * dR h x v :=
  map_smul c.radial_hol.difZLinear a v

lemma scale_course (a v) : course x (a • v) = a * course x v := by
  have f : HolAt latitude x := by
    obtain ⟨_, u⟩ := c.unwrap
    exact u.holAt.apply 3
  have : angleDot x (a • v) = a * angleDot x v := map_smul f.difZLinear a v
  rw [course, this, mul_left_comm]; rfl

omit c [AxK.Theory] [ArcTheory] in
lemma dr_ray (x) : dr x = ray x := by
  ext i
  cases i using Fin.cases with
  | zero => change 0 = (srad x)⁻¹ * 0; rw [mul_zero]
  | succ i => rfl

omit [ArcTheory] in
lemma unit : dr x ⬝ᵥ dr x = 1 := dr_dot_self (by klinear [c.radius])

variable [GenericTheory]

omit [ArcTheory] in
lemma size_unit : size (dr x) ≤ 1 := by
  apply by_entries
  intro i
  have b := Finset.single_le_sum (f := fun j => dr x j * dr x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
  have t := b.trans_eq c.unit
  ksolve [t]

lemma radial_trial :
    let v := h.s • ray x
    size v ≤ h.s ∧ dR h x v = 1 ∧ course x v = 0 := by
  intro v
  have n : size v ≤ h.s := by
    unfold v
    rw [size_smul, ← dr_ray, abs_of_pos c.small.1]
    exact mul_le_of_le_one_right c.small.1.le c.size_unit
  have d : dR h x v = 1 := by
    rw [show v = h.s • dr x by rw [dr_ray], c.scale_radial, c.radial_formula, c.unit]
  have t := c.pace v
  have y : v 3 = h.s * lat x := congrArg (h.s * ·) c.ray_lat
  rw [y, d, mul_one, mul_comm (lat x), eq_comm, add_eq_left,
    mul_eq_zero_iff_left (mul_ne_zero (by klinear [c.radius]) (by klinear [c.cos_box]))] at t
  exact ⟨n, d, by rw [course, t, mul_zero]⟩

omit c [ArcTheory] [AxK.Theory] in
private lemma dot (v w : KV 4) : |v ⬝ᵥ w| ≤ 4 * size v * size w := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => size v * size w) (fun i _ => ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (entry v i) (entry w i) (abs_nonneg _) (size_nonneg _)
  simp [mul_assoc]

lemma radial_bound (v) : |h.s * dR h x v| ≤ 4 * size v := by
  rw [c.radial_formula]
  exact (dot _ _).trans (mul_le_mul_of_nonneg_right
    (by klinear [c.size_unit]) (size_nonneg _))

omit [ArcTheory] [GenericTheory] [AxK.Theory] in
private lemma dr_get {i} (k : i ≠ 0) : srad x * dr x i = x i := by
  cases i using Fin.cases with
  | zero => contradiction
  | succ i => exact mul_inv_cancel_left₀ (by klinear [c.radius]) _

omit [ArcTheory] in
lemma dr_lip {w} (d : Compass h w) : size (dr w - dr x) ≤ 5 * size (w - x) := by
  apply by_entry_diffs
  intro i
  by_cases k : i = 0
  · subst i
    change |(0 : K) - 0| ≤ _
    klinear [size_nonneg (w - x)]
  have p : |(srad w - srad x) * dr x i| ≤ 3 * size (w - x) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((entry _ i).trans c.size_unit)).trans
      (srad_lip ..)
  have a : |srad w * (dr w i - dr x i)| ≤ 4 * size (w - x) := by
    rw [mul_sub]; rw [sub_mul] at p
    klinear [d.dr_get k, c.dr_get k, p, entry_sub w x i]
  rw [abs_mul] at a
  have b : 1 ≤ |srad w| := by klinear [d.radius]
  klinear [(mul_le_mul_of_nonneg_right b (abs_nonneg _)).trans a]

lemma radial_lip {w} (d : Compass h w) (v) :
    |h.s * (dR h w v - dR h x v)| ≤ 4 * (5 * size (w - x)) * size v := by
  rw [mul_sub, d.radial_formula, c.radial_formula, ← sub_dotProduct]
  exact (dot ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (c.dr_lip d) (by norm_num)) (size_nonneg _))

end Compass

namespace Mercury

/-! ### Arithmetic -/

lemma mul_abs {a b x y : K} (l : |a| ≤ x) (r : |b| ≤ y) : |a * b| ≤ x * y := by
  rw [abs_mul]
  exact mul_le_mul l r (abs_nonneg _) ((abs_nonneg _).trans l)

lemma pair_delta {a b c d x y e f : K}
    (h : |a| ≤ x) (k : |d| ≤ y) (j : |a - c| ≤ e) (l : |b - d| ≤ f) :
    |a * b - c * d| ≤ x * f + e * y := by
  simpa only [mul_sub, sub_mul, sub_add_sub_cancel] using
    (abs_add_le ..).trans (add_le_add (mul_abs h l) (mul_abs j k))

/-- Oriented ratio interval predicate. -/
def Ratio (x y a b : K) :=
  (0 ≤ y ∧ a * y ≤ x ∧ x ≤ b * y) ∨ (y ≤ 0 ∧ b * y ≤ x ∧ x ≤ a * y)

lemma ratio {a b k : K} (bds : k ∈ Icc a b) (x : K) : Ratio (k * x) x a b := by
  rcases le_total 0 x with v | v
  · exact .inl ⟨v, mul_le_mul_of_nonneg_right bds.1 v, mul_le_mul_of_nonneg_right bds.2 v⟩
  · exact .inr ⟨v, mul_le_mul_of_nonpos_right bds.2 v, mul_le_mul_of_nonpos_right bds.1 v⟩

private lemma squeeze {u b : K} (l : b ∈ Icc 1 4) :
    u * b ∈ Icc u (4 * u) ∨ u * b ∈ Icc (4 * u) u := by
  rw [mul_comm u]
  klinear (expand := [Ratio]) [ratio l u]

/-! ### Size and glyphs -/

/-- Budget: Cart size and radial speed. -/
structure Trim (h : Hall K) (x v : KV 4) (m : K) : Prop where
  size : Cart.size v ≤ m
  radial : |dR h x v| ≤ m

lemma Trim.mono {h : Hall K} {x v : KV 4} {m n} (t : Trim h x v m) (k : m ≤ n) :
    Trim h x v n :=
  ⟨t.size.trans k, t.radial.trans k⟩

variable [Grain]

section

variable (h : Hall K) (i : Track) (x : KV 4)

/-- Predicted aperture speed for the top, omitting stretch. -/
def glyph (v : KV 4) := sweep h i x * course x v - dR h x v

/-- Comfortably directed into one side. -/
structure Inward (k : Bool) (v : KV 4) : Prop where
  trim : Trim h x v 1000
  gain : p ^ 12 ≤ tip k (glyph h i x v)

/-- The actual derivative reflects the glyph. -/
structure Echo (k : Bool) (slope : KV 4 → K) : Prop where
  scale (a v) : slope (a • v) = a * slope v
  minus (v u) : slope (v - u) = slope v - slope u
  hears {v} : Trim h x v 2000 →
    ∃ w ∈ Icc 1 4, |slope v * w - tip k (glyph h i x v)| ≤ p ^ 50

end

omit [Grain] in
lemma tip_abs (k : Bool) (a : K) : |tip k a| = |a| := by cases k <;> simp [tip]

lemma p_low (n : ℕ) : Low 0 ((p : K) ^ n) := by
  unfold p
  rw [← map_pow]
  exact (ExactPrice.real (pow_pos Grain.pos n).ne').low

/-! ### Reflection of sweep -/

variable [AxK.Theory]

/-- Reflect both arguments back to signed latitude. -/
lemma signed_sweep {h : Hall K} {x : KV 4} (c : Compass h x) (u : K) :
    (plate 0).speedK (h.R x) (latitude x) * u = sweep h 0 x * (hand x * u) := by
  rw [c.signed]
  rcases (abs_eq (by norm_num)).mp (hand_abs x) with k | k
  · rw [k, one_mul, one_mul]
  · rw [k, neg_one_mul, board.speed_neg_zero (y_lat x), neg_one_mul, neg_mul, mul_neg]

lemma Frame.reflects {h : Hall K} {i : Track} {x : KV 4} {e : Bool} {z : KV 4}
    (f : Frame h i x e z) (u : K) :
    (plate i).speedK (z 2) (Wing.sign e * z 3) * (Wing.sign e * u) =
      sweep h i x * (hand x * u) := by
  rw [← f.spool.R_eq]
  by_cases m : i = 0
  · subst i
    rw [← signed_sweep f.compass, f.spool.lat]
    cases e
    · simp [Wing.sign]
    · have hy : |z 3| < 0.97 := f.band.trans (by norm_num)
      rw [Wing.sign, neg_one_mul, neg_one_mul, board.speed_neg_zero hy, neg_mul_neg]
  · rw [f.pole m, f.side m, ← hand_wing]

variable [Request] [Design] [Block] [GenericTheory] [ArcTheory]

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
include g

variable {i : Track} {x v : KV 4}

private lemma simple_pace (c : Compass h x) (t : Trim h x v 2000) :
    |v 3 - 3 * (K.cos (y x) * angleDot x v)| ≤ p ^ 200 := by
  have s : |h.s| ≤ p ^ 300 := by deckhand g [g.tiny.s_hi, g.tiny.s_pos]
  have a := mul_abs (abs_le.mpr c.lat_box) (mul_abs s t.radial)
  have b : |K.cos (y x) * angleDot x v| ≤ 1 * 2e6 :=
    mul_abs (K.abs_cos_le_one _) (by klinear [t.size, c.pace_bound v])
  have b := mul_abs (mul_abs s c.radial) b
  rw [c.pace v, c.radius_eq, mul_assoc (3 + _), add_mul]
  deckhand g [a, b]

/-! ### Transport

For a velocity with our double control (size, dR), the glyph is
stable through a small box.

* dR: Lipschitz on dr and afford division by spin.
* Angle speed: in this regime even the simple rule (`simple_pace`)
  based on vertical velocity suffices.
* Product with ruling sweep: at the equator write with signed
  latitude first (bridge), since our speed `course` may switch signs.
-/

section
variable (a : Aboard h wire i x) {w} (d : size (w - x) ≤ h.d ^ s 650)
include a d

omit [ArcTheory] in
private lemma box_compass : Compass h w :=
  ((g.compass a).shift (g.bounds a).2 (g.bounds a).1.le (g.tiny.box_shift d)
    (by deckhand g [])).1

variable (t : Trim h x v 1000)
include t

lemma box_radial :
    |dR h w v - dR h x v| ≤ p ^ 200 := by
  have b := (g.compass a).radial_lip (g.box_compass a d) v
  have s : |dR h w v - dR h x v| ≤ h.d ^ s 648 := by
    ksolve (dial := g.tiny.dial) [b, t.size, d, g.tiny.s_lo, size_nonneg (w - x)]
  deckhand g [s]

lemma box_trim : Trim h w v 2000 :=
  ⟨by klinear [t.size], by deckhand g [t.radial, g.box_radial a d t]⟩

lemma box_angle :
    |angleDot w v - angleDot x v| ≤ p ^ 190 := by
  have n := g.nudge a (g.tiny.box_shift d) (by deckhand g [])
  have c := g.compass a
  have e := g.box_compass a d
  have u := g.simple_pace c (t.mono (by norm_num))
  have l := g.simple_pace e (g.box_trim a d t)
  have r := mul_abs ((K.abs_cos_sub_cos_le ..).trans n.latitude)
    (show |angleDot x v| ≤ 1e6 by klinear [t.size, c.pace_bound v])
  rw [sub_mul] at r
  apply le_of_mul_le_mul_left _ (show (0 : K) < 0.57 by norm_num)
  refine (mul_le_mul_of_nonneg_right (e.cos_box.1.trans (le_abs_self _)) (abs_nonneg _)).trans ?_
  rw [← abs_mul, mul_sub]
  deckhand g [r, u, l]

lemma box_course (hy : 0.37 ≤ y x) :
    |course w v - course x v| ≤ p ^ 190 := by
  have e : hand w = hand x := by
    rw [hand, hand, (g.compass a).south_same hy (show |w 3 - x 3| < _ by
      deckhand g [entry_sub w x 3, d])]
  rw [course, course, e, ← mul_sub, abs_mul, hand_abs, one_mul]
  exact g.box_angle a d t

lemma box_glyph :
    |glyph h i w v - glyph h i x v| ≤ p ^ 100 := by
  unfold glyph
  suffices r : |sweep h i x * course x v - sweep h i w * course w v| ≤ p ^ 101 by
    deckhand g [r, g.box_radial a d t]
  have c := g.compass a
  have e := g.box_compass a d
  have s := g.tiny.box_shift d
  have n := g.nudge a s (by deckhand g [])
  have bw : |angleDot w v| ≤ 1e6 := by klinear [e.pace_bound v, t.size]
  have mx := (g.speed a.margin).1
  by_cases mi : i = 0
  · subst i
    rw [course, course, ← signed_sweep c, ← signed_sweep e]
    have bx := signed_sweep c 1
    rw [mul_one, mul_one] at bx
    have bx : |(plate 0).speedK (h.R x) (latitude x)| ≤ 25 := by
      rw [bx, abs_mul, hand_abs, mul_one]
      exact mx
    have diff := (board.ready 0).speed_lip (s := h.R w)
      (x := latitude x) (y := latitude w)
      (by klinear [c.unsigned, c.band]) (by klinear [e.unsigned, e.band]) (g.bounds a).1
    have cy := c.shift (g.bounds a).2 (g.bounds a).1.le s (by deckhand g [])
    apply (pair_delta bx bw diff ((abs_sub_comm ..).trans_le (g.box_angle a d t))).trans
    deckhand g [cy.2.1, s.radial]
  rw [← course_abs] at bw
  have y : 0.37 ≤ y x := by klinear [g.room a, mi]
  apply (pair_delta mx bw ((abs_sub_comm ..).trans_le (g.sweep_nudge a n))
    ((abs_sub_comm ..).trans_le (g.box_course a d t y))).trans
  deckhand g []

end

/-! ### Using an echo -/

section

variable {k : Bool} {slope : KV 4 → K}

lemma box_slope (a : Aboard h wire i x)
    {w} (d : size (w - x) ≤ h.d ^ s 650)
    (t : Inward h i x k v) (e : Echo h i w k slope) :
    p ^ 13 ≤ slope v := by
  obtain ⟨b, l, r⟩ := e.hears (g.box_trim a d t.trim)
  have h := g.box_glyph a d t.trim
  have m := t.gain
  have s := squeeze (u := slope v) l
  cases k <;> simp [tip] at m r <;> deckhand g [m, r, h, s]

lemma center_slope (a : Aboard h wire i x)
    (t : Inward h i x k v) (e : Echo h i x k slope) :
    p ^ 13 ≤ slope v :=
  g.box_slope a (by rw [sub_self, size_zero]; deckhand g []) t e

variable (a : Aboard h wire i x)
include a

lemma slope_le (e : Echo h i x k slope) (t : Trim h x v 2000) :
    |slope v| ≤ 1000000000 := by
  obtain ⟨b, l, r⟩ := e.hears t
  have v₀ : |tip k (glyph h i x v)| ≤ 1e8 := by
    rw [tip_abs, glyph]
    have c : |course x v| ≤ 2e6 := by
      klinear [(g.compass a).pace_bound v, t.size, course_abs x v]
    klinear [mul_abs (g.speed a.margin).1 c, t.radial]
  deckhand g [r, v₀, squeeze (u := slope v) l]

lemma speed_limit (e : Echo h i x k slope) (hv : size v ≤ 1) :
    |slope v| ≤ (bite h)⁻¹ := by
  have c := g.compass a
  have t : Trim h x (h.s • v) 2000 :=
    ⟨by
      rw [size_smul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans (by klinear [c.small]),
    by rw [c.scale_radial]; klinear [c.radial_bound v, hv]⟩
  have k := g.slope_le a e t
  rw [e.scale, abs_mul, abs_of_pos g.tiny.s_pos] at k
  unfold bite
  ksolve (dial := g.tiny.dial) [k, g.tiny.s_lo]

lemma falling_speed (e : Echo h i x true slope) :
    slope (h.s • ray x) ∈ Icc (-2) (-0.2) := by
  obtain ⟨s, d, q⟩ := (g.compass a).radial_trial
  obtain ⟨b, l, r⟩ := e.hears (v := h.s • ray x) ⟨by klinear [s, g.tiny.small_s], by klinear [d]⟩
  simp only [tip, ↓reduceIte, glyph, q, mul_zero, d] at r
  deckhand g [r, squeeze (u := slope (h.s • ray x)) l]

lemma falling (e : Echo h i x true slope) :
    slope (h.s • ray x) < 0 ∧ ExactPrice 0 (slope (h.s • ray x)) := by
  have r := g.falling_speed a e
  exact ⟨by klinear [r], (show Price 0 (2 : K) from Price.ofNat 2).of_abs_le (by klinear [r]),
    (ExactPrice.real (c := 0.1) (by norm_num)).low.of_abs_le (by klinear [r])⟩

end

end Geography

/-! ### The test set -/

/-- Going away from launch. -/
structure Aims (i : Track) (y v : K) : Prop where
  low : y ≤ K.real (Board.launch i) - 0.00001 → v < 0
  high : K.real (Board.launch i) + 0.00001 ≤ y → 0 < v

section
variable (h : Hall K) (i : Track) (x v : KV 4)

/-- Following a ruling (either direction). -/
structure Helm : Prop where
  pace : |course x v| ∈ Icc 0.1 2
  size : Cart.size v ≤ 50
  touch : |glyph h i x v| ≤ p ^ 10

/-- Test velocity: additionally heading away from launch. -/
structure Steer : Prop extends Helm h i x v where
  aims : Aims i (y x) (course x v)

end

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
include g
variable {i j : Track} {x v : KV 4}

omit [AxK.Theory] [GenericTheory] [ArcTheory] in
lemma helm_trim (a : Aboard h wire i x) (t : Helm h i x v) :
    Trim h x v 1000 := by
  have b := mul_abs (g.speed a.margin).1 t.pace.2
  have c := t.touch
  unfold glyph at c
  exact ⟨by klinear [t.size], by deckhand g [b, c]⟩

private lemma set_course (a : Aboard h wire i x)
    {b r : K} (hb : |b| ≤ 0.2) (hr : |r| ≤ 10) :
    ∃ v, size v ≤ 1 ∧ course x v = b ∧ dR h x v = r := by
  obtain ⟨q, u⟩ := (g.compass a).unwrap
  let w := vec4 0 0 r (hand x * b)
  refine ⟨tangent h.s q w, (u.tangent_bound w).trans ?_, ?_, ?_⟩
  · change max |(0 : K)| (4 * |(0 : K)| + |h.s * r| + 4 * |hand x * b|) ≤ 1
    rw [abs_mul (hand x), hand_abs]
    klinear [mul_abs (show |h.s| ≤ 1e-6 by klinear [g.tiny.small_s]) hr, hb]
  · rw [course, angleDot, ← u.latitude_vel, u.vel_tangent]
    change hand x * (hand x * b) = _
    rw [← mul_assoc, ← sq, ← sq_abs, hand_abs, one_pow, one_mul]
  · rw [dR, ← u.radial_vel, u.vel_tangent]; rfl

lemma trial (a : Aboard h wire i x) (k : Bool) :
    ∃ v, Steer h i x v ∧ size v ≤ 1 ∧ Inward h i x k v := by
  obtain ⟨b, l, m⟩ : ∃ b : K, |b| = 0.2 ∧ Aims i (y x) b := by
    rcases le_total (y x) (K.real (Board.launch i)) with l | l
    · exact ⟨-0.2, by klinear, by klinear, by klinear [l]⟩
    · exact ⟨0.2, by klinear, by klinear [l], by klinear⟩
  have r : |sweep h i x * b - tip k (p ^ 12)| ≤ 10 := by
    deckhand g [tip_abs k (p ^ 12), mul_abs (g.speed a.margin).1 l.le]
  obtain ⟨v, u, rfl, d⟩ := g.set_course a l.le r
  have e : tip k (glyph h i x v) = p ^ 12 := by cases k <;> simp [tip, glyph, d]
  have t : Helm h i x v :=
    ⟨by klinear [l], by klinear [u], by deckhand g [e, tip_abs k (glyph h i x v)]⟩
  exact ⟨v, ⟨t, m⟩, u, g.helm_trim a t, e.ge⟩

/-! ### Meeting a different track

We are at their top contact. There the ruling slopes are
well separated, increasing with track. If we're steering on
a smaller track and going poleward, we'll be aimed in there;
similarly if on a larger track going equatorward.
-/

section
omit [AxK.Theory] [GenericTheory] [ArcTheory]

lemma toward_roof (a : Aboard h wire i x) (n : i ≠ j)
    (t : Helm h i x v)
    (b : |h.R x - board.topK j (y x)| < p ^ 6)
    (di : i < j → 0 < course x v) (dj : j < i → course x v < 0) :
    Inward h j x true v := by
  have lo (k : i < j) : sweep h i x + 0.04 * p ^ 5 ≤ sweep h j x :=
    board.incidentK (y_lat x) k (.inr b)
  have hi (k : j < i) : sweep h j x + 0.04 * p ^ 5 ≤ sweep h i x :=
    board.incidentK (y_lat x) k (.inl b)
  refine ⟨g.helm_trim a t, ?_⟩
  change _ ≤ glyph ..
  have pay : (0.04 * p ^ 5) * 0.1 ≤ glyph h j x v - glyph h i x v := by
    unfold glyph
    rw [sub_sub_sub_cancel_right, ← sub_mul]
    rcases lt_or_gt_of_ne n with k | k
    · apply mul_le_mul
      · klinear [lo k]
      · klinear [di k, t.pace]
      · norm_num
      · deckhand g [lo k]
    · rw [← neg_mul_neg (sweep .. - _)]
      apply mul_le_mul
      · klinear [hi k]
      · klinear [dj k, t.pace]
      · norm_num
      · deckhand g [hi k]
  deckhand g [pay, t.touch]

lemma toward (a : Aboard h wire i x) (b : Clear h wire j x) (n : i ≠ j)
    (t : Helm h i x v)
    (di : i < j → 0 < course x v) (dj : j < i → course x v < 0) :
    Inward h j x (badge h j x) v := by
  have u : 0.42 ≤ y x := by
    by_cases k : i = 0
    · subst i; klinear [b.inlet (Ne.symm n)]
    klinear [k, g.room a]
  have top := g.top_of b u
  rw [top]
  exact g.toward_roof a n t (g.radial_tight b top) di dj

/-- With both ruling tracks at contact and nothing buried here,
we have a meeting of assigned stretches (at least one is a mate,
and it can only meet bridge contacts at the top). We are thus
strictly between the launch latitudes. -/
lemma overlap (a : Clear h wire i x) (b : Clear h wire j x)
    (n : i < j) (void : ∀ r, ¬ Strong h wire r x) :
    K.real (Board.launch i) + 0.0006 ≤ y x ∧
    y x ≤ K.real (Board.launch j) - 0.0006 := by
  have k : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) n).ne'
  have l := g.stretch a (g.top_of a (by klinear [b.inlet k])) void
  have m := g.stretch b (b.edge k) void
  obtain ⟨_, _, _, r⟩ := board.overlapK n l m (by deckhand g [])
  exact r

end

lemma crossing [Peaks] [IntegrationTheory] {q}
    (a : Sound h wire i q) (b : Sound h wire j q)
    (n : i ≠ j) (void : ∀ r, ¬ Strong h wire r q.x.2)
    {w} (s : Scope h q w) (t : Steer h i w.2 v) :
    Inward h j w.2 (badge h j q.x.2) v := by
  rw [← g.badge_scope b s]
  have d := g.nudge (g.aboard (g.center a)) s.moves (by deckhand g [])
  apply g.toward (g.aboard (g.clear_scope a s)) (g.clear_scope b s) n t.toHelm
  · intro k
    apply t.aims.high
    deckhand g [g.overlap (g.center a) (g.center b) k void, d.latitude]
  · intro k
    apply t.aims.low
    deckhand g [g.overlap (g.center b) (g.center a) k void, d.latitude]

end Geography

/-! ### Comparison to vertical cosine -/

section
omit [Request] [Design] [Block] [Grain]

variable [ElemTheory] {h : Hall K} {x : KV 4} (c : Compass h x) (l : 0.37 ≤ y x)
include c l

lemma dz_bounds (v) : Ratio (dz x v) (course x v) 0.57 1 := by
  rw [c.z_pace l]; exact ratio c.cos_box _

end

/-- Without our usual speed limits, but with excellent angle. -/
structure Blows (h : Hall K) (i : Track) (x : KV 4) (k : Bool) (v : KV 4) (s : K) : Prop where
  pos : 0 < s
  trim : Trim h x v (1000 * s)
  gain : 0.001 * s ≤ tip k (glyph h i x v)

namespace Geography

variable {h : Hall K} {wire : K → K} (g : Geography h wire)
include g
variable {i : Track} {x v : KV 4}

/-- Normalize to use our box slope estimate. -/
lemma blows_slope (a : Aboard h wire i x) {k s}
    (b : Blows h i x k v s) {w} (d : size (w - x) ≤ h.d ^ ADS.s 650)
    {f} (e : Echo h i w k f) :
    p ^ 13 * s ≤ f v := by
  have c := g.compass a
  have t : Inward h i x k (s⁻¹ • v) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [size_smul, abs_of_pos (inv_pos.mpr b.pos), ← div_eq_inv_mul, div_le_iff₀ b.pos]
      exact b.trim.size
    · rw [c.scale_radial, abs_mul, abs_of_pos (inv_pos.mpr b.pos),
        ← div_eq_inv_mul, div_le_iff₀ b.pos]
      exact b.trim.radial
    · rw [glyph, c.scale_course, c.scale_radial, mul_left_comm, ← mul_sub]
      change _ ≤ tip k (s⁻¹ * glyph h i x v)
      rw [show tip k (s⁻¹ * glyph h i x v) = s⁻¹ * tip k (glyph h i x v) by
        cases k <;> simp [tip]]
      apply le_trans (show p ^ 12 ≤ 0.001 by deckhand g [])
      rw [← div_eq_inv_mul, le_div_iff₀ b.pos]
      exact b.gain
  rw [← le_div_iff₀ b.pos, div_eq_inv_mul, ← e.scale]
  exact g.box_slope a d t e

variable [ElemTheory]

/-! ### Meeting the arch

Compare to dz at these latitudes; it tracks course very well.
When following our rulings poleward we are falling briskly;
if steering and near the arch boundary the direction is indeed
poleward. Conversely an incoming `Beat` test is more horizontal,
in fact points into our contact edge. Use the direction rule:
poleward at a bottom meeting, equatorward at a top one.
-/

lemma box_rush (a : Aboard h wire i x) (l : 0.38 ≤ y x)
    (t : Helm h i x v) (p : 0 < course x v) {w} (d : size (w - x) ≤ h.d ^ s 650) :
    Rush h w v := by
  have n := g.nudge a (g.tiny.box_shift d) (by deckhand g [])
  have u := g.helm_trim a t
  have m := dz_bounds (g.box_compass a d) (by deckhand g [l, n.latitude]) v
  have r := ratio ((g.speed a.margin).2 l) (course x v)
  unfold Ratio at m r
  have e := t.touch
  unfold glyph at e
  constructor <;> deckhand g [p, t.pace, t.size, m, r, e, g.box_course a d u (by klinear [l]),
    g.box_radial a d u]

lemma rush (a : Aboard h wire i x) (l : 0.38 ≤ y x)
    (t : Helm h i x v) (p : 0 < course x v) :
    Rush h x v :=
  g.box_rush a l t p (by rw [sub_self, size_zero]; deckhand g [])

omit [ElemTheory] [ArcTheory] [AxK.Theory] [GenericTheory] in
lemma extreme (a : Clear h wire i x) (l : archGap h wire x ≤ 1e-5) :
    y x ≤ 0.42 ∨ 0.918 ≤ y x := by
  klinear [g.low a, fun t => g.high a t l]

lemma beat (a : Clear h wire i x) (l : archGap h wire x ≤ 1e-5)
    (t : Beat h x v) : Blows h i x (badge h i x) v |dz x v| := by
  have o := g.aboard a
  have ly := (g.front o l).1
  have c := g.compass o
  have np : 0 < |dz x v| := (pow_pos g.tiny.d_pos _).trans_le t.stride
  have r := ratio t.slope (dz x v)
  rw [div_mul_cancel₀ _ (abs_pos.mp np)] at r
  have k := dz_bounds c (by klinear [ly]) v
  have s := ratio ((g.speed o.margin).2 ly) (course x v)
  unfold Ratio at k r s
  refine ⟨np, ⟨t.size, by klinear [r]⟩, ?_⟩
  unfold glyph
  cases b : badge h i x
  · simp [tip]
    klinear [r, k, s, t.low (g.low a (by simp [b])).le]
  · simp [tip]
    klinear [r, k, s, t.high (g.high a b l).le]

lemma beat_slope (a : Clear h wire i x) (l : archGap h wire x ≤ 1e-5)
    (t : Beat h x v) {w} (d : size (w - x) ≤ h.d ^ s 650)
    {f} (e : Echo h i w (badge h i x) f) :
    bite h ≤ f v := by
  apply le_trans _ (g.blows_slope (g.aboard a) (g.beat a l t) d e)
  have r : bite h ≤ h.d ^ s 100 * threshold h := by
    unfold bite threshold
    ksolve (dial := g.tiny.dial) []
  exact r.trans (mul_le_mul (by deckhand g []) t.stride (pow_nonneg g.tiny.d_pos.le _)
    (by deckhand g []))

omit [ElemTheory] [ArcTheory] [GenericTheory] [AxK.Theory] [Request] [Design] [Block] g in
lemma heads_up (t : Steer h i x v) (z : (i = 0 ∧ 0.38 ≤ y x) ∨ 0.918 ≤ y x) :
    0 < course x v := by
  apply t.aims.high
  rcases z with ⟨rfl, m⟩ | m
  · rw [Board.launch]; klinear [m]
  klinear [m, Board.launch_box i]

omit [ElemTheory] [ArcTheory] [GenericTheory] [AxK.Theory] in
lemma mate_front (o : Aboard h wire i x) (l : archGap h wire x ≤ 1e-5)
    (m : i ≠ 0) : 0.918 < y x := by
  obtain ⟨r, rfl⟩ := g.curve
  klinear (expand := [archGap]) [l, (g.berth o.margin).mate_room r m, y_abs x]

lemma box_steer_rush (a : Aboard h wire i x) (l : archGap h wire x ≤ 1e-5)
    (t : Steer h i x v) {w} (d : size (w - x) ≤ h.d ^ s 650) :
    Rush h w v := by
  have m := (g.front a l).1
  exact g.box_rush a m t.toHelm (heads_up t (by klinear [m, g.mate_front a l])) d

/-! ### Another crossing (wall grooves)

Similar estimates with different direction rules. We need more
specific information on the slope (also available on the relevant
latitude range).
-/

section
variable (a : Aboard h wire i x) (b : y x ∈ Ioo 0.564 0.572)
include a b

omit [ElemTheory] [ArcTheory] [GenericTheory] [AxK.Theory] in
lemma falling_fast : sweep h i x ∈ Icc (-2) (-0.223) := by
  have h := (g.berth a.margin).speeds (by klinear [b])
  exact ⟨h.1.1, h.2 b⟩

lemma singing (u : p ^ 30 ≤ |dz x v|) (loud : |dR h x v| + size v ≤ 1000 * |dz x v|)
    (neg : dz x v < 0) (r : dR h x v ≤ -0.20 * dz x v)
    {f} (e : Echo h i x true f) : p ^ 45 ≤ f v := by
  have k := dz_bounds (g.compass a) (by klinear [b]) v
  have s := ratio (g.falling_fast a b) (course x v)
  unfold Ratio at k s
  have j : Blows h i x true v |dz x v| :=
    ⟨abs_pos.mpr neg.ne, ⟨by klinear [loud], by klinear [loud, size_nonneg v]⟩, by
      simp [tip, glyph]
      klinear [k, s, neg, r]⟩
  have t : p ^ 45 ≤ p ^ 13 * p ^ 30 := by
    rw [← pow_add, show 13 + 30 = 43 from rfl]
    deckhand g []
  exact t.trans ((mul_le_mul_of_nonneg_left u (by deckhand g [])).trans
    (g.blows_slope a j (by rw [sub_self, size_zero]; deckhand g []) e))

lemma choir (t : Helm h i x v) :
    p ^ 30 ≤ |dz x v| ∧ |dR h x v| + size v ≤ 1000 * |dz x v| ∧
    dR h x v / dz x v ≤ -0.21 := by
  have k := dz_bounds (g.compass a) (by klinear [b]) v
  have s := ratio (g.falling_fast a b) (course x v)
  unfold Ratio at k s
  have l := t.touch
  unfold glyph at l
  refine ⟨?_, ?_, ?_⟩
  · deckhand g [k, t.pace]
  · deckhand g [k, s, l, t.size, t.pace]
  rcases lt_trichotomy 0 (dz x v) with z | z | z
  · exact (div_le_iff₀ z).mpr (by deckhand g [k, s, l, t.pace, z])
  · deckhand g [k, t.pace, z]
  · exact (div_le_iff_of_neg z).mpr (by deckhand g [k, s, l, t.pace, z])

end

/-! ### Radial normal

The top normal in radial normalization: close to radial.
It's because velocities orthogonal to dr have a very small effect,
relative to radial. Compare by subtracting the radial part.
-/

section
omit [ElemTheory]
variable (a : Aboard h wire i x)
variable {f : KV 4 → K} (e : Echo h i x true f)
include a e

lemma ray_large : f (ray x) ≤ -1e40 := by
  have r := g.falling_speed a e
  rw [e.scale] at r
  apply le_of_mul_le_mul_left _ g.tiny.s_pos
  -- The enormous s^(-1) dominates.
  have l₁ : h.s ≤ h.d := g.tiny.s_d
  have l₂ : h.d ≤ 1e-60 := by buoy g.tiny with [p ^ 2, p ^ 3]
  klinear [r, l₁, l₂]

lemma normal (j) : |f (Pi.single j 1) / f (ray x) - ray x j| ≤ 1 / 10 ^ 18 := by
  rw [← Compass.dr_ray]
  have r := g.ray_large a e
  rw [← Compass.dr_ray] at r
  let w : KV 4 := Pi.single j 1
  let z := dr x j • dr x
  have t : Trim h x (w - z) 2000 := by
    constructor
    · have s : size w ≤ 1 := by
        apply by_entries
        intro i
        simp [w, Pi.single_apply]
        split <;> norm_num
      have d := (g.compass a).size_unit
      have sz : size z ≤ 1 := by
        unfold z; rw [size_smul]
        exact (mul_le_of_le_one_right (abs_nonneg _) d).trans ((Bridge.entry _ j).trans d)
      apply by_entry_diffs
      intro i
      klinear [Bridge.entry w i, Bridge.entry z i, s, sz]
    · have c := g.compass a
      have k := c.radial_formula (w - z)
      unfold w z at k
      rw [dotProduct_sub, dotProduct_single, dotProduct_smul, c.unit, smul_eq_mul, sub_self] at k
      rw [(mul_eq_zero.mp k).resolve_left c.small.1.ne', abs_zero]
      norm_num
  have s := g.slope_le a e t
  rw [e.minus, e.scale] at s
  rw [div_sub' (by klinear [r]), mul_comm (f _), abs_div, div_le_iff₀ (by klinear [r])]
  unfold w at s
  klinear [r, s]

end

end Geography
end Mercury

end Glyphs

/-!
## Drives along the bridge and mates

A walk along our chart. We take this opportunity to lay out the
special direction rules needed of actual swings. In particular, in
a mate crossing the bridge the wrong way, there's a warning by
arch dust, and we get rescue behavior the rest of the walk. In
the opposite direction, near the arch we have an all-clear on that front.

We deduce Aims and the test-velocity conditions, and several
pointwise conditions for dealing with these forward contacts. The
proofs here are about a single walk in one track, at a time; no
assumptions on the solutions for the arch or our own valuation.
-/

section Drives

open ZoomCalc.Cart

namespace Mercury

open AxK Bay Silo Zinc

variable [Zoom]

/-- The pose at signed affine time `t` from `q`. -/
def carriage (q : KV 4) (δ t : K) :=
  Plate.atTime q (q 3 + δ * t)

variable [Request] [Design] [Forecast] [Block] [Grain] [Tube]

section
variable (b : Brochure) (i : Track)

/-- Postal flag up. -/
def Flag (x : Room.Pin) : Prop :=
  ∃ e q, Seat b i x e q ∧ 60 ≤ Bridge.gate i b e x.1 q ∧
    ∀ k, 42 * edgeE i b k x.1 q ≤ edgeD i b k x.1 q

/-- Pose where we can consider going for a drive. -/
structure Fare (x : Room.Pin) (e : Bool) (q : KV 4) : Prop extends Seat b i x e q where
  open_gate : 60 ≤ Bridge.gate i b e x.1 q
  width (k : Bool) : 38 * edgeE i b k x.1 q ≤ edgeD i b k x.1 q

variable [Screen]

/-- The posture required at a drive time. Positive direction means
increasing chart time. This is poleward for the mates. -/
structure Pass (swing : Bool) (δ : K) (x : Room.Pin) (e : Bool) (q : KV 4) : Prop
    extends Fare b i x e q where
  flag : swing → Flag b i x
  lights : swing → 0 < (veil i b e x.1).P 42 q
  forth : swing → δ = 1 → 0 < (veil i b e x.1).dial q
  back : swing → δ = -1 → (veil i b e x.1).dial q < 1
  first : δ = 1 → -1e-8 ≤ q 3
  endpt : δ = -1 → (swing = false ∨ i = 0 ∨ topD i b x.1 q ≤ p ^ 6) → q 3 ≤ 1e-8
  dust : swing → i ≠ 0 → δ = 1 → 2 * p ^ 6 ≤ topD i b x.1 q →
    0.918 ≤ y x.2 ∧ 24 ≤ dustLevel b x
  calm : swing → i ≠ 0 → δ = -1 → 0.918 ≤ y x.2 → dustLevel b x ≤ 25

/-- The walk is following a ruling, with given sign on the
affine parameter. The germ field supports rate estimates
even at endpoints of the walk. -/
structure Drive (w : Walk) (e : Bool) (q : KV 4) (δ : K) : Prop where
  sign : δ = 1 ∨ δ = -1
  pass {t} : t ∈ w.span → Pass b i w.swing δ (w.trace t) e (carriage q δ t)
  germ {t} : t ∈ w.span → ∀ᶠ u in nhdsZ t, pin i b e w.v (carriage q δ u) = w.trace u

def Ride (w : Walk) : Prop :=
  ∃ e q δ, Drive b i w e q δ

end

/-- Velocity as when traveling forward along a ruling. -/
def forward (b : Brochure) (i : Track) (e : Bool) (v : K) (q : KV 4) :=
  tangent b.hall.s (run i b e v q) (Plate.heading (run i b e v) q)

namespace Grant

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Grant h wire dw μ b)
include c

variable {i : Track} {x : Room.Pin} {e : Bool} {q : KV 4}

/-! ### Fares -/

open Plate (atTime)

lemma fare_award (f : Fare b i x e q) : -20 ≤ award b i e false x.1 q :=
  c.award_min f.open_gate f.width

lemma fare_of (m : Seat b i x e q) (k : -12 ≤ award b i e false x.1 q) :
    Fare b i x e q :=
  ⟨m, by klinear [award_gate (by norm_num) k], fun i => c.award_claim i k⟩

lemma flag_fare (f : Flag b i x) : ∃ e q, Fare b i x e q := by
  obtain ⟨e, q, m, k, d⟩ := f
  exact ⟨_, _, m, k, fun j => by klinear [d j, c.edge_pos i j x.1 q]⟩

section
variable [GenericTheory] [AxK.Theory]

lemma fare_paid (f : Fare b i x e q) : Paid h wire i x.2 :=
  c.paid f.toSeat (lt_of_lt_of_le (by norm_num) (c.fare_award f))

lemma fare_aboard (f : Fare b i x e q) : Aboard h wire i x.2 :=
  c.geo.paid_aboard (c.fare_paid f)

end

section
variable [ArcTheory] [IntegrationTheory]

/-- Change from launch latitude is comparable to ruling time. -/
lemma launch_view (m : Seat b i x e q) :
    let y := Wing.sign e * run i b e x.1 q 3
    Ratio (y - K.real (Board.launch i)) (q 3) 0.2 2 := by
  have s := c.shape i e x.1
  obtain ⟨w, r⟩ := Plate.slab_iff.mp m.slab
  have z := s.ready.range_zero
  have zero : Wing.sign e * run i b e x.1 (atTime q 0) 3 = K.real (Board.launch i) := by
    rw [c.start (Plate.atTime_mem w z) rfl, ← mul_assoc, ← sq, ← sq_abs, abs_wing, one_pow, one_mul]
    rfl
  rcases le_total 0 (q 3) with t | t
  · have v := s.track_gain w t z r
    rw [Plate.atTime_self, zero] at v
    left; klinear [t, v]
  · have v := s.track_gain w t r z
    rw [Plate.atTime_self, zero] at v
    right; klinear [t, v]

end

/-! ### Forward velocity -/

variable [AxK.Theory] [GenericTheory] [ArcTheory]

section
variable (m : Seat b i x e q)
include m

lemma forward_angle :
    angleDot x.2 (forward b i e x.1 q) = Plate.heading (run i b e x.1) q 3 := by
  have s := (c.frame m).spool
  rw [forward, c.hall, angleDot, ← s.latitude_vel, s.vel_tangent]

lemma forward_radial :
    dR h x.2 (forward b i e x.1 q) = Plate.heading (run i b e x.1) q 2 := by
  have s := (c.frame m).spool
  rw [forward, c.hall, dR, ← s.radial_vel, s.vel_tangent]

lemma forward_pace :
    Wing.sign e * angleDot x.2 (forward b i e x.1 q) ∈ Icc 0.2 2 := by
  rw [c.forward_angle m]
  exact ((c.shape ..).line m.slab).pace

lemma forward_touch :
    |glyph h i x.2 (forward b i e x.1 q)| ≤ p ^ 10 := by
  rw [glyph, c.forward_radial m, course, c.forward_angle m, ← (c.frame m).reflects, abs_sub_comm]
  exact ((c.shape ..).line m.slab).slope.trans (by buoy c.tiny)

end

lemma forward_helm (f : Fare b i x e q) :
    Helm h i x.2 (forward b i e x.1 q) := by
  have m := f.toSeat
  have s := c.shape i e x.1
  have k := s.line f.slab
  let v := forward b i e x.1 q
  have pc : |course x.2 v| ∈ Icc 0.1 2 := by
    have a := c.forward_pace m
    rw [course_abs, ← one_mul |angleDot ..|, ← abs_wing e, ← abs_mul]
    klinear [a]
  have t := c.forward_touch m
  refine ⟨pc, ?_, t⟩
  let w := Plate.heading (run i b e x.1) q
  have r : |w 2| ≤ 100 := by
    unfold w; rw [← c.forward_radial m]; unfold glyph at t
    deckhand c.geo [t, mul_abs (c.geo.speed (c.fare_aboard f).margin).1 pc.2]
  have l : |w 3| ≤ 2 := by unfold w; rw [← c.forward_angle m, ← course_abs]; exact pc.2
  have tt : |(Wing.sign e : K) * K.sqrt 27| ≤ 6 := by
    rw [abs_mul, abs_wing, one_mul, abs_of_nonneg (K.sqrt_nonneg _)]
    exact Plate.sqrt27
  rw [forward, c.hall]
  apply ((c.frame m).spool.tangent_bound _).trans
  have g := s.lonRate m.slab
  unfold Plate.longitudeRate at g
  have z : |h.s| ≤ 1e-6 := by klinear [c.geo.tiny.small_s]
  klinear [k.time, tt, k.pitch, g, l, mul_abs z r, s.tiny]

/-! ### Boarding with the drive sign -/

variable [Screen] [IntegrationTheory]

section

variable {swing : Bool} {δ : K} {v : KV 4} (m : Pass b i swing δ x e q)
variable (s : δ = 1 ∨ δ = -1) (k : v = δ • forward b i e x.1 q)
include m s k

omit [IntegrationTheory] in
lemma helm : Helm h i x.2 v := by
  have h := c.forward_helm m.toFare
  have a := (c.frame m.toSeat).compass
  have l : |δ| = 1 := (abs_eq (by norm_num)).mpr s
  subst v
  refine ⟨?_, ?_, ?_⟩
  · rw [a.scale_course, abs_mul, l, one_mul]
    exact h.pace
  · rw [size_smul, l, one_mul]
    exact h.size
  · rw [glyph, a.scale_course, a.scale_radial, mul_left_comm, ← mul_sub, abs_mul, l, one_mul]
    exact h.touch

omit [IntegrationTheory] in
lemma poleward (r : i ≠ 0) : 0 < course x.2 v ↔ δ = 1 := by
  have f := c.frame m.toSeat
  rw [k, f.compass.scale_course, course, hand_wing, ← f.side r]
  have a := c.forward_pace m.toSeat
  rcases s with rfl | rfl <;> klinear [a]

/-- In the ordinary-switch regime. Even if we're going towards the
launch latitude, we're already very near it, as required by `Aims`.
Use `launch_view`, comparing latitude from launch with ruling time;
for B allow also the opposite hemisphere. -/
lemma aims (r : swing = false ∨ i = 0 ∨ topD i b x.1 q ≤ p ^ 6) :
    Aims i (y x.2) (course x.2 v) := by
  have f := c.frame m.toSeat
  have a := c.launch_view m.toSeat
  have b := c.forward_pace m.toSeat
  have post := m.first
  have pre := fun d => m.endpt d r
  rw [k, f.compass.scale_course, course]
  dsimp only at a
  rw [← f.spool.lat, f.compass.signed] at a
  unfold Ratio at a
  by_cases u : (Wing.sign e : K) = hand x.2
  · rw [← u]
    rw [u, ← mul_assoc, ← sq, ← sq_abs, hand_abs, one_pow, one_mul] at a
    rcases s with rfl | rfl <;> constructor <;> klinear [a, b, post, pre]
  have i0 : i = 0 := by
    by_contra z
    exact u (by rw [hand_wing, f.side z])
  subst i
  have w : (Wing.sign e : K) = -hand x.2 := by klinear [u, hand_abs x.2, abs_wing e]
  rw [w, neg_mul, ← mul_assoc, ← sq, ← sq_abs, hand_abs, one_pow, one_mul, Board.launch] at a
  rw [w, neg_mul] at b
  rcases s with rfl | rfl <;> constructor <;> rw [Board.launch] <;>
    klinear [a, b, post, pre]

lemma steers (a : Clear h wire i x.2) : Steer h i x.2 v := by
  refine ⟨c.helm m s k, c.aims m s k (.inr ?_)⟩
  by_cases z : i = 0
  · exact .inl z
  right
  have n := c.tightD m.toSeat a
  rw [a.edge z] at n
  exact n.1.2.trans (by deckhand c.geo [])

lemma crossing_bridge (g : swing) (z : i ≠ 0)
    (a : Clear h wire 0 x.2) :
    Inward h 0 x.2 (badge h 0 x.2) v ∨
      (δ = 1 ∧ 0.918 ≤ y x.2 ∧ 24 ≤ dustLevel b x) := by
  have o := c.fare_aboard m.toFare
  have helm := c.helm m s k
  by_cases d : δ = 1
  · right
    refine ⟨d, m.dust g z d ?_⟩
    by_contra! t
    have l : 0.47 ≤ y x.2 := ((c.geo.room o).2.2 z).1
    -- If not low enough for the dust condition, we have to meet
    -- this early, so before launch. Can't go forward.
    have e := c.geo.early a (c.geo.top_of a (by klinear [l])) z
      (by deckhand c.geo [t, c.depths m.toSeat])
    have n := c.launch_view m.toSeat
    dsimp only at n
    rw [(c.frame m.toSeat).pole z] at n
    unfold Ratio at n
    klinear [n, e, m.first d, Board.launch_mate i z]
  have neg : course x.2 v < 0 := by klinear [helm.pace, d, c.poleward m s k z]
  exact .inl (c.geo.toward o a z helm (fun n => ((Fin.zero_le i).not_gt n).elim) (fun _ => neg))

lemma crossing_arch [ElemTheory] (g : swing) (l : archGap h wire x.2 ≤ 1e-5) :
    Rush h x.2 v ∨
      (δ = -1 ∧ 0.918 ≤ y x.2 ∧ dustLevel b x ≤ 25) := by
  have helm := c.helm m s k
  have a := c.fare_aboard m.toFare
  have ly := (c.geo.front a l).1
  by_cases z : i = 0
  · subst i
    left
    apply c.geo.rush a ly helm
    apply (c.aims m s k (.inr (.inl rfl))).high
    rw [Board.launch]; klinear [ly]
  by_cases d : δ = 1
  · left; exact c.geo.rush a ly helm ((c.poleward m s k z).mpr d)
  have n := s.resolve_left d
  have y := (c.geo.mate_front a l z).le
  exact .inr ⟨n, y, m.calm g z n y⟩

end

/-! ### Walk regularity -/
section
omit [IntegrationTheory] [GenericTheory] [Screen]

abbrev locus (b : Brochure) (i : Track) (e : Bool) (v : K) :=
    (fun q => (pin i b e v q).2)

omit [ArcTheory] in
lemma cart_holAt : ∀ q, HolAt (Bridge.cart b.hall.s) q :=
  fun q => ⟨_, cart_hol (Price.one.of_abs_le (by klinear [c.tiny.small_s])) q⟩

lemma locus_hol (k : q ∈ (plate i).slab 0) (e v) : HolAt (locus b i e v) q :=
  (c.cart_holAt _).comp ((c.shape ..).hol k)

lemma locus_forward (k : q ∈ (plate i).slab 0) (e v) :
    difZ (locus b i e v) q Plate.forwardV = forward b i e v q := by
  have r := ((((c.shape i e v).hol k).hasDifZ Plate.forwardV).comp (c.cart_holAt _)).difZ
  rw [(cart_dif _ _ _).difZ] at r
  exact r

omit [ArcTheory] in
lemma locus_lifts (i e v) : LiftsOn (locus b i e v) ((plate i).slab 0) :=
  (cart_lifts _).comp (c.shape ..).lifts (fun _ _ => mem_univ _)

end

section
omit [IntegrationTheory] [GenericTheory]

variable {w : Walk} {δ : K} (k : Drive b i w e q δ)
include k

lemma velocity {t} (m : t ∈ w.span) :
    w.velocity t = δ • forward b i e w.v (carriage q δ t) := by
  have l := c.locus_hol (k.pass m).slab e w.v
  have h : HasDifZ (carriage q δ) t 1 (δ • Plate.forwardV) := by
    apply hasDifZ_pi_iff.mpr
    intro i; fin_cases i
    all_goals simp [Plate.forwardV, carriage, Plate.atTime]
    · exact .const _
    · exact .const _
    · exact .const _
    · simpa using (HasDifZ.const (q 3)).add ((HasDifZ.const δ).mul
        (HasDifZ.id (x := t) (v := 1)))
  have r := (h.comp l).congr (g := w.run) ((k.germ m).mono fun _ h => congrArg Prod.snd h)
  rw [Walk.velocity, r.difZ, ← c.locus_forward (k.pass m).slab]
  exact map_smul l.difZLinear _ _

lemma hol {t} (m : t ∈ w.span) : HolAt w.run t := by
  apply ((c.locus_hol (k.pass m).slab e w.v).comp (f := carriage q δ) _).congr
  · exact (k.germ m).mono fun _ h => congrArg Prod.snd h
  apply holAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact .const (q 0)
  · exact .const (q 1)
  · exact .const (q 2)
  · exact (HolAt.const (q 3)).add ((HolAt.const δ).mul .id)

omit [ArcTheory] in
lemma regular : LiftsOn w.run w.span := by
  refine ((c.locus_lifts i e w.v).comp ?_ (fun _ m => (k.pass m).slab)).congr
    (fun _ m => (k.pass m).cart_eq)
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact .const (q 0)
  · exact .const (q 1)
  · exact .const (q 2)
  · exact (LiftsOn.const (q 3)).add ((LiftsOn.const δ).mul .id)

end

section
variable {w : Walk} {δ : K} (k : Drive b i w e q δ)
include k

omit [GenericTheory] in
lemma progress (z : i ≠ 0) (fwd : δ = 1)
    {t u} (m : t ∈ w.span) (n : u ∈ w.span) (l : t ≤ u) :
    y (w.run t) ≤ y (w.run u) := by
  have a := k.pass m
  have b := k.pass n
  have r := Plate.slab_iff.mp a.slab
  have h := ((c.shape i e w.v).track_gain (q := q) r.1
    (show q 3 + δ * t ≤ q 3 + δ * u by rw [fwd]; klinear [l]) r.2 (Plate.slab_iff.mp b.slab).2).1
  change y (w.trace t).2 ≤ y (w.trace u).2
  rw [← (c.frame a.toSeat).pole z, ← (c.frame b.toSeat).pole z]
  subst δ
  exact sub_nonneg.mp (le_trans (by klinear [l]) h)

end

end Grant

/-! ### Drive construction from a fare

For the paths we'll also use drives that need not obey any switch rule,
only following a ruling away from launch. Everything under `swing` in
`Pass` is now vacuous.
-/

open Plate (atTime)

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Tube]

lemma carriage_time (q : KV 4) (δ t) : carriage q δ t 3 = q 3 + δ * t := rfl

lemma carriage_zero (q : KV 4) (δ) : carriage q δ 0 = q := by
  rw [carriage, mul_zero, add_zero, Plate.atTime_self]

lemma same_label (q : KV 4) (t : K) : ∀ j, j ≠ 3 → atTime q t j = q j := by
  intro j; fin_cases j <;> (intro; first | rfl | contradiction)

lemma carriage_label (q : KV 4) (δ t) : ∀ j, j ≠ 3 → carriage q δ t j = q j :=
  same_label _ _

lemma carriage_update (q : KV 4) (δ t) :
    carriage q δ t = Function.update q 3 (carriage q δ t 3) := by
  funext j
  rcases eq_or_ne j 3 with rfl | n
  · rw [Function.update_self]
  · rw [Function.update_of_ne n, carriage_label q δ t j n]

end

namespace Grant

variable {h : Hall K} {wire : K → K} {dw : ℝ} {μ : K} {b : Brochure}
variable (c : Grant h wire dw μ b)
include c
variable {i : Track} {x : Room.Pin} {e : Bool} {q : KV 4}

variable [ArcTheory] [IntegrationTheory] (a : Fare b i x e q)
include a

lemma rideable {t} (m : t ∈ Set.uIcc 0 (q 3)) :
    Fare b i (pin i b e x.1 (atTime q t)) e (atTime q t) := by
  obtain ⟨r, k⟩ := c.shave a.viable a.slab e x.1 m
  have l : 60 ≤ gate i b e x.1 (atTime q t) := by klinear [k, a.open_gate]
  refine ⟨⟨rfl, r, a.viable, le_trans (by norm_num) l⟩, l, fun k => ?_⟩
  obtain ⟨d, e⟩ := edge_along i b k x.1 (same_label q t)
  exact (congrArg (38 * ·) e).trans_le ((a.width k).trans_eq d.symm)

lemma ride [Screen] (n : q 3 ≠ 0) (d : Bool) :
    ∃ w : Walk, 0 < w.length ∧ w.day = d ∧ w.v = x.1 ∧ w.trace w.length = x ∧
      Ride b i w ∧
      ∀ u ∈ Set.uIcc 0 (q 3), ∃ t ∈ w.span, w.trace t = pin i b e x.1 (atTime q u) := by
  obtain ⟨δ, g, z⟩ : ∃ δ : K, (δ = 1 ∨ δ = -1) ∧ δ * |q 3| = q 3 := by
    rcases abs_cases (q 3) with k | k
    · exact ⟨1, .inl rfl, by klinear [k]⟩
    · exact ⟨-1, .inr rfl, by klinear [k]⟩
  let w : Walk := {
    length := |q 3|
    run t := (pin i b e x.1 (atTime q (δ * t))).2
    v := x.1
    day := d
    swing := false
  }
  have e_t (t) : w.trace t = pin i b e x.1 (atTime q (δ * t)) := rfl
  let s := atTime q 0
  have r (t) : carriage s δ t = atTime q (δ * t) := by
    rw [carriage, show s 3 = 0 from rfl, zero_add]; rfl
  refine ⟨w, abs_pos.mpr n, rfl, rfl, ?_, ⟨e, s, δ, g, ?_, ?_⟩, ?_⟩
  · rw [e_t, show w.length = _ from (rfl : w.length = |q 3|), z, Plate.atTime_self, a.pin_eq]
  · intro t ht
    rw [e_t, r]
    change t ∈ Icc 0 |q 3| at ht
    constructor
    · apply c.rideable a
      rw [Set.mem_uIcc]
      rcases g with rfl | rfl <;> klinear [z, ht]
    all_goals intro h; try cases (show false = true from h)
    · change _ ≤ δ * t
      rw [h]; klinear [ht]
    · intro
      change δ * t ≤ _
      rw [h]; klinear [ht]
  · exact fun _ => Filter.Eventually.of_forall (fun u => by rw [r]; rfl)
  · intro u hu
    rw [Set.mem_uIcc] at hu
    refine ⟨|u|, show |u| ∈ Icc 0 |q 3| by klinear [hu], ?_⟩
    rw [e_t, show δ * |u| = u by rcases g with rfl | rfl <;> klinear [z, hu]]

end Grant

end Mercury

end Drives

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge
