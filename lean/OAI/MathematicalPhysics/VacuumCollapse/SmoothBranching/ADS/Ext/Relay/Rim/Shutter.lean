module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Environment
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The cap window: footprints and deck

We check that through the working rectangle we have:

* `Ride` coordinates in the pose used by the pane field;
* tags with controlled growth (allowing unbounded time);
* exactly the longitude deck ambiguity, with tags sufficient
  to cover a full period.

We thereby obtain coherent readings of launch depths on a slightly
smaller rectangle (via the hammock apparatus, once its other
conditions are met).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSize KSolve
open DSL Ultra ZoomCalc Geod T.Glide
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom]

/-! ## Some painting facts -/

abbrev Tint (x : K) := x ∈ Set.Icc (0:K) 1

theorem tint_one {x y : K} (hx : x = 1) (hy : y = 1) : x*y = 1 := by rw [hx, hy, mul_one]

theorem Tint.mul {x y} (hx : Tint x) (hy : Tint y) : Tint (x*y) :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

theorem rise_tint (a b x) : Tint (pen.rise a b x) :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem band_tint (a b x) : Tint (pen.band a b x) :=
  (rise_tint ..).mul (rise_tint ..)

section
variable {a b x : K} (ab : a < b)
include ab

theorem rise_mono : Monotone (pen.rise a b) :=
  fun _ _ h => K.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) (sub_nonneg.mpr ab.le))

theorem rise_support (h : pen.rise a b x ≠ 0) : a < x :=
  lt_of_not_ge fun hx => h (K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr ab.le)))

theorem rise_one (h : b ≤ x) : pen.rise a b x = 1 :=
  K.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr ab)).mpr
    (sub_le_sub_right h _))

theorem fall_support (h : pen.rise b a x ≠ 0) : x < b :=
  lt_of_not_ge fun hx => h (K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) (sub_nonpos.mpr ab.le)))

theorem fall_one (h : x ≤ a) : pen.rise b a x = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff_of_neg (sub_neg.mpr ab)).mpr
    (by simpa using sub_le_sub_right h b))

theorem band_one (h : |x| ≤ a) : pen.band a b x = 1 := by
  rw [Kit.band, fall_one ab ((le_abs_self x).trans h),
    fall_one ab ((neg_le_abs x).trans h), mul_one]

end

variable [Request] [Design] [Block]

omit [Request] [Design] [Block] in
theorem near_lt [GenericTheory] {ι : Type} {l : Filter ι} {f : ι → K} {y b}
    (h : LimZ l f y) (hy : y < b) : ∀ᶠ x in l, f x < b := by
  filter_upwards [Bounds.near_size h (sub_pos.mpr hy)] with x hx
  ksize [hx]

omit [Request] [Design] [Block] in
theorem near_abs [GenericTheory] {ι : Type} {l : Filter ι} {f : ι → K} {y b}
    (h : LimZ l f y) (hy : |y| < b) : ∀ᶠ x in l, |f x| < b := by
  filter_upwards [Bounds.near_size h (sub_pos.mpr hy)] with x hx
  ksize [hx]

/-! ## Rectangles on launches -/

namespace Park
variable (p : Park)

structure Strip (m t : K) (a : Coord K) : Prop where
  depth : |p.M₀ a| < m
  time : |p.σ a| < t

/-- Slightly smaller than the box: here `fit` is identity. -/
abbrev Pad := p.Strip 90 9

variable {p} {a : Coord K} {m t : K}

theorem Strip.mono (h : p.Strip m t a) {n u} (hm : m ≤ n) (ht : t ≤ u) :
    p.Strip n u a :=
  ⟨h.depth.trans_le hm, h.time.trans_le ht⟩

theorem strip_box (h : p.Strip 110 11 a) : p.Box a := by
  constructor
  · simpa only [Label, M₀, abs_div, abs_of_pos (pow_pos p.L_pos _),
      div_lt_iff₀ (pow_pos p.L_pos _)] using h.depth
  · simpa only [Time, σ, abs_div, abs_of_pos p.L_pos, div_lt_iff₀ p.L_pos] using h.time

theorem Strip.box (h : p.Pad a) : p.Box a :=
  strip_box (h.mono (by norm_num) (by norm_num))

theorem Strip.near [GenericTheory] (h : p.Strip m t a) :
    ∀ᶠ b in nhdsZ a, p.Strip m t b := by
  have v : LimZ (nhdsZ a) p.M₀ (p.M₀ a) := by
    unfold M₀
    simp only [div_eq_mul_inv]
    exact (LimZ.id.fst.apply _).mul (.const _)
  have w : LimZ (nhdsZ a) p.σ (p.σ a) := by
    unfold σ
    simp only [div_eq_mul_inv]
    exact LimZ.id.snd.mul (.const _)
  exact ((near_abs v h.depth).and (near_abs w h.time)).mono fun _ u => ⟨u.1, u.2⟩

theorem Box.prefix (h : p.Box a) {u} (hu : u ∈ Set.Icc (0 : K) 1) :
    p.Box (a.1, a.2*u) :=
  ⟨h.label, by change |_ * _| < _; ksolve [show |_| < _ from h.time, hu.1, hu.2]⟩

/-- Slide launches in the long directions. -/
@[simp] theorem M₀_add (a : Coord K) {e : Launch K} (he : e 2 = 0) :
    p.M₀ (a + (e, 0)) = p.M₀ a := by
  simp [M₀, he]

@[simp] theorem σ_add (a : Coord K) (e : Launch K) :
    p.σ (a + (e, 0)) = p.σ a := by simp [σ]

theorem Box.add (h : p.Box a) {e : Launch K} (he : e 2 = 0) : p.Box (a + (e, 0)) :=
  strip_box ⟨by rw [M₀_add _ he]; exact h.M₀, by rw [σ_add]; exact h.σ⟩

theorem m_L : p.m.L = p.L := rfl

theorem crop_bound {m n} (h : m < n) (hn : 0 ≤ n) (l : Launch K) :
    |p.m.crop pen m n l 2 / p.L^2| ≤ n := by
  rw [Stone.crop, Function.update_self, mul_div_assoc, abs_mul, m_L]
  by_cases e : pen.band m n (l 2 / p.L^2) = 0
  · rwa [e, abs_zero, zero_mul]
  · have b := band_tint m n (l 2 / p.L^2)
    rw [abs_of_nonneg b.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) b.2).trans (band_support h e).le

theorem crop_id {m n} (h : m < n) {l : Launch K} (hl : |l 2 / p.L^2| ≤ m) :
    p.m.crop pen m n l = l := by
  rw [Stone.crop, m_L, band_one h hl, one_mul, Function.update_eq_self]

theorem crop_shift (m n : K) (l : Launch K) {e : Launch K} (he : e 2 = 0) :
    p.m.crop pen m n (l+e) = p.m.crop pen m n l + e := by
  ext j
  by_cases hj : j = 2
  · subst j; simp [Stone.crop, he]
  · simp [Stone.crop, hj]

theorem embed_shift (i) (l : Launch K) {e : Launch K} (he : e 2 = 0) :
    p.m.embed pen i (l+e) = p.m.embed pen i l + pack e 0 := by
  rw [Stone.embed, Stone.embed, crop_shift _ _ _ he]
  ext j
  induction j using Fin.lastCases <;>
    simp only [pack, Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last, add_zero]

theorem embed_depth (i) (l : Launch K) :
    |p.m.embed pen i l 2| ≤ 120 * p.L^2 := by
  apply (div_le_iff₀ (pow_pos p.L_pos _)).mp
  have h := crop_bound (p := p) (m := 115) (n := 120) (by norm_num) (by norm_num) l
  rw [abs_div, abs_of_pos (pow_pos p.L_pos _)] at h
  exact h

end Park

variable {p : Park} {i : Seat}

/-! ## Translating launches

The principal case here is the longitude deck ambiguity.
-/

namespace Park
variable [GenericTheory] [ArcTheory]

theorem Coastline.launch_shift (c : p.Coastline)
    {south : Bool} {e : Launch K} (he : e 2 = 0)
    {m : Motion} (hq : ∀ x, |x 2| ≤ p.ε 609 →
      p.m.chart south (x + pack e 0) = m.pos (p.m.chart i.south x))
    {r : Ride p i} {r' : Ride p {i with south}} (ht : r'.t = r.t)
    (l : Launch K) :
    r'.f.train.q (l+e) = m.pos (r.f.train.q l) ∧
    r'.f.train.lead (l+e) = m.A *ᵥ r.f.train.lead l ∧
    r'.f.train.j (l+e) = r.f.train.j l := by
  let x := p.m.embed pen i l
  have hd : |x 2| < p.ε 609 := (embed_depth i l).trans_lt (by ks p [])
  have hol := (c.sea i.south (u := x) (hd.le.trans (by ks p []))).hol
  have hol' : HolAt _ _ :=
    (c.sea south (u := x + pack e 0) (by
      change |_ + e 2| ≤ _; rw [he, add_zero]
      exact hd.le.trans (by ks p []))).hol
  refine ⟨?_, ?_, ?_⟩
  · change p.m.chart south (p.m.embed pen i _) = _
    rw [embed_shift _ _ he]; exact hq x hd.le

  · change T.Glide.jac (p.m.chart south) (p.m.embed pen i _) *ᵥ
      p.m.transverse pen i r'.t =
      m.A *ᵥ (T.Glide.jac (p.m.chart i.south) x *ᵥ p.m.transverse pen i r.t)
    rw [embed_shift _ _ he, ht, T.Glide.jac_mulVec hol', T.Glide.jac_mulVec hol]
    generalize p.m.transverse pen i r.t = v
    have k : HasDifZ (fun u => m.pos (p.m.chart i.south u)) x v
        (m.A *ᵥ difZ (p.m.chart i.south) x v) := by
      simpa using! ((hol.hasDifZ v).linear m.A.mulVecLin).add (.const m.c)
    rw [← k.difZ]
    apply difZ_congr_line
    filter_upwards [near_abs ((limZ_line x v).apply 2) hd] with t h
    rw [add_right_comm]
    exact hq _ h.le
  · have u : p.m.trial pen i r'.t (l+e) = p.m.trial pen i r.t l := by
      simp only [Stone.trial, Pi.add_apply, he, add_zero, ht]
    funext j
    change _ * p.m.trial pen i r'.t (l+e) j.castSucc = _
    rw [u]
    rfl

private def stand : Motion := ⟨1, 0⟩

omit [GenericTheory] [ArcTheory] [Request] [Design] [Block] in
@[simp] private theorem stand_pos (x) : stand.pos x = x := by simp [Motion.pos, stand]

omit [GenericTheory] [ArcTheory] [Request] [Design] [Block] in
@[simp] theorem long_depth (z : K) : (Pi.single 1 z : Launch K) 2 = 0 := by simp

theorem Coastline.deck_launch (c : p.Coastline) (r : Ride p i) {z} (hz : p.Deck z)
    (l : Launch K) :
    r.f.train.q (l + Pi.single 1 z) = r.f.train.q l ∧
    r.f.train.lead (l + Pi.single 1 z) = r.f.train.lead l ∧
    r.f.train.j (l + Pi.single 1 z) = r.f.train.j l := by
  have h (x) (hx : |x 2| ≤ p.ε 609) :
      p.m.chart i.south (x + pack (Pi.single 1 z) 0) = stand.pos (p.m.chart i.south x) := by
    rw [stand_pos, show pack (Pi.single 1 z) 0 = Pi.single 1 z by
      ext j; fin_cases j <;> simp [pack, Fin.snoc]; rfl]
    exact c.shift _ (hx.trans (by ks p [])) hz
  have a := c.launch_shift (i := i) (long_depth z) h (r := r) (r' := r) rfl l
  rwa [stand_pos, show stand.A = 1 from rfl, Matrix.one_mulVec] at a

end Park

namespace Ride.Safe
variable [MatchAPI] [GenericTheory] [ArcTheory]
variable {r : Ride p i} {w : ℝ} (s : r.Safe w)
include s

omit [MatchAPI] [GenericTheory] [ArcTheory] in
theorem valid : 0 ≤ w :=
  have h := (s.start le_rfl).nonneg
  by linarith only [h]

open Park in
theorem Z_deck (c : p.Coastline) {a} (ha : p.Box a) {z} (hz : p.Deck z) :
    r.f.Z (a + (Pi.single 1 z, 0)) = r.f.Z a := by
  have h : stand.Match w r.f.train r.f.train a (Pi.single 1 z) :=
    { det := by simp [stand]
      price := Price.one.mono (neg_nonpos.mpr s.valid)
      launch := ⟨0, fun l _ => by
        rw [stand_pos, show stand.A = 1 from rfl, Matrix.one_mulVec]
        exact c.deck_launch r hz l⟩
      metric := fun _ _ => ⟨0, fun x _ => by rw [stand_pos]; simp [stand]⟩ }
  obtain ⟨_, k⟩ := s.ready ha le_rfl
  obtain ⟨_, m⟩ := s.ready (ha.add (long_depth z)) le_rfl
  exact (congrArg Prod.fst (h.ride k m _ mem_disc_self)).trans (stand_pos _)

end Ride.Safe

namespace Park

omit [Request] [Design] [Block] in
theorem pi_bounds : (3:K) ≤ K.pi ∧ K.pi ≤ 7/2 :=
  ⟨(Reads.ofNat 3).le Reads.pi_const (.of_forall Real.pi_gt_three.le),
    Reads.pi_const.le ((Reads.ofNat 7).div (.ofNat 2) (by norm_num))
      (.of_forall (Real.pi_lt_d2.le.trans (by norm_num)))⟩

omit [Request] [Design] [Block] in
theorem longitude_sub (x y) : p.longitude (x-y) = p.longitude x - p.longitude y := by
  rw [longitude, sub_mul, sub_div]
  rfl

omit [Request] [Design] [Block] in
theorem Deck.sub {x y} (hx : p.Deck x) (hy : p.Deck y) : p.Deck (x-y) := by
  rw [Deck, Turn, longitude_sub, sub_div]
  exact IntK.sub hx hy

namespace Coastline
variable (c : p.Coastline)
include c

theorem unit_pos : 0 < p.b.pocketUnit := (p.pos _).trans_le c.unit.1

theorem zero {z} (hz : p.Deck z) (h : |p.longitude z| < 6) : z = 0 := by
  let u := p.longitude z / (2*K.pi)
  have m : |u| < 1 := by unfold u; ksolve [pi_bounds, h]
  have k : IntK u := hz
  have e : u = 0 :=
    (lt_trichotomy u 0).resolve_left (fun g => by ksolve [k.add_one_le .zero g, m])
      |>.resolve_right (fun g => by ksolve [IntK.zero.add_one_le k g, m])
  unfold u longitude at e
  ksolve [e, c.unit_pos, pi_bounds]

theorem reduce (x : K) : ∃ z, p.Deck z ∧ |p.longitude (x + z)| ≤ 7/2 := by
  obtain ⟨n, hn, t⟩ := IntK.exists_nearest (p.longitude x / (2*K.pi))
  let y := n * (2*K.pi) * 3 / p.b.pocketUnit
  have h : p.longitude y = n * (2*K.pi) := by
    rw [longitude, show y * p.b.pocketUnit = _ from div_mul_cancel₀ _ c.unit_pos.ne',
      mul_div_cancel_right₀ _ (by norm_num)]
  have f : 0 < 2*K.pi := by ksolve [pi_bounds]
  refine ⟨-y, ?_, ?_⟩
  · rw [Deck, Turn, ← zero_sub y, longitude_sub, h, show p.longitude 0 = 0 by simp [longitude],
      zero_sub, neg_div, mul_div_cancel_right₀ _ f.ne']
    exact hn.neg
  rw [← sub_eq_add_neg, longitude_sub, h]
  rw [div_sub' f.ne', abs_div, abs_of_pos f, div_le_iff₀ f] at t
  ksolve [pi_bounds, t]

end Coastline

omit [Request] [Design] [Block] in
theorem bar_bound (b : Band) : |(b.bar : K)| ≤ 0.5 := by cases b <;> norm_num [Band.bar]

theorem z_eq (south x) :
    p.m.z pen ⟨i.gate,south,x⟩ = p.z i x + i.band.bar := by
  let d := x 3 - p.m.center pen i.gate
  change d / p.L = _
  rw [Park.z, y, ← sub_sub, sub_div _ (_ * _), mul_div_cancel_right₀ _ p.L_pos.ne',
    sub_add_cancel]

end Park

namespace Ride

variable {r : Ride p i}

/-- Representative mouth coordinates. -/
@[expose] def here (r : Ride p i) (a : Coord K) : Site K :=
  ⟨i.gate,i.south,r.f.pos a⟩

namespace Sails

variable (s : r.Sails) {a} (ha : p.Box a)
include s ha

theorem sea_at : p.Sea (r.f.pos a) := s.sea ha.label ha.time

theorem point : p.m.point (r.here a) = r.f.Z a := (s.at_box ha).chart

theorem level_Z (c : p.Coastline) : p.b.level (r.f.Z a) = r.f.pos a 2 := by
  rw [← s.point ha]
  exact (c.sea _ (s.sea_at ha)).level

end Sails

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

namespace Sails
variable (s : r.Sails) {a b} (ha : p.Box a)
include s ha

theorem near : p.Near (r.here a) :=
  ⟨s.sea_at ha, by
    rw [here, Park.z_eq (i := i)]
    ksolve [s.lat_bound ha, Park.bar_bound i.band]⟩

theorem small_depth : |r.f.pos a 2| ≤ 200 * p.L^2 := by
  have h : |p.v (r.f.pos a)| ≤ 200 := by
    ks p [s.deep ha, ha.M₀, ha.σ, s.pilot.accel i]
  rwa [Park.v, abs_div, abs_of_pos (pow_pos p.L_pos _),
    div_le_iff₀ (pow_pos p.L_pos _)] at h

omit [D.Geo.MeridianTheory] in
theorem longitude : |r.f.pos a 1 - a.1 1| ≤ p.ε 609 := by
  have k := s.pos_rough ha.label ha.time
  rw [Prod.mk.eta] at k
  exact BigZ.size_vector_le_iff.mp k 1

theorem duplicate (hb : p.Box b) (c : p.Coastline) (eq : r.f.Z a = r.f.Z b) :
    ∃ z, p.Deck z ∧ r.f.pos a = r.f.pos b + Pi.single 1 z :=
  (c.only (s.near ha) (s.near hb) (by rwa [s.point ha, s.point hb])).2.2

end Sails

namespace Safe

variable [MatchAPI] {w} (s : r.Safe w) (c : p.Coastline) {a b} (ha : p.Box a)
include s c ha

open Park

theorem pos_deck {z} (hz : p.Deck z) :
    r.f.pos (a + (Pi.single 1 z, 0)) = r.f.pos a + Pi.single 1 z := by
  have hb := ha.add (long_depth z)
  obtain ⟨u, hu, e⟩ := s.duplicate hb ha c (s.Z_deck c ha hz)
  have t := s.longitude hb
  rw [e] at t
  simp only [Prod.fst_add, Pi.add_apply, Pi.single_eq_same] at t
  have b : |u-z| ≤ 2*p.ε 609 := by ksolve [t, s.longitude ha]
  rwa [sub_eq_zero.mp (c.zero (hu.sub hz) (by unfold longitude; ks p [b,c.unit.1,c.unit.2]))] at e

theorem only (hb : p.Box b) (eq : r.f.Z a = r.f.Z b) :
    ∃ z, p.Deck z ∧ b = a + (Pi.single 1 z, 0) :=
  let ⟨z,h,e⟩ := s.duplicate hb ha c eq.symm
  ⟨_, h, s.injective hb (ha.add (long_depth z)) (by rw [s.pos_deck c ha h, e])⟩

end Safe
end Ride

/-! ## Fitting and painting on a pane -/

namespace Ride
variable (r : Ride p i) (τ : K)

/-- Install a window and tags. -/
@[expose] def pane : Pane K := ⟨p.m, paint, i, r.t, r.g, τ⟩

open Park
variable {a b : Coord K}

theorem fit_box (a : Coord K) : p.Box ((r.pane τ).fit a) := by
  apply strip_box
  constructor
  · exact (crop_bound (by norm_num) (by norm_num) a.1).trans_lt (by norm_num)
  · change |pen.band 9 10 (p.σ a) * a.2 / p.L| < _
    rw [mul_div_assoc]
    change |_ * p.σ a| < _
    by_cases e : pen.band 9 10 (p.σ a) = 0
    · rw [e, zero_mul, abs_zero]; norm_num
    · have t := band_tint 9 10 (p.σ a)
      rw [abs_mul, abs_of_nonneg t.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) t.2)
        ((band_support (by norm_num) e).trans (by norm_num))

theorem fit_eq (h : p.Pad a) : (r.pane τ).fit a = a := by
  apply Prod.ext (crop_id (by norm_num) h.depth.le)
  change pen.band 9 10 (p.σ a) * _ = _
  rw [band_one (by norm_num) h.time.le, one_mul]

theorem fit_shift (a) {e : Launch K} (he : e 2 = 0) :
    (r.pane τ).fit (a + (e,0)) = (r.pane τ).fit a + (e,0) := by
  apply Prod.ext (crop_shift _ _ a.1 he)
  simp [Pane.fit, Pane.σ]

theorem pos_pad (h : p.Pad a) : (r.pane τ).pos a = r.f.Z a := by
  rw [Pane.pos, fit_eq _ _ h]; rfl

theorem pos_near [GenericTheory] (h : p.Pad a) : (r.pane τ).pos =ᶠ[nhdsZ a] r.f.Z :=
  h.near.mono fun _ => r.pos_pad τ

theorem rect_tint (m n u v a) : Tint ((r.pane τ).rect m n u v a) :=
  (band_tint m n (p.M₀ a)).mul (band_tint u v (p.σ a))

variable {m n u v : K}

theorem rect_one (ha : |p.M₀ a| ≤ m) (hb : |p.σ a| ≤ u)
    (hm : m < n) (hu : u < v) : (r.pane τ).rect m n u v a = 1 :=
  tint_one (band_one hm ha) (band_one hu hb)

theorem ink_one (ha : |p.M₀ a| ≤ 83) (hb : |p.σ a| ≤ 8.3) :
    (r.pane τ).ink a = 1 :=
  r.rect_one τ ha hb (by norm_num) (by norm_num)

variable {r τ}

theorem rect_support (hm : m < n) (hu : u < v) (h : (r.pane τ).rect m n u v a ≠ 0) :
    p.Strip n v a :=
  ⟨band_support hm (left_ne_zero_of_mul h), band_support hu (right_ne_zero_of_mul h)⟩

theorem ink_pad (h : (r.pane τ).ink a ≠ 0) : p.Pad a :=
  (rect_support (by norm_num) (by norm_num) h).mono (by norm_num) (by norm_num)

variable (r τ)
private def bias (j : Branch) : K := if j = 0 then 1.5 else -1.5

theorem tag_tint (j a) : Tint ((r.pane τ).tag j a) :=
  (r.rect_tint τ 70 80 7 8 a).mul (band_tint 2 2.5 (p.longitude (a.1 1) - bias j))

theorem tagged_period (ha : |p.M₀ a| ≤ 70) (hb : |p.σ a| ≤ 7)
    (hz : |p.longitude (a.1 1)| ≤ 7/2) :
    ∃ j, (r.pane τ).tag j a = 1 := by
  suffices ∃ j, |p.longitude (a.1 1) - bias j| ≤ 2 by
    obtain ⟨j,hj⟩ := this
    exact ⟨j, tint_one (r.rect_one τ ha hb (by norm_num) (by norm_num)) (band_one (by norm_num) hj)⟩
  rcases le_total 0 (p.longitude (a.1 1)) with h|h
  · exact ⟨0, by rw [bias, ite_eq_left rfl]; ksolve [h,hz]⟩
  · exact ⟨1, by rw [bias, ite_eq_right (by decide)]; ksolve [h,hz]⟩

variable {r τ}

private theorem tag_support {j} (h : 1/10 < (r.pane τ).tag j a) :
    p.Strip 80 8 a ∧ |p.longitude (a.1 1) - bias j| < 2.5 :=
  have g := (lt_trans (by norm_num) h).ne'
  ⟨rect_support (by norm_num) (by norm_num) (left_ne_zero_of_mul g),
   band_support (by norm_num) (right_ne_zero_of_mul g)⟩

theorem tagged_pad (h : (r.pane τ).win.Tagged a) : p.Pad a :=
  let ⟨_,g⟩ := h
  (tag_support g).1.mono (by norm_num) (by norm_num)

theorem tagged_ink (h : (r.pane τ).win.Tagged a) : (r.pane τ).ink a = 1 :=
  let ⟨_,g⟩ := h
  r.ink_one τ ((tag_support g).1.depth.le.trans (by norm_num))
    ((tag_support g).1.time.le.trans (by norm_num))

namespace Safe
variable {w : ℝ} (s : r.Safe w) (τ) (c : p.Coastline)
include s

theorem sound (ha : p.Box a) : (r.pane τ).Sound w a :=
  ⟨s.ready ha le_rfl, fun _ ht => s.tube (ha.prefix ht)⟩

theorem fitted : (r.pane τ).Fitted w := fun _ => s.sound _ (fit_box ..)

theorem through (a) : (r.pane τ).pos a ∈ p.b.tube :=
  s.tube (fit_box _ _ a) mem_disc_self

variable [GenericTheory] [ArcTheory] [MatchAPI]
include c

theorem pos_shift (a) {z} (hz : p.Deck z) :
    (r.pane τ).pos (a + (Pi.single 1 z, 0)) = (r.pane τ).pos a := by
  rw [Pane.pos, fit_shift _ _ _ (long_depth z)]
  exact s.Z_deck c (fit_box ..) hz

theorem cover (ha : |p.M₀ a| ≤ 70) (hb : |p.σ a| ≤ 7) :
    ∃ b j, (r.pane τ).pos a = (r.pane τ).pos b ∧ 9/10 ≤ (r.pane τ).tag j b := by
  obtain ⟨z,hz,k⟩ := c.reduce (a.1 1)
  let b := a + (Pi.single 1 z, 0)
  obtain ⟨j,hj⟩ := r.tagged_period τ (a := b)
    (by simpa [b]) (by simpa [b]) (by simpa [b])
  exact ⟨b,j,(s.pos_shift τ c a hz).symm,by rw [hj]; norm_num⟩

variable [IntegrationTheory] [D.Geo.MeridianTheory] {τ}

theorem duplicate_pad (ha : p.Pad a) (hb : p.Pad b)
    (eq : (r.pane τ).pos a = (r.pane τ).pos b) :
    ∃ z, p.Deck z ∧ b = a + (Pi.single 1 z, 0) :=
  s.only c ha.box hb.box (by rwa [r.pos_pad _ ha, r.pos_pad _ hb] at eq)

theorem unique_tag {j} (ha : 1/10 < (r.pane τ).tag j a) (hb : 1/10 < (r.pane τ).tag j b)
    (eq : (r.pane τ).pos a = (r.pane τ).pos b) :
    a = b := by
  obtain ⟨z,hz,k⟩ := s.duplicate_pad c (tagged_pad ⟨_,ha⟩) (tagged_pad ⟨_,hb⟩) eq
  have u : z = b.1 1 - a.1 1 := by simp [k]
  have e := c.zero hz (by rw [u, longitude_sub]; ksolve [(tag_support ha).2,(tag_support hb).2])
  rw [k, e, Pi.single_zero, Prod.mk_zero_zero, add_zero]

open ZoomCalc.BigZ

omit [MatchAPI] [D.Geo.MeridianTheory] in
theorem growth (h : (r.pane τ).win.Tagged a) (hτ : p.M 603 ≤ τ⁻¹) :
    size a ≤ (1 + |(r.pane τ).pos a 0| + τ⁻¹)^2 := by
  have ha := tagged_pad h
  have hx : 0 ≤ |(r.pane τ).pos a 0| := abs_nonneg _
  have high : p.M 603 ≤ (1 + |(r.pane τ).pos a 0| + τ⁻¹)^2 := by ks p [hx, hτ]
  refine size_prod_le (size_vector_le_iff.mpr ?_) (le_trans ?_ high)
  · intro i
    fin_cases i
    · have b := s.pos_rough ha.box.label ha.box.time
      rw [Prod.mk.eta] at b
      have u : |r.f.pos a 0 - a.1 0| ≤ p.ε 609 := size_vector_le_iff.mp b 0
      rw [r.pos_pad _ ha, ← s.point ha.box, Stone.point, here]
      rw [(c.sea _ (s.sea_at ha.box)).time]
      change |a.1 0| ≤ _
      let T := |r.f.pos a 0| * (p.b.pocketUnit * p.b.red)
      have t : 0 ≤ T := by unfold T; ksolve [c.unit_pos,c.red.1]
      have k : |a.1 0| ≤ 1 + τ⁻¹ * T := by
        have m : |r.f.pos a 0| ≤ τ⁻¹ * T := by
          unfold T; ks p [c.unit.1,c.red.1,hτ]
        ks p [m,u]
      exact k.trans (show 1 + τ⁻¹ * T ≤ (1 + T + τ⁻¹)^2 by ks p [t,hτ])
    · apply le_trans _ high
      obtain ⟨j,hj⟩ := h
      have v := (tag_support hj).2
      unfold longitude at v
      have g : |bias j| ≤ 1.5 := by unfold bias; split <;> norm_num
      change |a.1 1| ≤ _
      ks p [v,g,c.unit.1]
    · exact le_trans ha.box.label.le (le_trans (by ks p []) high)
  · exact le_trans (by ksize [show |_| < _ from ha.box.time]) (show 11*p.L ≤ _ by ks p [])

end Safe

/-! ## Readings -/

open Hammock

theorem readout_support (h : (r.pane τ).readout a ≠ 0) : p.Strip 50 5 a :=
  rect_support (by norm_num) (by norm_num) (left_ne_zero_of_mul h)

variable (r τ)

theorem readout_tint (a) : Tint ((r.pane τ).readout a) := by
  by_cases e : (r.pane τ).readout a = 0
  · exact e.symm ▸ ⟨le_refl 0, zero_le_one⟩
  · exact (r.rect_tint τ 40 50 4 5 a).mul (show Tint ((p.M₀ a + 50)/100) from
      ⟨by ksolve [(readout_support e).depth], by ksolve [(readout_support e).depth]⟩)

theorem rect_shift (m n u v a) {e : Launch K} (he : e 2 = 0) :
    (r.pane τ).rect m n u v (a + (e,0)) = (r.pane τ).rect m n u v a := by
  simp [Pane.rect, Pane.M, Pane.σ, he]

theorem readout_shift (a) {e : Launch K} (he : e 2 = 0) :
    (r.pane τ).readout (a + (e,0)) = (r.pane τ).readout a := by
  rw [Pane.readout, rect_shift _ _ _ _ _ _ _ he]
  simp [Pane.readout, Pane.M, he]

namespace Safe
variable [GenericTheory] [ArcTheory] [MatchAPI] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {w : ℝ} {r} (s : r.Safe w) (c : p.Coastline)
include s c

theorem coats {L : Paint K} (bound : ∀ a, Tint (L a))
    (support : ∀ {a}, L a ≠ 0 → p.Strip 70 7 a)
    (shift : ∀ a, ∀ {z}, p.Deck z → L (a + (Pi.single 1 z, 0)) = L a) :
    Coats (r.pane τ).win L where
  bound := bound
  cover h := s.cover τ c (support h.ne').depth.le (support h.ne').time.le
  agree := by
    have k {a} (ha : 0 < L a) : p.Pad a := (support ha.ne').mono (by norm_num) (by norm_num)
    intro a b eq ha hb
    obtain ⟨z,hz,rfl⟩ := s.duplicate_pad c (k ha) (hb.elim k tagged_pad) eq
    exact (shift a hz).symm

theorem coats_readout : Coats (r.pane τ).win (r.pane τ).readout :=
  s.coats τ c (r.readout_tint τ)
    (fun h => (readout_support h).mono (by norm_num) (by norm_num))
    (fun a z _ => r.readout_shift τ a (long_depth z))

theorem coats_rect : Coats (r.pane τ).win ((r.pane τ).rect 2 3 2 3) :=
  s.coats τ c (r.rect_tint τ _ _ _ _)
    (fun h => (rect_support (by norm_num) (by norm_num) h).mono (by norm_num) (by norm_num))
    (fun a z _ => r.rect_shift τ _ _ _ _ a (long_depth z))

variable {τ} (o : (r.pane τ).OK)
include o

theorem spool_eq (ha : p.Strip 40 4 a) :
    (r.pane τ).spool (r.f.Z a) = p.M₀ a := by
  have g := o.push (s.coats_readout τ c)
  have e : (r.pane τ).readout a = (p.M₀ a + 50) / 100 := by
    rw [Pane.readout, r.rect_one τ ha.depth.le ha.time.le (by norm_num) (by norm_num), one_mul]
    rfl
  rw [← r.pos_pad τ (ha.mono (by norm_num) (by norm_num))]
  change 100 * hammock.push _ _ ((r.pane τ).win.pos a) - 50 = _
  rw [g.lit (by rw [e]; ksolve [ha.depth]), e]
  ring

theorem halo_one (ha : p.Strip 2 2 a) : (r.pane τ).halo (r.f.Z a) = 1 := by
  have e := r.rect_one τ (n := 3) (v := 3) ha.depth.le ha.time.le (by norm_num) (by norm_num)
  rw [← r.pos_pad τ (ha.mono (by norm_num) (by norm_num))]
  exact ((o.push (s.coats_rect τ c)).lit (e.symm ▸ zero_lt_one)).trans e

theorem halo_support {x} (h : 0 < (r.pane τ).halo x) :
    ∃ a, p.Strip 3 3 a ∧ r.f.Z a = x := by
  obtain ⟨a,g,t,e⟩ := (o.push (s.coats_rect τ c)).witness h
  exact ⟨a, rect_support (by norm_num) (by norm_num) (e.symm.trans_ne h.ne'),
    (r.pos_pad τ (tagged_pad t)).symm.trans g⟩

end Safe

/-! ### Patch reading -/

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {r τ} {x : K4}

theorem Sails.patch_strip (s : r.Sails) (hx : p.Patch i x) (hz : |p.z i x| ≤ 3.9) :
    p.Strip 40 4 (r.chart x) := by
  constructor
  · have h := s.level_model hx
    rw [model] at h
    change |r.level x| < _
    ks p [h,hz,hx.depth,s.pilot.bend i]
  · have a := s.spot hx
    have h := s.lat a.box
    rw [a.pos] at h
    ks p [h,hz,s.pilot.vy i]

theorem Safe.spool_patch [MatchAPI] {w} (s : r.Safe w) (c : p.Coastline)
    (o : (r.pane τ).OK) (hx : p.Patch i x) (hz : |p.z i x| ≤ 3.9) :
    (r.pane τ).spool (p.m.chart i.south x) = r.level x := by
  have e := s.spool_eq c o (s.patch_strip hx hz)
  rw [← s.point (s.spot hx).box, here, (s.spot hx).pos] at e
  exact e

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
