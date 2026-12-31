module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadEddy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Geometry of a junction wake

Depth scales, sleeve relations and stability of wake tests
(ADS jbelt and dstations). Most lemmas here just set the scales.
For instance:

* `Quay.at_hard`: a whole hard pitch region demands the wake
  widths, without the depth tilt being a restriction (`hard_front`,
  `husk_above`).
* `leave_brink`: the line discs demanded by the exit pass are also
  within the reach of these width tests; we have budgeted both the
  depth tilt and the pitch variation (using the fact that in this
  zone we are already far from the hard region).
* `perch`, `tug`: for the tape's translation rule, translate a
  wake observer by a small Cartesian vector, using the local
  chart branch; width and support conditions of interest are
  stable under this.

The width convention: higher fee means weaker control; higher
price means smaller magnitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped DPrice XPay KArith

open ZoomCalc D T.Glide
open D.Clip

variable [Request] [Design] [Forecast] [Zoom]

omit [Request] [Design] [Forecast] in
private theorem cash_decimal (n : ℕ) (b : Bool) (k : ℕ) :
    K.real (OfScientific.ofScientific n b k) = OfScientific.ofScientific n b k := by
  simpa only [NNRat.cast_ofScientific] using
    map_nnratCast K.real (OfScientific.ofScientific n b k)

variable {c : Chamber} {s : Stage} {d : Slip} {G : Rest}

/-- Depth base fee: valuation of `ann.a`. -/
def baseFee (c : Chamber) := Classical.epsilon fun p => ExactPrice p c.ann.a

namespace Quay
variable (m : c.Quay s d G)
include m

/-! ## Prices -/

theorem span_eq : span d = s.fy (db s.m) := by
  have e : (d.age == 0) = false := by simpa using m.age
  simp only [span, Slip.dialPrices, Dial.fees, e, Bool.false_eq_true, ↓reduceIte,
    m.page, m.weight]

theorem ζ_eq : ζ d = s.weight / s.v 244.35 := by
  unfold ζ
  rw [m.weight, m.page]

theorem ζA_eq : ζA d = s.weight / s.v 244.68 := by
  unfold ζA
  rw [m.weight, m.page]

theorem ζL_eq : ζL d = s.weight / s.v 244.85 := by
  unfold ζL
  rw [m.weight, m.page]

theorem lip_eq : d.dialPrices.a = s.fy 10 := by
  simp only [Slip.dialPrices, Dial.fees, m.weight]

theorem lip_pos : 0 < c.dial.a := by
  rw [m.dial]
  exact mon_pos _

theorem lip_price : ExactPrice (s.fy 10) c.dial.a := by
  rw [← m.lip_eq, m.dial]
  exact .mon _

theorem L_pos : 0 < c.dial.Ldiam := by rw [m.dial]; exact ld_pos _

theorem L_price : ExactPrice (2 * s.fy (db s.m)) c.dial.Ldiam := by
  rw [← m.span_eq, m.dial]
  exact ld_price _

theorem a_pos : 0 < c.ann.a := m.proper.regular.a.pos

theorem a_exact : ExactPrice c.baseFee c.ann.a :=
  Classical.epsilon_spec (p := fun p => ExactPrice p c.ann.a) (exists_exact m.a_pos.ne')

theorem a_price : Price 0 c.ann.a :=
  Price.one.of_le m.a_pos.le m.proper.regular.a_le

theorem base_bounds : 0 ≤ c.baseFee ∧ c.baseFee ≤ s.seam :=
  ⟨m.a_exact.price_iff.mp m.a_price, neg_le_neg_iff.mp
    (m.a_exact.inv.price_iff.mp m.proper.regular.a.inv)⟩

theorem a_low : Low s.seam c.ann.a :=
  m.a_exact.low_iff.mpr m.base_bounds.2

theorem center_pos : 0 < c.xJ := (half_pos (mon_pos _)).trans_le m.proper.x_lo

theorem center_exact : ExactPrice (s.fy s.w) c.xJ := by
  ezprice +sign [m.proper.x_lo, m.proper.x_hi]

end Quay

theorem alpha_pos (s : Stage) : 0 < s.α := mon_pos _

theorem alpha_exact (s : Stage) : ExactPrice s.peel s.α := .mon _

/-! ## Rear region

The chamber's edited wind terms are in a narrow sleeve on the
active side. On the quiet side their support can run through
the length of the low chamber.
-/

theorem depth_diff (c : Chamber) (p p' : K) :
    c.ann.x p - c.ann.x p' = (p - p') * c.ann.a := by
  unfold Ann.x
  rw [← mul_sub, sub_sub_sub_cancel_right, mul_comm]

namespace Quay
variable (m : c.Quay s d G)
include m

variable {x y p p' : K} {r : ℝ} {Z q : K4}

theorem pitch_of_depth {h : ℝ} (hp : Price h (c.ann.x p)) (hj : h ≤ s.fy s.w) :
    Price (h - c.baseFee) (p - c.pJ) := by
  convert (hp.sub (m.center_exact.price.mono hj)).div m.a_exact.low using 1
  unfold Room.xJ
  rw [depth_diff, mul_div_cancel_right₀ _ m.a_pos.ne']

theorem range_pitch (hx : InRange d (c.ann.x p)) : High s.shirt (p - c.pJ) := by
  have eq := hx.price
  rw [m.span_eq] at eq
  exact (m.pitch_of_depth eq (by xpay s.weight_pos [])).high
    (by xpay s.weight_pos [m.base_bounds])

theorem range_sleeve (hx : InRange d (c.ann.level Z)) :
    Z ∈ c.X s := m.range_pitch hx

theorem range_chart (hx : InRange d (c.ann.x (q 2))) :
    q ∈ c.Q s := m.range_pitch hx

def Budges (c : Chamber) (s : Stage) (d : Slip) (r : ℝ) (x : K) : Prop :=
  InRange d x ∧ Price (s.fy r + c.baseFee) (max 0 x)

theorem buds (hr : 0.34 * s.w ≤ r) :
    Z ∈ c.forest s r ↔ Budges c s d r (c.ann.level Z) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp : Price (s.fy r + c.baseFee) (max 0 (c.ann.level Z)) := by
      simpa only [div_mul_cancel₀ _ m.a_pos.ne'] using h.2.mul m.a_exact.price
    refine ⟨fun b hb => ⟨m.dial ▸ h.1 b hb, ?_⟩, hp⟩
    rw [← m.dial]
    have hl : 2 * s.fy (db s.m) < s.fy r + c.baseFee :=
      lt_of_lt_of_le (b := s.fy (0.34 * s.w)) (by xpay s.weight_pos [])
        (le_trans (mul_le_mul_of_nonneg_left hr s.weight_pos.le)
          (le_add_of_nonneg_right m.base_bounds.1))
    apply le_trans (le_max_right _ _)
    have ht := (hp.high hl).abs_lt m.L_price.low
    rw [abs_of_nonneg (le_max_left ..), abs_of_pos m.L_pos] at ht
    exact ht.le.trans (le_mul_of_one_le_left m.L_pos.le (by
      rw [← map_one K.real]
      exact K.real_strictMono.monotone (by karith [hb])))
  · refine ⟨fun b hb => ?_, ?_⟩
    · rw [m.dial]; exact (h.1 _ hb).1
    · simpa only [add_sub_cancel_right] using h.2.div m.a_exact.low

theorem rear_level (hz : Z ∈ c.forest s r) (hr : r ≤ 0.4 * s.w)
    (hx : -2 * s.front ≤ c.ann.level Z) :
    Price (s.fy r) (c.ann.level Z) := by
  rcases le_total (c.ann.level Z) 0 with hn | hn
  · have p : Price (s.fy (0.4 * s.w)) (-2 * s.front) := by
      unfold Params.front Params.frontCost
      dprice s.weight_pos []
    exact (p.of_abs_le (by rw [abs_of_nonpos hn]; exact (neg_le_neg hx).trans (neg_le_abs _))).mono
      (mul_le_mul_of_nonneg_left hr s.weight_pos.le)
  · simpa only [max_eq_right hn, div_mul_cancel₀ _ m.a_pos.ne', add_zero]
      using hz.2.mul m.a_price

section
variable [RoomTheory]

theorem depth_chart (hx : InRange d (c.ann.x (q 2))) :
    c.ann.level (c.ann.chart q) = c.ann.x (q 2) :=
  congrArg c.ann.x (m.proper.regular.pitch_chart (m.proper.kit.Q_band (m.range_chart hx)))

omit [RoomTheory] in
theorem depth_pocket (q : K4) : c.ann.x (c.ann.pocket q 2) = q 2 :=
  c.ann.x_atDepth m.a_pos.ne' _

theorem level_pocket (hx : InRange d (q 2)) :
    c.ann.level (c.ann.pocketChart q) = q 2 := by
  have hp : InRange d (c.ann.x (c.ann.pocket q 2)) := by rwa [m.depth_pocket]
  exact (m.depth_chart hp).trans (m.depth_pocket _)

theorem atrium : Z ∈ Atrium c.ann d ↔ InRange d (c.ann.level Z) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨a, ha, rfl⟩
    rw [m.level_pocket ha]
    exact ha
  obtain ⟨a, ha, rfl⟩ := m.proper.regular.onto (m.proper.kit.X_tube (m.range_sleeve h))
  rw [Ann.level, m.proper.regular.pitch_chart ha] at h
  exact ⟨c.ann.unpocket a, h, congrArg c.ann.chart (m.proper.regular.pocket_unpocket _)⟩

end

/-! ## Wake depths -/

omit m in
theorem wake_low (hx : c.Wake s x) : -0.001 * c.dial.a ≤ x := by
  convert hx.1 0.00005 (by karith) using 2
  rw [map_sub,map_neg,cash_decimal,cash_decimal]
  karith

theorem wake_max (hx : c.Wake s x) : max |x| d.dial.a = max x c.dial.a := by
  rw [← m.dial]
  obtain hp | hp := le_total 0 x
  · rw [abs_of_nonneg hp]
  · have hbound : -x ≤ c.dial.a := by
      karith [wake_low hx, m.lip_pos]
    rw [abs_of_nonpos hp, max_eq_right hbound, max_eq_right (hp.trans m.lip_pos.le)]

theorem wake_range (hx : c.Wake s x) : InRange d x :=
  (inRange_zero _).perturb (by
    rw [sub_zero, m.span_eq]
    exact hx.2.high (by xpay s.weight_pos []))

theorem wake_fee (hx : c.Wake s x) : s.fy (0.322 * s.w) ≤ Clip.X d x :=
  (le_X_iff _ _).mpr ⟨hx.2, by rw [m.lip_eq]; xpay s.weight_pos []⟩

theorem wake_exact (hx : c.Wake s x) :
    ExactPrice (Clip.X d x) (max x c.dial.a) := m.wake_max hx ▸ exact_X d x

omit m in
theorem board (hx : c.Wake s x) :
    x ∈ (Pass.board s.toParams c.dial.a s.fast s.slow).zone := by
  refine ⟨wake_low hx, ?_⟩
  have h : High (s.fy (0.32 * s.w)) x := hx.2.high (by xpay s.weight_pos [])
  exact le_trans (le_abs_self _) (by
    simpa [abs_of_pos (mon_pos _)] using (h.abs_lt (ExactPrice.mon _).low).le)

theorem leave (hx : x ∈ (Pass.leave s.toParams c.dial.a s.front).zone) :
    c.Wake s x := by
  obtain ⟨hl,hr⟩ : x ∈ Set.Icc (-0.0009*c.dial.a) (4*s.front) := hx

  rw [show (-0.0009 : K) = K.real (-0.0009) by rw [map_neg,cash_decimal]] at hl
  refine ⟨fun b hb => le_trans ?_ hl, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (K.real_strictMono.monotone (by karith [hb])) m.lip_pos.le
  · rcases le_total x 0 with hn | hn
    · exact ((Price.real _).mul m.lip_price.price |>.mono (by xpay s.weight_pos [])).of_abs_le
        (by rw [abs_of_nonpos hn]; exact (neg_le_neg hl).trans (neg_le_abs _))
    · exact Price.of_le (by unfold Params.front Params.frontCost; dprice s.weight_pos []) hn hr

theorem wake_perturb (hx : c.Wake s x) (hd : High (Clip.X d x) (y - x)) :
    c.Wake s y := by
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain hx' | hx' := le_total x c.dial.a
    · have e := m.wake_exact hx
      rw [max_eq_right hx'] at e
      have hp : 0 < K.real (b/2) := by
        simpa only [map_zero] using K.real_strictMono (half_pos hb)
      have l : Low (Clip.X d x) (K.real (b/2) * c.dial.a) := by
        simpa only [zero_add] using ((ExactPrice.real (half_pos hb).ne').mul e).low
      have h := hd.abs_lt l
      rw [abs_of_pos (mul_pos hp m.lip_pos), abs_lt] at h
      rw [show b = b/2 + b/2 from (add_halves _).symm, ← sub_sub, map_sub, sub_mul]
      exact sub_le_iff_le_add.mpr ((hx.1 _ (half_pos hb)).trans
        (neg_le_sub_iff_le_add.mp h.1.le))
    · have xpos := m.lip_pos.trans_le hx'
      have e := m.wake_exact hx
      rw [max_eq_left hx'] at e
      have h := hd.abs_lt e.low
      rw [abs_of_pos xpos, abs_lt] at h
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (by rw [← map_zero K.real]; exact K.real_strictMono.monotone (by karith [hb]))
        m.lip_pos.le) (by karith [h.1])
  · exact sub_add_cancel y x ▸ (hd.price.mono (m.wake_fee hx)).add hx.2

/-- From a shallow child we propagate rear membership back;
if the observer is at wake depth so is that child. -/
theorem shallow (hr : 0.34 * s.w ≤ r) (hx : InRange d x)
    (hy : Budges c s d r y)
    (hs : y ≤ 2e-7 * d.dial.Ldiam → x ≤ y) :
    x ≤ y ∧ Budges c s d r x ∧ (c.Wake s x → c.Wake s y) := by
  have hpay : Price (s.fy (0.34 * s.w)) (max 0 y) :=
    hy.2.mono (le_trans (mul_le_mul_of_nonneg_left hr s.weight_pos.le)
      (le_add_of_nonneg_right m.base_bounds.1))
  have h := hpay.high (show 2 * s.fy (db s.m) < _ by xpay s.weight_pos [])
  have two : (2e-7 : K) = K.real 2e-7 := by
    rw [cash_decimal]
  have hp : Low (2 * s.fy (db s.m)) (2e-7 * d.dial.Ldiam) := by
    rw [← m.dial,two]
    simpa only [zero_add] using ((ExactPrice.real (by karith : (2e-7:ℝ) ≠ 0)).mul m.L_price).low
  have ht := h.abs_lt hp
  rw [abs_of_pos (mul_pos (by karith) (ld_pos d))] at ht
  have le := hs ((le_max_right _ _).trans ((le_abs_self _).trans ht.le))
  refine ⟨le,⟨hx,hy.2.of_le (le_max_left ..) (max_le_max le_rfl le)⟩,fun w =>
    ⟨fun _ hb => (w.1 _ hb).trans le, ?_⟩⟩
  obtain hn|hn := le_total y 0
  · exact w.2.of_abs_le (by rw [abs_of_nonpos hn]; exact (neg_le_neg le).trans (neg_le_abs _))
  · rw [max_eq_right hn] at hpay
    exact hpay.mono (by xpay s.weight_pos [])

end Quay

/-! ## Test discs -/

variable {p p' : K} {h h' : ℝ} {Z : Set K}

theorem rad_mono {u : K} (hh : s.Rad Z u h) (he : h ≤ h') : s.Rad Z u h' where
  sill := hh.sill.trans he
  far := hh.far.mono (sub_le_sub_right he _)
  site e z hz := (hh.site e z hz).mono (sub_le_sub_right he _)

theorem Husk.mono (hh : c.Husk s Z p h) (he : h ≤ h') : c.Husk s Z p h' where
  wand := rad_mono hh.wand (sub_le_sub_right he _)
  tilt := hh.tilt.mono (sub_le_sub_right he _)

theorem Husk.lower (hh : c.Husk s Z p h) :
    s.bandN + s.fy (0.095 * s.w) ≤ h :=
  sub_le_sub_iff_right _ |>.mp hh.wand.sill

theorem wand_sub :
    c.wand s p' - c.wand s p = -((p' - p) / s.α) := by
  unfold wand
  rw [← sub_div, sub_sub_sub_cancel_left, ← neg_div, neg_sub]

namespace Quay
variable (m : c.Quay s d G)
include m

theorem husk (hx : c.Wake s (c.ann.x p)) :
    c.Husk s Z p h ↔ s.Rad Z (c.wand s p) (h - s.peel) ∧
      Clip.X d (c.ann.x p) ≤ h - s.rindTilt := by
  rw [← (m.wake_exact hx).low_iff]
  exact ⟨fun hh => ⟨hh.wand,hh.tilt⟩,fun hh => ⟨hh.1,hh.2⟩⟩

section
variable [BarkTheory]

theorem broad_husk (hx : c.Wake s (c.ann.x p))
    (hw : s.bandN + s.peel ≤ h) (ht : Clip.X d (c.ann.x p) + s.rindTilt ≤ h) :
    c.Husk s Z p h :=
  (m.husk hx).mpr ⟨rad_mono (m.proper.valid.bark.wide _ _) (le_sub_iff_add_le.mpr hw),
    le_sub_iff_add_le.mpr ht⟩

theorem full_husk (hx : c.Wake s (c.ann.x p)) :
    c.Husk s Z p (s.fy 11) :=
  m.broad_husk hx (by xpay s.weight_pos []) ((add_le_add_left (X_le _ _) _).trans
    (by rw [m.lip_eq]; xpay s.weight_pos []))

theorem nudge (hx : c.Wake s (c.ann.x p)) (hh : c.Husk s Z p h)
    (e : High (h - s.rindTilt) (p' - p)) :
    c.Wake s (c.ann.x p') ∧ c.Husk s Z p' h := by
  obtain ⟨hr,ht⟩ := (m.husk hx).mp hh
  have ex : High (Clip.X d (c.ann.x p)) (c.ann.x p' - c.ann.x p) := by
    rw [depth_diff]
    exact (e.mul_price m.a_price).mono (by simpa only [add_zero])
  have hy := m.wake_perturb hx ex
  refine ⟨hy,(m.husk hy).mpr ⟨m.proper.valid.bark.nudge hr ?_, by rwa [X_congr _ _ ex]⟩⟩
  rw [wand_sub, sub_right_comm]
  exact (e.price.mono (sub_le_sub_left (by xpay s.weight_pos []) _)
    |>.div (alpha_exact s).low).neg

end

/-! ## Hard aperture -/

/-- Depth of hard aperture within a broad hard pitch margin. -/
theorem at_hard (hn : Price (-s.pitchR) (c.wand s p)) :
    ExactPrice (s.fy s.w) (c.ann.x p) ∧ 0.99 * c.xJ ≤ c.ann.x p ∧
      c.Wake s (c.ann.x p) := by
  have hw := hn.mul (alpha_exact s).price
  rw [wand, div_mul_cancel₀ _ (alpha_pos s).ne'] at hw
  have hd : High (s.fy s.w) (c.ann.x p - c.xJ) := by
    rw [Room.xJ, depth_diff]
    exact (hw.sub_symm.mul m.a_price).high (by xpay s.weight_pos [])
  have hx := m.center_exact.add hd
  rw [add_sub_cancel] at hx
  have he : ExactPrice (s.fy s.w) (K.real 0.01 * c.xJ) := by
    simpa only [zero_add] using ((ExactPrice.real (by karith : (0.01:ℝ) ≠ 0)).mul m.center_exact)
  have h := hd.abs_lt he.low
  rw [cash_decimal,
      abs_of_pos (mul_pos (by karith) m.center_pos), abs_lt] at h
  have hlo : 0.99 * c.xJ ≤ c.ann.x p := by karith [h.1]
  refine ⟨hx,hlo,fun b hb => le_trans ?_ hlo,hx.price.mono (by xpay s.weight_pos [])⟩
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg
    (by rw [← map_zero K.real]; exact K.real_strictMono.monotone (by karith [hb]))
    m.lip_pos.le) (mul_nonneg (by karith) m.center_pos.le)

omit m in
/-- Wake width restriction harmless at and above half the front depth. -/
theorem husk_above (hg : s.front / 2 ≤ c.ann.x p)
    (hw : s.Rad Z (c.wand s p) (h - s.peel)) :
    c.Husk s Z p h := by
  refine ⟨hw, ?_⟩
  have hs : s.bandN + s.fy (0.095*s.w) ≤ h := sub_le_sub_iff_right _ |>.mp hw.sill
  suffices low : Low s.frontCost (max (c.ann.x p) c.dial.a) from
    low.mono (le_trans (by unfold Params.frontCost; xpay s.weight_pos []) (sub_le_sub_right hs _))
  have bound := hg.trans (le_max_left (c.ann.x p) c.dial.a)
  unfold Params.front at bound
  zprice +sign [bound]

theorem hard_front (hn : Price (-s.pitchR) (c.wand s p)) :
    s.front / 2 ≤ c.ann.x p := by
  obtain ⟨he,hl,_⟩ := m.at_hard hn
  have hp := lt_of_lt_of_le (mul_pos (by karith) m.center_pos) hl
  have h : High (s.fy s.w) s.front :=
    (Price.mon _).high (by unfold Params.frontCost; xpay s.weight_pos [])
  have q := h.abs_lt he.low
  rw [abs_of_pos hp] at q
  exact (half_lt_self (mon_pos _)).le.trans ((le_abs_self _).trans q.le)

end Quay

variable {σ : K}

theorem Tassel.of_price {t t' : K} (h : Tassel s σ t)
    (he : Price (s.fy s.w) (t' - t)) : Tassel s σ t' := by
  obtain ⟨k,hk,hp⟩ := h
  exact ⟨k,hk,by rw [← sub_add_cancel t' t,add_sub_assoc,add_sub_assoc]; exact he.add hp⟩

theorem Tassel.of_turn {t t' : K} (h : Tassel s σ t)
    (he : Turn (t' - t)) : Tassel s σ t' := by
  obtain ⟨k,hk,hp⟩ := h
  refine ⟨t' - t + k, by rw [Turn, add_div]; exact IntK.add he hk, ?_⟩
  rwa [show t'-σ-(t'-t+k) = t-σ-k by karith]

namespace Quay
variable (m : c.Quay s d G) [RoomTheory] {q Y : K4}
include m

theorem tassel_chart (hx : InRange d (c.ann.x (q 2))) :
    c.ann.chart q ∈ c.tussock s σ ↔
      Price (-s.pitchR) (c.wand s (q 2)) ∧ Tassel s σ (q 3) := by
  refine ⟨?_,fun h => ⟨q,h,rfl⟩⟩
  rintro ⟨z,⟨hn,ht⟩,e⟩
  have hz := m.wake_range (m.at_hard hn).2.2
  have deck := (m.proper.regular.chart_eq (m.proper.kit.Q_band (m.range_chart hx))
    (m.proper.kit.Q_band (m.range_chart hz))).mp e.symm
  exact ⟨by rwa [sub_eq_zero.mp deck.2.2.1], ht.of_turn deck.2.2.2⟩

theorem tussock (hy : Y ∈ c.tussock s σ) :
    ExactPrice (s.fy s.w) (c.ann.level Y) ∧ 0.99 * c.xJ ≤ c.ann.level Y ∧
      c.Wake s (c.ann.level Y) := by
  obtain ⟨q,⟨hn,_⟩,rfl⟩ := hy
  rw [m.depth_chart (m.wake_range (m.at_hard hn).2.2)]
  exact m.at_hard hn

theorem tussock_forest {r : ℝ} (h : Y ∈ c.tussock s σ) (lo : 0.34*s.w ≤ r) (hi : r ≤ 0.4*s.w) :
    Y ∈ c.forest s r := by
  obtain ⟨e,hl,w⟩ := m.tussock h
  refine (m.buds lo).mpr ⟨m.wake_range w, ?_⟩
  rw [max_eq_right (le_trans (mul_nonneg (by karith) m.center_pos.le) hl)]
  exact e.price.mono (le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hi s.weight_pos.le) c.baseFee)
    (by xpay s.weight_pos [m.base_bounds]))

end Quay

/-! ## Wake boxes

To work at a point, carry a wake box with the indicated fee and site set.
-/

abbrev rindBox (s : Stage) (h : ℝ) :=
  box ![s.rindTurn,s.rindTurn,h,s.bandN] (A := fun _ : Fin 4 => K)

structure Brink (c : Chamber) (s : Stage) (Z : Set K) (h : ℝ) (q : K4) : Prop where
  wake : c.Wake s (c.ann.x (q 2))
  husk : c.Husk s Z (q 2) h

variable {q z : K4}

namespace Brink
variable (b : c.Brink s Z h q)
include b

theorem lower : s.bandN + s.fy (0.095*s.w) ≤ h := b.husk.lower

theorem angular : s.bandN ≤ h :=
  le_trans (by xpay s.weight_pos []) b.lower

theorem coarse : rindBox s h q ⊆ disc s.rindTurn q := by
  have g : s.rindTurn ≤ s.bandN := by xpay s.weight_pos []
  intro z hz
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact (hz 2).mono (g.trans b.angular)
  · exact (hz 3).mono g

theorem mono (le : h ≤ h') : c.Brink s Z h' q := ⟨b.wake,b.husk.mono le⟩

theorem range (m : c.Quay s d G) : InRange d (c.ann.x (q 2)) := m.wake_range b.wake

theorem mem_Q (m : c.Quay s d G) : q ∈ c.Q s :=
  m.range_chart (b.range m)

theorem chart [RoomTheory] (m : c.Quay s d G) :
    Hol c.ann.chart (rindBox s h q) :=
  (m.proper.regular.chart_reg.hol _ (m.proper.kit.Q_band (b.mem_Q m))).mono
    (b.coarse.trans (disc_anti (by xpay s.weight_pos [])))

theorem fold (m : c.Quay s d G) :
    Hol c.fold (rindBox s h q) :=
  (m.proper.fold_rate.hol _ (b.mem_Q m)).mono
    (b.coarse.trans (disc_anti (by xpay s.weight_pos [])))

theorem nudge [BarkTheory] (m : c.Quay s d G)
    (e : High (h - s.rindTilt) (z 2 - q 2)) :
    c.Brink s Z h z :=
  (m.nudge b.wake b.husk e).elim Brink.mk

theorem move [BarkTheory] (m : c.Quay s d G)
    (hz : z ∈ rindBox s h q) :
    c.Brink s Z h z :=
  b.nudge m ((hz 2).mono (sub_le_self _ (by xpay s.weight_pos [])))

end Brink

/-! ## Away from the junction -/

theorem remote (he : Low s.bandN (c.pJ - p)) :
    ¬ Price (-s.pitchR) (c.wand s p) ∧ s.Rad Z (c.wand s p) s.sill := by
  have lo := he.div (alpha_exact s).price (alpha_pos s).ne'
  have hn : ¬ Price (-s.pitchR) (c.wand s p) := fun g =>
    lo (g.high (by xpay s.weight_pos []))
  refine ⟨hn, le_rfl, ?_, fun hp => (hn hp).elim⟩
  have hl : Low (s.bandN - s.peel) |c.wand s p| := lo.abs
  have hh : Low (s.bandN - s.peel) (1 + |c.wand s p|) := by
    zprice +sign [hl]
  exact hh.mono (by xpay s.weight_pos [])

namespace Quay
variable (m : c.Quay s d G)
include m

theorem to_remote (he : Low s.bandN (c.xJ - c.ann.x p)) :
    Low s.bandN (c.pJ - p) := by
  rw [Room.xJ, depth_diff] at he
  simpa only [mul_div_cancel_right₀ _ m.a_pos.ne', sub_zero] using he.div m.a_price m.a_pos.ne'

theorem leave_remote (hx : c.ann.x p ≤ 4 * s.front) :
    Low s.bandN (c.pJ - p) := by
  have hb : High (s.fy s.w) (4*s.front) := by
    unfold Params.front Params.frontCost
    dprice s.weight_pos []
  have g := m.center_exact.sub hb
  have hp : 0 ≤ c.xJ - 4*s.front := by
    have h := hb.abs_lt m.center_exact.low
    rw [abs_of_pos m.center_pos, abs_lt] at h
    exact sub_nonneg.mpr h.2.le
  have le := sub_le_sub_left hx c.xJ
  apply m.to_remote
  refine Low.mono (p := s.fy s.w) ?_ (by xpay s.weight_pos [])
  zprice +sign [g, le, hp]

end Quay

/-! ## Plating with pass widths -/

abbrev ingress (c : Chamber) (s : Stage) :=
  Pass.board s.toParams c.dial.a s.fast s.slow

abbrev egress (c : Chamber) (s : Stage) :=
  Pass.leave s.toParams c.dial.a s.front

abbrev egressFee (c : Chamber) (s : Stage) (x : ℝ) :=
  max (c.egress s).depth (x + (c.egress s).tilt)

abbrev gateBox (s : Stage) (h : ℝ) (a : Sky) (q : K4) :=
  disc s.rindTurn a ×ˢ rindBox s h q

variable {a : Sky} {x : ℝ}

theorem Brink.board_box (b : c.Brink s Z h q)
    (hx : ExactPrice x (max (c.ann.x (q 2)) c.dial.a)) :
    gateBox s h a q ⊆ (c.ingress s).box x a q := by
  have u : s.fy s.b' ≤ s.rindTurn := by xpay s.weight_pos []
  refine Set.prod_mono (disc_anti u) (box_anti ?_)
  intro i
  fin_cases i
  · exact u
  · exact u
  · have t := hx.low_iff.mp b.husk.tilt
    change max (s.fy (s.β + 0.09 * s.w)) (x + s.fy (s.v 240)⁻¹) ≤ h
    refine max_le (le_trans ?_ b.lower) (le_trans (add_le_add_right ?_ _) (le_sub_iff_add_le.mp t))
    · xpay s.weight_pos []
    · xpay s.weight_pos []
  · change s.fy s.b' ≤ s.bandN
    xpay s.weight_pos []

namespace Quay
variable (m : c.Quay s d G)
include m

theorem leave_brink (hl : c.ann.x (q 2) ∈ (c.egress s).zone)
    (hx : ExactPrice x (max (c.ann.x (q 2)) c.dial.a)) :
    c.Brink s Z (c.egressFee s x) q := by
  refine ⟨m.leave hl, rad_mono (remote (m.leave_remote hl.2)).2 ?_, hx.low_iff.mpr ?_⟩
  · refine le_sub_iff_add_le.mpr (le_trans ?_ (le_max_left ..))
    change _ ≤ s.fy (s.β + 0.10 * s.w)
    xpay s.weight_pos []
  · exact le_sub_iff_add_le.mpr ((add_le_add_right
      (show s.rindTilt ≤ s.fy (1.5 / s.v 240) by xpay s.weight_pos []) _).trans
      (le_max_right ..))

omit m in
theorem leave_box_space :
    box ((c.egress s).width x) q ⊆ rindBox s (c.egressFee s x) q := by
  have u : s.rindTurn ≤ s.fy (10*s.b') := by xpay s.weight_pos []
  apply box_anti
  intro i
  fin_cases i
  · exact u
  · exact u
  · exact le_refl (c.egressFee s x)
  · change s.bandN ≤ s.fy (s.β + 0.02 * s.w)
    xpay s.weight_pos []

omit m in
theorem leave_box :
    (c.egress s).box x a q ⊆ gateBox s (c.egressFee s x) a q :=
  Set.prod_mono (disc_anti
    (show s.rindTurn ≤ s.fy (10*s.b') by xpay s.weight_pos [])) leave_box_space

end Quay

/-! ## Cartesian translations -/

def perch (c : Chamber) (q : K4) := c.ann.unchart (q 1, q 3)

def tug (c : Chamber) (v q : K4) := c.perch q (c.ann.chart q + v)

variable {Y v : K4}

namespace Quay
variable (m : c.Quay s d G) [RoomTheory]
include m

theorem chart_X (hq : q ∈ c.Q s) : c.ann.chart q ∈ c.X s := by
  change High _ (_ - _)
  rwa [m.proper.regular.pitch_chart (m.proper.kit.Q_band hq)]

theorem chart_onto (h : Y ∈ c.X s) : ∃ q ∈ c.Q s, c.ann.chart q = Y := by
  obtain ⟨q,hq,rfl⟩ := m.proper.regular.onto (m.proper.kit.X_tube h)
  change High _ (_ - _) at h
  rw [m.proper.regular.pitch_chart hq] at h
  exact ⟨q,h,rfl⟩

theorem branch (hq : q ∈ c.Q s) : ((q 1,q 3), c.ann.chart q) ∈ c.ann.branches :=
  ⟨q, m.proper.kit.Q_band hq, by simp, by simp, rfl⟩

theorem perch_hol (hq : q ∈ c.Q s) :
    Hol (c.perch q) (disc s.seam (c.ann.chart q)) :=
  (m.proper.regular.unchart_reg.hol _ (m.branch hq)).comp
    ((Hol.const _).pair Hol.id)
    (fun _ hz => mem_disc.mpr (high_prod_iff.mpr ⟨by simp, hz⟩))

omit [Request] [Design] [Forecast] m [RoomTheory] in
private theorem tiny {y : K4} {w : ℝ} (hy : High w y) (i) : |y i| ≤ mon w := by
  simpa [abs_of_pos (mon_pos _)] using ((hy.apply i).abs_lt (ExactPrice.mon _).low).le

omit [Request] [Design] [Forecast] m [RoomTheory] in
private theorem smaller {u v : K} (h : |u| ≤ v) (e : High x v) : High x u :=
  e.imp fun _ ⟨l,hp⟩ => ⟨l,hp.of_abs_le (h.trans (le_abs_self _))⟩

theorem chart_net (hq : q ∈ c.Q s) :
    Set.MapsTo c.ann.chart (disc s.rindTurn q) (disc s.seam (c.ann.chart q)) := by
  intro z hz
  have hzq : z ∈ c.Q s :=
    m.proper.kit.disc_Q hq (disc_anti (by xpay s.weight_pos []) hz)
  refine mem_disc.mpr (high_pi_iff.mpr fun i => ?_)
  have b := m.proper.regular.chart_lip _ (m.proper.kit.Q_band hzq)
    (m.proper.kit.Q_band hq) (tiny (mem_disc.mp hz)) i
  exact smaller b (by dprice s.weight_pos [])

theorem perched (hq : q ∈ c.Q s) (hy : Y ∈ disc (s.fy 20) (c.ann.chart q)) :
    c.ann.chart (c.perch q Y) = Y ∧ c.perch q Y ∈ disc (s.fy 19) q := by
  have hx : Y ∈ c.X s := m.proper.kit.disc_X (m.chart_X hq)
    (disc_anti (by xpay s.weight_pos []) hy)
  have len := m.proper.regular.len
  have ll : Low s.seam c.ann.len := by zprice [len.pos.ne', len.inv]
  have ne : 100 * mon (s.fy 20) < c.ann.len := by
    have h : High s.seam (100 * mon (s.fy 20)) := by dprice s.weight_pos []
    exact lt_of_le_of_lt (le_abs_self _) (by
      simpa only [abs_of_pos len.pos] using h.abs_lt ll)
  obtain ⟨z,hz,rfl,e⟩ := m.proper.regular.branch_near _
    (m.proper.kit.Q_band hq) (m.proper.kit.X_tube hx) (tiny (mem_disc.mp hy)) ne
  have hd (i) : High (s.fy 19) (z i - q i) := smaller (e i) (by dprice s.weight_pos [ll])
  have ht (i) : |z i - q i| < 2 := by
    apply lt_of_le_of_lt (e i)
    rw [div_lt_iff₀ len.pos]
    karith [ne, len.pos]
  unfold perch
  rw [m.proper.regular.unchart_chart hz (ht 1) (ht 3)]
  exact ⟨rfl,mem_disc.mpr (high_pi_iff.mpr hd)⟩

theorem tug_hol (hq : q ∈ c.Q s) (hv : High (s.fy 20) v) :
    Hol (c.tug v) (disc s.rindTurn q) := by
  have hol : Hol c.ann.chart (disc s.rindTurn q) :=
    (m.proper.regular.chart_reg.hol _ (m.proper.kit.Q_band hq)).mono
      (disc_anti (by xpay s.weight_pos []))
  refine (m.proper.regular.unchart_reg.hol _ (m.branch hq)).comp
    (((Hol.id.apply 1).pair (Hol.id.apply 3)).pair (hol.add (Hol.const v))) ?_
  intro z hz
  have h : High s.seam (z - q) := (mem_disc.mp hz).mono (by xpay s.weight_pos [])
  refine mem_disc.mpr (high_prod_iff.mpr ⟨high_prod_iff.mpr ⟨h.apply 1,h.apply 3⟩, ?_⟩)
  change High _ (_ + _ - _)
  rw [add_sub_right_comm]
  exact (mem_disc.mp (m.chart_net hq hz)).add (hv.mono (by xpay s.weight_pos []))

theorem tugged (hq : q ∈ c.Q s) (hv : High (s.fy 20) v) :
    c.ann.chart (c.tug v q) = c.ann.chart q + v ∧ c.tug v q ∈ disc (s.fy 19) q :=
  m.perched hq (by rwa [mem_disc,add_sub_cancel_left])

theorem pitch_nudge {U : K4} (hu : U ∈ c.X s) (hY : Y ∈ disc (s.fy 20) U) :
    High (s.fy 19) (c.ann.pitch Y - c.ann.pitch U) := by
  obtain ⟨q,hq,rfl⟩ := m.chart_onto hu
  obtain ⟨e,hz⟩ := m.perched hq hY
  have hzq : c.perch q Y ∈ c.Q s :=
    m.proper.kit.disc_Q hq (disc_anti (by xpay s.weight_pos []) hz)
  rw [← e,m.proper.regular.pitch_chart (m.proper.kit.Q_band hzq),
    m.proper.regular.pitch_chart (m.proper.kit.Q_band hq)]
  exact (mem_disc.mp hz).apply 2

variable {U : K4}

theorem tussock_disc (hu : U ∈ c.tussock s σ)
    (hY : Y ∈ disc (s.fy 20) U) : Y ∈ c.tussock s σ := by
  obtain ⟨q,⟨hn,ht⟩,rfl⟩ := hu
  obtain ⟨e,hz⟩ := m.perched (m.range_chart (m.wake_range (m.at_hard hn).2.2)) hY
  have he (i) : Price (s.fy 19) (c.perch q Y i - q i) := ((mem_disc.mp hz).apply i).price
  refine ⟨_,⟨?_,ht.of_price ((he 3).mono (by xpay s.weight_pos []))⟩,e⟩
  rw [← sub_add_cancel (c.wand s (c.perch q Y 2)) (c.wand s (q 2)), wand_sub]
  exact (((he 2).div (alpha_exact s).low).neg.mono (by xpay s.weight_pos [])).add hn

theorem forest_disc {r : ℝ} (lo : 0.34*s.w ≤ r) (hi : r ≤ 0.4*s.w)
    (hu : U ∈ c.forest s r) (hY : Y ∈ disc (s.fy 20) U) : Y ∈ c.forest s r := by
  have h := (m.buds lo).mp hu
  have hd : High (s.fy 19) (c.ann.level Y - c.ann.level U) := by
    rw [Ann.level, Ann.level, depth_diff]
    simpa only [add_zero] using (m.pitch_nudge (m.range_sleeve h.1) hY).mul_price m.a_price
  refine (m.buds lo).mpr ⟨h.1.perturb (hd.mono (by rw [m.span_eq]; xpay s.weight_pos [])), ?_⟩
  rcases le_total (c.ann.level Y) 0 with hn | hn
  · rw [max_eq_left hn]; exact .zero
  rw [max_eq_right hn]
  have g := hd.price.mono (le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hi s.weight_pos.le) c.baseFee)
    (by xpay s.weight_pos [m.base_bounds]))
  exact (g.add h.2).of_le hn ((sub_add_cancel _ _).symm.le.trans
    (add_le_add_right (le_max_right ..) _))

end Quay

/-! A capped test disc swallows translations. -/

abbrev rimCap (s : Stage) := s.fy 11

theorem close_box (hc : h ≤ rimCap s) :
    disc (s.fy 19) q ⊆ rindBox s h q := by
  intro u hu i
  have g := (mem_disc.mp hu).apply i
  have r : s.rindTurn ≤ s.fy 19 := by xpay s.weight_pos []
  fin_cases i
  · exact g.mono r
  · exact g.mono r
  · exact g.mono (hc.trans (by xpay s.weight_pos []))
  · exact g.mono (show s.bandN ≤ _ by xpay s.weight_pos [])

namespace Brink
variable (b : c.Brink s Z h q)
include b

theorem cap [BarkTheory] (m : c.Quay s d G) :
    c.Brink s Z (min h (rimCap s)) q := by
  rcases le_total h (rimCap s) with h'|h'
  · rwa [min_eq_left h']
  · rw [min_eq_right h']; exact ⟨b.wake,m.full_husk b.wake⟩

end Brink

/-! ## Penrose coordinates -/

def downChart (c : Chamber) (s : Stage) (u : K4) :=
  c.deploy (dil s.α u)

variable {u : K4}

theorem down_pos : c.ann.chart (c.downChart s u) = c.pen s u := rfl

theorem dil_inv (s : Stage) (u) : dil s.α (dil s.α⁻¹ u) = u := by
  have n := (alpha_pos s).ne'
  funext i
  fin_cases i <;> simp [dil, dilWeight, n]

theorem inv_dil (s : Stage) (u) : dil s.α⁻¹ (dil s.α u) = u := by
  have n := (alpha_pos s).ne'
  funext i
  fin_cases i <;> simp [dil, dilWeight, n]

theorem up_scaled (c : Chamber) (s : Stage) (q) :
    dil s.α (c.upChart s q) = c.fold q :=
  dil_inv _ _

theorem pen_add (hu : u ∈ s.U) (hv : v 2 = 0) : u + v ∈ s.U := by
  change High _ (_ * (u 2 + v 2))
  rw [hv,add_zero]
  exact hu

omit [Request] [Design] [Forecast] in
theorem step_back {f : Frame} {w : ℝ} (hf : f.Valid w) (z) :
    f.move (f.back z) = z := by
  have t := mul_ne_zero hf.α_pos.ne' hf.drift.ct_ne
  have g := mul_ne_zero (pow_ne_zero 2 hf.α_pos.ne') hf.drift.cu_ne
  funext i
  fin_cases i <;>
    simp [Frame.move, Frame.t, Frame.z, Frame.back, mul_div_cancel₀ _ t,
      mul_div_cancel₀ _ g, mul_div_cancel₀ _ hf.α_pos.ne']

namespace Quay
variable (m : c.Quay s d G)
include m

theorem up_mem (hq : q ∈ c.Q s) : c.upChart s q ∈ s.U := by
  change dil s.α (c.upChart s q) ∈ s.Y
  rw [up_scaled]
  exact m.proper.fold_maps hq

theorem down_mem (hu : u ∈ s.U) : c.downChart s u ∈ c.Q s := m.proper.deploy_maps hu

theorem down_up (hq : q ∈ c.Q s) : c.downChart s (c.upChart s q) = q := by
  rw [downChart,up_scaled,m.proper.deploy_fold hq]

theorem up_down (hu : u ∈ s.U) : c.upChart s (c.downChart s u) = u := by
  rw [upChart,downChart,m.proper.fold_deploy hu,inv_dil]

theorem up_pos (hq : q ∈ c.Q s) : c.pen s (c.upChart s q) = c.ann.chart q := by
  rw [← down_pos,m.down_up hq]

theorem down_shift (hu : u ∈ s.U) (hn : v 2 = 0) (ht : Turn (v 3)) :
    c.downChart s (u+v) = c.downChart s u + s.frame.move v := by
  have e : dil s.α (u+v) = dil s.α u + dil s.α v :=
    funext fun _ => mul_add _ _ _
  rw [downChart, e, m.proper.deploy_shift hu
    (show s.α * v 2 = 0 by rw [hn,mul_zero]) (by change Turn (1 * v 3); rwa [one_mul]),
    inv_dil, downChart]

theorem up_shift (hq : q ∈ c.Q s) (hn : z 2 = 0) (ht : Turn (z 3)) :
    c.upChart s (q+z) = c.upChart s q + s.frame.back z := by
  have e : s.frame.back z 2 = 0 := by
    change z 2 / _ = 0
    rw [hn, zero_div]
  rw [← m.up_down (pen_add (m.up_mem hq) e), m.down_shift (m.up_mem hq) e ht,
    step_back m.proper.valid.frame, m.down_up hq]

/-! ### Sleeve comparison

Pitch offset and scaled penrose coordinate determine one another's
price at every relevant scale.
-/

theorem deploy_approx (hu : u ∈ s.U) :
    |c.pJ - c.downChart s u 2 - s.α * u 2| ≤
      |s.α * u 2| / 10 + mon (s.fy (s.cost / 2)) := by
  convert m.proper.deploy_n (y := dil s.α u) hu using 1
  · rw [sub_right_comm, abs_sub_comm]; rfl
  · rfl

omit [Request] [Design] [Forecast] m in
private theorem close_price {a b n : K} (e : |a-b| ≤ |b| / 10 + n) (hn : Price x n) :
    Price x a ↔ Price x b := by
  constructor
  · intro ha
    have le : |b| ≤ 2*|a| + 2*|n| := by
      have h := abs_sub a (a-b)
      rw [sub_sub_cancel] at h
      karith [h, e, le_abs_self n,
        abs_nonneg a, abs_nonneg n]
    zprice +sign [ha,hn,le]
  · intro hb
    zprice +sign [e,hb,hn]

theorem price_axis (hu : u ∈ s.U) (hx : x ≤ s.fy (s.cost / 2)) :
    Price x (c.pJ - c.downChart s u 2) ↔ Price x (s.α * u 2) :=
  close_price (m.deploy_approx hu) ((Price.mon _).mono hx)

theorem price_wand (hu : u ∈ s.U) (hx : x ≤ s.fy 40) :
    Price x (c.wand s (c.downChart s u 2)) ↔ Price x (u 2) := by
  have h := m.price_axis hu
    (show s.peel + x ≤ s.fy (s.cost / 2) from
      (add_le_add_right hx s.peel).trans (by xpay s.weight_pos []))
  constructor
  · intro p
    have g := (alpha_exact s).price.mul p
    rw [wand,mul_div_cancel₀ _ (alpha_pos s).ne'] at g
    simpa [(alpha_pos s).ne'] using (h.mp g).div (alpha_exact s).low
  · intro p
    simpa only [wand, add_sub_cancel_left] using
      (h.mpr ((alpha_exact s).price.mul p)).div (alpha_exact s).low

/-- Approximation by the section coordinate, valid in the whole hard sleeve. -/
theorem wand_section (hu : u ∈ s.U) (h : Price (s.fy (-0.01)) (u 2)) :
    Price (s.fy 0.4) (c.wand s (c.downChart s u 2) - u 2 / s.ξ (u 3)) := by
  have g := (alpha_exact s).price.mul h
  have e := m.proper.deploy_ξ (y := dil s.α u) hu g
  change Price _ (c.pJ - _ - s.α * u 2 / s.ξ (1 * u 3)) at e
  have p := e.div (alpha_exact s).low
  rw [one_mul, mul_div_assoc, sub_div, mul_div_cancel_left₀ _ (alpha_pos s).ne'] at p
  exact p.mono (le_sub_iff_add_le.mpr (le_min (by xpay s.weight_pos []) (by xpay s.weight_pos [])))

theorem axis_angle (hu : u ∈ s.U) (hx : x ≤ s.fy (s.cost / 2))
    (h : Price x (s.α * u 2)) : Price x (c.downChart s u 3 - u 3) := by
  have e := m.proper.deploy_s (y := dil s.α u) hu
  change |c.downChart s u 3 - 1 * u 3| ≤ _ at e
  rw [one_mul] at e
  exact (h.abs.add ((Price.mon _).mono hx)).of_abs_le (e.trans (le_abs_self _))

end Quay

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber
