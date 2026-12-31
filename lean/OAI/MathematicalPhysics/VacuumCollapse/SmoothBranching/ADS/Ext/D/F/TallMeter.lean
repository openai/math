module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallChance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Lengths in the emission frame

Some radial geometry and prices for the two solves of ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped XPay

open ZoomCalc T.Glide

open Ultra

section
variable [Request] [Design] [Forecast] [Zoom]

namespace Chance

variable (c : Chance)

theorem f_pos : 0 < c.f := by xpay c.y.pos []
theorem ω_pos : 0 < c.ω := by xpay c.y.pos []
theorem db_pos : 0 < c.db := by xpay c.y.pos []
theorem geo_pos : 0 < geo c.y := by xpay c.y.pos []
theorem dfee_pos : 0 < c.dfee := by xpay c.y.pos []

theorem a_pos : 0 < c.d.a := mon_pos _
theorem a_exact : ExactPrice (c.f * 10) c.d.a := ExactPrice.mon _

theorem Δ_pos : 0 < c.d.Δ := mon_pos _
theorem Δ_exact : ExactPrice c.dfee c.d.Δ := by
  unfold dfee
  rw [div_eq_mul_one_div]
  exact ExactPrice.mon _

theorem δ_pos : 0 < c.d.δ := mon_pos _
theorem δ_exact : ExactPrice c.db c.d.δ := ExactPrice.mon _

theorem L_pos : 0 < c.d.Ldiam :=
  mul_pos (by norm_num) (sq_pos_of_pos c.δ_pos)
theorem L_exact : ExactPrice (2*c.db) c.d.Ldiam := by
  zprice [c.δ_exact]

theorem boxEnd_pos : 0 < c.boxEnd := mon_pos _
theorem boxEnd_exact : ExactPrice (c.ω * 0.270) c.boxEnd := ExactPrice.mon _

end Chance

namespace Frame

variable (p : Frame)

/-- The price of the frame width. -/
def wfee : ℝ :=
  match p.act with
  | .fan => 2 * p.db
  | .emit => p.ω * 0.272

/-- Ordering of length prices. -/
theorem sizes :
    p.dfee < p.db ∧ p.db < p.tang ∧ p.tang < p.len ∧
    2 * p.db ≤ p.len ∧ p.len ≤ p.wfee ∧ p.wfee < p.ω := by
  unfold tang len wfee
  cases p.act <;> dsimp only <;> xpay p.y.pos []

theorem len_bounds : 2 * p.db ≤ p.len ∧ p.len ≤ p.ω :=
  ⟨p.sizes.2.2.2.1, p.sizes.2.2.2.2.1.trans p.sizes.2.2.2.2.2.le⟩

theorem wfee_bounds : 2 * p.db ≤ p.wfee ∧ p.wfee ≤ p.ω :=
  ⟨p.sizes.2.2.2.1.trans p.sizes.2.2.2.2.1, p.sizes.2.2.2.2.2.le⟩

theorem tang_bounds : p.db ≤ p.tang ∧ p.tang ≤ p.ω :=
  ⟨p.sizes.2.1.le, p.sizes.2.2.1.le.trans p.len_bounds.2⟩

theorem tang_pos : 0 < p.tang := p.db_pos.trans p.sizes.2.1
theorem len_pos : 0 < p.len := p.tang_pos.trans p.sizes.2.2.1
theorem wfee_pos : 0 < p.wfee := p.len_pos.trans_le p.sizes.2.2.2.2.1

theorem span_pos : 0 < p.span := by
  unfold span
  split
  · exact p.L_pos
  · exact p.boxEnd_pos

theorem span_exact : ExactPrice p.len p.span := by
  unfold len span
  cases p.act
  · exact p.L_exact
  · exact p.boxEnd_exact

theorem width_pos : 0 < p.width := by
  unfold width
  split
  · exact mul_pos (by norm_num) p.L_pos
  · exact mon_pos _

theorem width_exact : ExactPrice p.wfee p.width := by
  unfold wfee width
  cases p.act <;> dsimp only
  · zprice [p.L_exact]
  · exact ExactPrice.mon _

theorem width_span : p.width ≤ 1e-10 * p.span := by
  unfold width span
  cases p.act
  · exact le_rfl
  · change mon (p.ω * 0.272) ≤ 1e-10 * p.boxEnd
    zprice +sign [p.boxEnd_exact, p.boxEnd_pos, p.ω_pos]

theorem span_le : p.span ≤ p.L := by
  unfold span
  split
  · exact le_rfl
  · have : 2*p.db < p.ω*0.270 := by xpay p.y.pos []
    zprice +sign [p.boxEnd_exact, p.L_exact, p.L_pos, this]

theorem width_le : p.width ≤ 1e-10 * p.L :=
  p.width_span.trans (mul_le_mul_of_nonneg_left p.span_le (by norm_num))

/-! ### Fuzzy inequalities -/

omit [Request] [Design] [Forecast] in
theorem within_iff {u x : K} (hu : 0 ≤ u) :
    within u x ↔ Fuzzy x u := by
  simp only [within, add_mul, one_mul, Fuzzy, abs_of_nonneg hu]

theorem workX_iff {x} :
    p.workX x ↔ Fuzzy (-x) (0.3*p.L) ∧ Fuzzy x p.width := by
  rw [workX, within_iff (mul_nonneg (by norm_num) p.L_pos.le), within_iff p.width_pos.le]

theorem workX_perturb {x y} (h : p.workX x) (d : High p.wfee (y-x)) :
    p.workX y := by
  rw [workX_iff] at h ⊢
  have l : Low (2*p.db) (0.3*p.L) := by zprice [p.L_exact]
  exact ⟨h.1.perturb l (by simpa only [neg_sub_neg, neg_sub] using
      (d.mono p.wfee_bounds.1).neg),
    h.2.perturb p.width_exact.low d⟩

theorem workX_bound {x} (h : p.workX x) :
    |x| ≤ 0.6 * p.L := by
  rw [workX_iff] at h
  exact abs_le.mpr
    ⟨by linarith only [h.1.two_mul (mul_nonneg (by norm_num) p.L_pos.le)],
     by linarith only [h.2.two_mul p.width_pos.le, p.width_le, p.width_pos]⟩

theorem workX_price {x} (h : p.workX x) : Price (2*p.db) x := by
  have le : |x| ≤ |p.L| := by linarith only [p.workX_bound h, p.L_pos, le_abs_self p.L]
  exact p.L_exact.price.of_abs_le le

end Frame

/-! ## Near the station -/

namespace Chance

variable (c : Chance)

/-- Rough halo of the region of work. -/
abbrev halo (x : K) := High (2*geo c.y) x

theorem db_halo {x} (h : Price c.db x) : c.halo x := h.high (by xpay c.y.pos [])

theorem db_halo₂ {x} (h : Price (2*c.db) x) : c.halo x := h.high (by xpay c.y.pos [])

namespace Valid

variable {c} (v : c.Valid)
include v

theorem halo_le {x} (h : c.halo x) : |x| ≤ c.b.a*c.b.quiet/2 := by
  have p : 0 < c.b.a*c.b.quiet/2 :=
    div_pos (mul_pos v.regular.a.pos v.regular.quiet.pos) (by norm_num)
  rw [← abs_of_pos p]
  exact (h.abs_lt (by zprice [v.regular.a.inv, v.regular.quiet.inv,
    v.regular.a.pos, v.regular.quiet.pos])).le

theorem halo_tube {X} (h : c.halo (c.b.level X)) : X ∈ c.b.tube :=
  Door.tube v.regular (v.halo_le h)

theorem halo_band {u : K4} (h : c.halo (u 2)) : u ∈ c.b.pocketBand :=
  Door.band v.regular (v.halo_le h)

theorem lifts_level : Lifts c.b.level :=
  LiftsOn.mul (.const _) (v.regular.pitch_lifts.sub (.const _))

theorem hol_level {X} (h : c.halo (c.b.level X)) :
    Hol c.b.level (disc (geo c.y) X) :=
  Hol.mul (.const _) ((v.regular.pitch_reg.hol X (v.halo_tube h)).sub (.const _))

end Valid

end Chance

namespace Frame

variable (p : Frame)

/-- Handy disc on which to use the depth. -/
abbrev wcart := p.wfee + geo p.y

theorem wcart_bounds : 2*p.db ≤ p.wcart ∧ p.wcart ≤ p.ω + geo p.y :=
  ⟨p.wfee_bounds.1.trans (le_add_of_nonneg_right p.geo_pos.le), add_le_add p.wfee_bounds.2 le_rfl⟩

theorem workX_halo {x} (h : p.workX x) : p.halo x :=
  p.db_halo₂ (p.workX_price h)

theorem work_halo {X} (h : X ∈ p.work) : p.halo (p.depth X) :=
  p.workX_halo h

theorem depth_maps (v : p.Valid) (X) :
    Set.MapsTo p.depth (disc p.wcart X) (disc p.wfee (p.depth X)) :=
  fun _ h => Door.high_level v.regular h

theorem work_wide (v : p.Valid) {X} (h : X ∈ p.work) :
    disc p.wcart X ⊆ p.work :=
  fun _ g => p.workX_perturb h (p.depth_maps v X g)

/-- Use scalar holomorphy near the station and constancy away. -/
theorem uniform_of_scalar (v : p.Valid) {f : K → K} (r : UniformZ p.wfee f)
    {k : K} (off : ∀ x, ¬ p.halo x → f x = k) :
    UniformZ p.wcart (f ∘ p.depth) where
  lifts := v.lifts_level.post r.lifts
  hol X := by
    by_cases h : p.halo (p.depth X)
    · have m : geo p.y ≤ p.wcart := le_add_of_nonneg_left p.wfee_pos.le
      exact (r.hol _).comp ((v.hol_level h).mono (fun _ g => High.mono g m))
        (p.depth_maps v X)
    · apply (Hol.const k).congr
      intro Y g
      have d : High p.wfee (p.depth Y - p.depth X) := p.depth_maps v X g
      symm; apply off; intro a; apply h
      have m : 2*geo p.y ≤ p.wfee := p.wfee_bounds.1.trans' (by xpay p.y.pos [])
      simpa using a.sub (d.mono m)

end Frame
end

/-! ## Radial masks -/

namespace Frame

variable [Zoom]

/-- Plateau of a window. -/
theorem window_one {a b c d x : K} (h : a < b) (i : c < d)
    (l : b ≤ x) (r : x ≤ c) :
    switch a b x * switch d c x = 1 := by
  rw [← one_mul (1:K)]
  apply congrArg₂
  · apply K.smoothTransition.one_of_one_le
    rwa [le_div_iff₀ (sub_pos.mpr h), one_mul, sub_le_sub_iff_right]
  · apply K.smoothTransition.one_of_one_le
    rwa [le_div_iff_of_neg (sub_neg.mpr i), one_mul, sub_le_sub_iff_right]

theorem window_range {a b c d x : K} (h : a < b) (i : c < d)
    (nz : switch a b x * switch d c x ≠ 0) :
    a < x ∧ x < d := by
  constructor
  · by_contra! he
    have e : switch a b x = 0 :=
      K.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (sub_nonneg.mpr h.le))
    exact nz (by rw [e, zero_mul])
  · by_contra! he
    have e : switch d c x = 0 :=
      K.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr i.le))
    exact nz (by rw [e, mul_zero])

theorem window_price (a b c d x : K) :
    Price 0 (switch a b x * switch d c x) := by
  rw [← zero_add (0 : ℝ)]
  exact (Price.smoothTransition _).mul (Price.smoothTransition _)

theorem switch_uniform [ElemTheory] {w : ℝ} {a b : K} (h : Low w (b-a)) :
    UniformZ w (switch a b) := by
  unfold switch
  simp only [div_eq_mul_inv]
  refine ⟨((LiftsOn.id.sub (.const _)).mul (.const _)).smoothTransition, fun x => ?_⟩
  apply (hol_smoothTransition ((x-a)*(b-a)⁻¹)).comp
    ((Hol.id.sub (.const _)).mul (.const _))
  intro y hy
  change High 0 (_ - _)
  rw [← sub_mul, sub_sub_sub_cancel_right]
  zprice [h, hy]

theorem window_uniform [ElemTheory] {w : ℝ} {a b c d : K}
    (h : Low w (b-a)) (i : Low w (c-d)) :
    UniformZ w (fun x => switch a b x * switch d c x) :=
  ⟨(switch_uniform h).lifts.mul (switch_uniform i).lifts, fun x =>
    ((switch_uniform h).hol x).mul ((switch_uniform i).hol x)⟩

variable [Request] [Design] [Forecast] (p : Frame)

/-! ### Trim -/

theorem trimX_zero {x} (l : -1.1e-4*p.L ≤ x) (r : x ≤ 0.06*p.width) :
    p.trimX x = 0 := by
  rw [trimX, sub_eq_zero]
  exact (window_one (by linarith only [p.L_pos]) (by linarith only [p.width_pos]) l r).symm

theorem trimX_range {x} (h : p.trimX x ≠ 1) :
    -1.9e-4*p.L < x ∧ x < 0.09*p.width := by
  simp only [trimX, ne_eq, sub_eq_self] at h
  exact window_range (by linarith only [p.L_pos]) (by linarith only [p.width_pos]) h

theorem trimX_off {x} (h : ¬ p.workX x) : p.trimX x = 1 := by
  by_contra g
  obtain ⟨l, r⟩ := p.trimX_range g
  exact h (p.workX_iff.mpr
    ⟨.of_le (by linarith only [p.L_pos,l]), .of_le (by linarith only [p.width_pos,r])⟩)

theorem trimX_price (x) : Price 0 (p.trimX x) :=
  Price.one.sub (window_price ..)

theorem trimX_uniform [ElemTheory] : UniformZ p.wfee p.trimX := by
  have r : UniformZ p.wfee
      (fun x => switch (-1.9e-4*p.L) (-1.1e-4*p.L) x *
        switch (0.09*p.width) (0.06*p.width) x) := by
    apply window_uniform <;> rw [← sub_mul] <;> norm_num
    · zprice [p.L_exact, p.wfee_bounds.1]
    · zprice [p.width_exact]
  exact ⟨LiftsOn.sub (.const _) r.lifts, fun x => Hol.sub (.const _) (r.hol x)⟩

theorem trim_uniform [ElemTheory] (v : p.Valid) : UniformZ p.wcart p.trim :=
  p.uniform_of_scalar v p.trimX_uniform fun _ h => p.trimX_off fun g => h (p.workX_halo g)

/-! ### Hook -/

theorem hookX_one {x} (l : -2.1e-6*p.L ≤ x) (r : x ≤ 0.51*p.width) :
    p.hookX x = 1 :=
  window_one (by linarith only [p.L_pos]) (by linarith only [p.width_pos]) l r

theorem hookX_range {x} (h : p.hookX x ≠ 0) :
    -3.9e-6*p.L < x ∧ x < 0.79*p.width :=
  window_range (by linarith only [p.L_pos]) (by linarith only [p.width_pos]) h

theorem hookX_off {x} (h : ¬ p.workX x) : p.hookX x = 0 := by
  by_contra g
  obtain ⟨l, r⟩ := p.hookX_range g
  exact h (p.workX_iff.mpr
    ⟨.of_le (by linarith only [p.L_pos,l]), .of_le (by linarith only [p.width_pos,r])⟩)

theorem hookX_price (x) : Price 0 (p.hookX x) := window_price ..

theorem hookX_uniform [ElemTheory] : UniformZ p.wfee p.hookX := by
  apply window_uniform <;> rw [← sub_mul] <;> norm_num
  · zprice [p.L_exact, p.wfee_bounds.1]
  · zprice [p.width_exact]

theorem hook_uniform [ElemTheory] (v : p.Valid) : UniformZ p.wcart p.hook :=
  p.uniform_of_scalar v p.hookX_uniform fun _ h => p.hookX_off fun g => h (p.workX_halo g)

/-! ### Seat -/

def sit : K := match p.act with
  | .fan => 2.004*p.L
  | .emit => 1.2*p.width

def stand : K := match p.act with
  | .fan => 2.009*p.L
  | .emit => 1.9*p.width

theorem seatX_eq : p.seatX = fun x =>
    switch (-1.9e-5*p.L) (-1.1e-5*p.L) x * switch p.stand p.sit x := by
  unfold seatX sit stand
  cases p.act <;> rfl

theorem ranking : 1.2*p.width ≤ p.sit ∧ p.sit < p.stand ∧ p.stand ≤ 2.009*p.L := by
  unfold sit stand
  cases p.act <;> dsimp only <;>
    exact ⟨by linarith only [p.width_le, p.L_pos],
      by linarith only [p.L_pos, p.width_pos], by linarith only [p.width_le, p.L_pos]⟩

theorem seatX_one {x} (l : -1.1e-5*p.L ≤ x) (r : x ≤ p.sit) : p.seatX x = 1 := by
  rw [seatX_eq]
  exact window_one (by linarith only [p.L_pos]) p.ranking.2.1 l r

theorem seatX_range {x} (h : p.seatX x ≠ 0) :
    -1.9e-5*p.L < x ∧ x < p.stand := by
  rw [seatX_eq] at h
  exact window_range (by linarith only [p.L_pos]) p.ranking.2.1 h

theorem seatX_price (x) : Price 0 (p.seatX x) := by
  rw [seatX_eq]
  exact window_price ..

theorem seatX_uniform [ElemTheory] : UniformZ p.wfee p.seatX := by
  rw [seatX_eq]
  apply window_uniform
  · rw [← sub_mul]
    norm_num
    zprice [p.L_exact, p.wfee_bounds.1]
  · unfold sit stand
    cases p.act <;> dsimp only <;> rw [← sub_mul] <;> norm_num
    · zprice [p.L_exact, p.wfee_bounds.1]
    · zprice [p.width_exact]

theorem seatX_halo {x} (h : p.seatX x ≠ 0) : p.halo x := by
  obtain ⟨l,r⟩ := p.seatX_range h
  apply p.db_halo₂
  have t : Price (2*p.db) (3*p.L) := by zprice [p.L_exact]
  refine t.of_abs_le ((abs_le.mpr ?_).trans (le_abs_self _))
  exact ⟨by linarith only [p.L_pos, l], by linarith only [p.L_pos, p.ranking.2.2, r]⟩

theorem seat_uniform [ElemTheory] (v : p.Valid) : UniformZ p.wcart p.seat :=
  p.uniform_of_scalar v p.seatX_uniform (k := 0) fun _ h =>
    by_contra fun g => h (p.seatX_halo g)

/-! ### Putting them together -/

/-- Only positive depth gets to see prior payload in the seat. -/
theorem seat_trim_lower {x} (s : p.seatX x ≠ 0) (t : p.trimX x ≠ 0) :
    0.06*p.width < x :=
  lt_of_not_ge fun g => t (p.trimX_zero (by
    linarith only [p.L_pos,(p.seatX_range s).1]) g)

theorem hook_seat {x} (h : p.hookX x ≠ 0) : p.seatX x = 1 :=
  p.seatX_one (by linarith only [p.L_pos,(p.hookX_range h).1]) (by
    linarith only [p.width_pos, p.ranking.1,(p.hookX_range h).2])

end Frame

/-! ## The tapered floor

We use it at frame spans. In addition to regularity, we want its extremely
slow change in *relative* terms. Work with the logarithm on the whole aperture
disc; the ratio then costs nothing.
-/

variable [Request] [Design] [Forecast] [Zoom]

namespace Frame

variable (p : Frame)

abbrev lip : K := 1e4 * p.d.a

theorem lip_pos : 0 < p.lip := mul_pos (by norm_num) p.a_pos
theorem lip_exact : ExactPrice (p.f*10) p.lip := by zprice [p.a_exact]

theorem lip_le_span : p.lip ≤ p.span := by
  have : p.len < p.f*10 := by xpay p.y.pos [p.len_bounds]
  zprice +sign [p.span_pos, p.span_exact, p.lip_exact, this]

private def shade (Y : K) := (p.span/p.lip).log * p.net Y

private theorem shade_bounds (v : p.Valid) (Y) :
    0 ≤ p.shade Y ∧ p.shade Y ≤ (p.span / p.lip).log := by
  have l : 0 ≤ (p.span / p.lip).log := by
    rw [← K.log_one]
    apply K.log_le_log zero_lt_one
    rw [le_div_iff₀ p.lip_pos, one_mul]
    exact p.lip_le_span
  exact ⟨mul_nonneg l (v.net_bounds Y).1,
    mul_le_of_le_one_right l (v.net_bounds Y).2⟩

private theorem shade_ok (v : p.Valid) (Y) : ExpOK (p.shade Y) :=
  (ExpOK.log _).of_le (p.shade_bounds v Y).2

theorem floor_bounds (v : p.Valid) (Y) :
    p.lip ≤ p.floor p.span Y ∧ p.floor p.span Y ≤ p.span := by
  change _ ≤ p.lip * (p.shade Y).exp ∧ p.lip * (p.shade Y).exp ≤ _
  constructor
  · refine le_mul_of_one_le_right p.lip_pos.le ?_
    simpa only [K.exp_zero] using K.exp_le_exp (p.shade_ok v Y) (p.shade_bounds v Y).1
  · rw [← le_div_iff₀' p.lip_pos, K.exp_le_iff (p.shade_ok v Y) (div_pos p.span_pos p.lip_pos)]
    exact (p.shade_bounds v Y).2

theorem floor_pos (v : p.Valid) (Y) : 0 < p.floor p.span Y :=
  p.lip_pos.trans_le (p.floor_bounds v Y).1

theorem floor_price (v : p.Valid) (Y) : Price p.len (p.floor p.span Y) :=
  p.span_exact.price.of_le (p.floor_pos v Y).le (p.floor_bounds v Y).2

theorem floor_low (v : p.Valid) (Y) : Low (p.f*10) (p.floor p.span Y) :=
  Fuzzy.low (.of_le (p.floor_bounds v Y).1) p.lip_pos.le p.lip_exact.low

theorem floor_inner (v : p.Valid) {Y} (h : p.d.Ap p.b 510 Y) :
    p.floor p.span Y = p.span := by
  change p.lip * ((p.span/p.lip).log * p.net Y).exp = _
  rw [v.net_one h, mul_one, K.exp_log (div_pos p.span_pos p.lip_pos),
    mul_div_cancel₀ _ p.lip_pos.ne']

theorem floor_outer (v : p.Valid) {Y} (h : ¬ p.d.Ap p.b 505 Y) :
    p.floor p.span Y = p.lip := by
  simp only [Chance.floor, v.net_zero h, mul_zero, K.exp_zero, mul_one, lip]

theorem floor_turn (v : p.Valid) (Y : K) {t} (h : Turn t) :
    p.floor p.span (Y + p.b.a * t) = p.floor p.span Y := by
  simp only [Chance.floor, v.net_turn Y h]

private theorem shade_uniform (v : p.Valid) : UniformZ p.dfee p.shade :=
  ⟨LiftsOn.mul (.const _) v.net_width.lifts,
   fun Y => Hol.mul (.const _) (v.net_width.hol Y)⟩

private theorem shade_price (v : p.Valid) (Y) : Price 0 (p.shade Y) :=
  (Price.log _).of_le (p.shade_bounds v Y).1 (p.shade_bounds v Y).2

variable [ArcTheory] [ElemTheory]

omit [ElemTheory] in
private theorem shade_maps (v : p.Valid) (Y) :
    Set.MapsTo p.shade (disc p.dfee Y) (disc 0 (p.shade Y)) :=
  ((p.shade_uniform v).hol Y).mapsTo_disc (fun _ _ => p.shade_price v _)

theorem floor_uniform (v : p.Valid) : UniformZ p.dfee (p.floor p.span) where
  lifts := LiftsOn.mul (.const _) ((p.shade_uniform v).lifts.exp fun _ _ => p.shade_ok v _)
  hol Y := Hol.mul (.const _) ((hol_exp (p.shade_ok v Y)).comp
    ((p.shade_uniform v).hol Y) (p.shade_maps v Y))

omit [Request] [Design] [Forecast] in
private theorem exp_close {x : K} (h : High 0 x) : High 0 (x.exp - 1) := by
  have bound (y : K) (hy : y ∈ disc 0 (0 : K)) : Price 0 y.exp := by
    have t : High 0 y := by simpa using show High 0 (y-0) from hy
    have le : y ≤ K.real 1 := by
      rw [map_one]
      zprice +sign [t]
    apply (Price.real (Real.exp 1)).of_le (K.exp_nonneg t.expOK)
    rw [← K.exp_real]
    exact K.exp_le_exp (.real _) le
  have m : x ∈ disc 0 (0:K) := by change High 0 (x-0); simpa
  rw [← K.exp_zero]
  exact (hol_exp (High.expOK High.zero)).mapsTo_disc bound m

theorem floor_ratio (v : p.Valid) {x y} (h : y ∈ disc p.dfee x) :
    High 0 (p.floor p.span y / p.floor p.span x - 1) := by
  have t : High 0 (p.shade y - p.shade x) := p.shade_maps v x h
  have e : p.floor p.span y / p.floor p.span x = (p.shade y - p.shade x).exp := by
    rw [div_eq_iff (p.floor_pos v x).ne']
    change p.lip * (p.shade y).exp = _ * (p.lip * (p.shade x).exp)
    rw [mul_left_comm _ p.lip, ← K.exp_add t.expOK (p.shade_ok v x), sub_add_cancel]
  rw [e]
  exact exp_close t

end Frame

namespace Frame

variable (p : Frame) (v : p.Valid)
include v

theorem base_pos (Y) : 0 < p.base Y :=
  mul_pos (by norm_num) (p.floor_pos v Y)

theorem neg_pos (Y) : 0 < p.neg Y :=
  mul_pos (by norm_num) (p.floor_pos v Y)

theorem wake_iff {x Y} : p.wake x Y ↔ Fuzzy (-x) (p.base Y) :=
  within_iff (p.base_pos v Y).le

theorem base_low (Y) : Low (p.f*10) (p.base Y) := by zprice [p.floor_low v Y]
theorem neg_low (Y) : Low (p.f*10) (p.neg Y) := by zprice [p.floor_low v Y]

theorem base_price (Y) : Price p.len (p.base Y) := by zprice [p.floor_price v Y]
theorem neg_price (Y) : Price p.len (p.neg Y) := by zprice [p.floor_price v Y]

theorem base_turn (Y : K) {t} (h : Turn t) :
    p.base (Y + p.b.a * t) = p.base Y := by
  rw [base, base, p.floor_turn v Y h]

theorem neg_turn (Y : K) {t} (h : Turn t) :
    p.neg (Y + p.b.a * t) = p.neg Y := by
  rw [neg, neg, p.floor_turn v Y h]

variable [ArcTheory] [ElemTheory]

theorem base_uniform : UniformZ p.dfee p.base :=
  ⟨LiftsOn.mul (.const _) (p.floor_uniform v).lifts,
   fun Y => Hol.mul (.const _) ((p.floor_uniform v).hol Y)⟩

theorem neg_uniform : UniformZ p.dfee p.neg :=
  ⟨LiftsOn.mul (.const _) (p.floor_uniform v).lifts,
   fun Y => Hol.mul (.const _) ((p.floor_uniform v).hol Y)⟩

theorem base_ratio {x y} (h : y ∈ disc p.dfee x) :
    High 0 (p.base y / p.base x - 1) := by
  unfold base
  rw [mul_div_mul_left _ _ (by norm_num)]
  exact p.floor_ratio v h

theorem neg_ratio {x y} (h : y ∈ disc p.dfee x) :
    High 0 (p.neg y / p.neg x - 1) := by
  unfold neg
  rw [mul_div_mul_left _ _ (by norm_num)]
  exact p.floor_ratio v h

theorem floor_fuzzy {x y} (h : x ∈ disc p.dfee y) :
    Fuzzy (p.floor p.span x) (p.floor p.span y) := by
  have r : Fuzzy (p.floor p.span x / p.floor p.span y) 1 :=
    (Fuzzy.refl 1).perturb ExactPrice.one.low (p.floor_ratio v h)
  have s := r.mul_right (p.floor_pos v y).le
  rwa [div_mul_cancel₀ _ (p.floor_pos v y).ne', one_mul] at s

theorem base_fuzzy {x y} (h : x ∈ disc p.dfee y) :
    Fuzzy (p.base x) (p.base y) :=
  (p.floor_fuzzy v h).mul_left (by norm_num)

theorem neg_fuzzy {x y} (h : x ∈ disc p.dfee y) :
    Fuzzy (p.neg x) (p.neg y) :=
  (p.floor_fuzzy v h).mul_left (by norm_num)

theorem wake_perturb {x y X Y q}
    (h : p.wake x X) (dx : High q (y-x)) (w : Low q (p.base X))
    (d : High p.dfee (Y-X)) :
    p.wake y Y := by
  rw [p.wake_iff v] at h ⊢
  have g : High q (-y - -x) := by simpa only [neg_sub_neg,neg_sub] using dx.neg
  have e : High p.dfee (X-Y) := by simpa using d.neg
  exact (h.perturb w g).trans (p.base_fuzzy v e)

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
