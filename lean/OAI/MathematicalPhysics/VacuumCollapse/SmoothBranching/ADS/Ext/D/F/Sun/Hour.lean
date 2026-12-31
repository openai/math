module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Chamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.TallMeter

/-!
# Depth windows for optical averaging

The strip between the next lip scale and the rear shelf. See
`Chamber` for geometry on `Watch`, the (thickened) station. Also:

* `risk`, `raise` and `baud` fees in optical accounting.
* The shelf and depth masks and their widths.
* The contract `Newton` for iterating with a one-step divider.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

variable (c : Chance)

/-! ## Accounting -/

/-- Base depth spent, and fee needed to regularize. -/
abbrev lip := c.f * 10
abbrev baud := c.f * ADS.c 75
abbrev rear := 2 * c.db

/-- How fast to improve the Hamilton–Jacobi residual. -/
abbrev raise := 0.01 * c.db
abbrev coreFee := c.f * c.m.K

theorem clock_ranks :
    0 < g c ∧ 1e8 * g c ≤ raise c ∧ rear c ≤ 1e-8 * c.ω ∧ c.ω ≤ lip c ∧ 100*lip c ≤ baud c ∧
    1e6 * baud c ≤ coreFee c := by
  unfold g; ezprice [c.y.pos]

abbrev brim := c.fan.width
abbrev start := 2 * c.d.a

theorem brim_pos : 0 < brim c := c.fan.width_pos
theorem brim_exact : ExactPrice (rear c) (brim c) := c.fan.width_exact
theorem start_pos : 0 < start c := mul_pos (by norm_num) c.a_pos
theorem start_exact : ExactPrice (lip c) (start c) := by zprice [c.a_exact]

/-- The averaging domain. -/
structure Strip (x : K) : Prop where
  lo : Fuzzy (start c) x
  hi : Fuzzy x (8 * brim c)

omit [Request] [Design] [Forecast] in
/-- Move a nonzero depth at fixed absolute scale. -/
structure Step (x y : K) : Prop where
  ne : x ≠ 0
  diff : High (RoadRates.price x) (y-x)

/-- Depth is still close to the old side (the fan spectrum side). -/
def East (x : K) := RoadRates.price x < early c

/-- Quiet; all modes can stay. Shares an edge with the station. -/
def Calm (x : K) := late c ≤ RoadRates.price x

/-- Strictly quiet. Outside the station. -/
def Dark (x : K) := late c < RoadRates.price x

/-- End of shelf where the old plate will not be changed. -/
def Tail (x : K) := Fuzzy (6 * brim c) x

open Classical in
/-- The basic price floor during HJ. -/
def risk (x : K) : ℝ :=
  if East c x then 0.098 * coreFee c else 0.69 * coreFee c

variable {c} {x y : K}

namespace Step

variable (s : Step x y)
include s

section
omit [Request] [Design] [Forecast]

theorem back : Fuzzy y x :=
  (Fuzzy.refl _).perturb (RoadRates.exact_price s.ne).low s.diff

theorem fore : Fuzzy x y :=
  (Fuzzy.refl _).perturb_right (RoadRates.exact_price s.ne).low s.diff

theorem end_exact : ExactPrice (RoadRates.price x) y :=
  J.Eye.exact_disc (RoadRates.exact_price s.ne) s.diff

theorem cost : RoadRates.price y = RoadRates.price x := by
  zprice [s.end_exact, RoadRates.exact_price s.end_exact.ne_zero]

theorem symm : Step y x := ⟨s.end_exact.ne_zero, s.cost.symm ▸ s.diff.sub_symm⟩
end

theorem strip (hx : Strip c x) : Strip c y := ⟨hx.lo.trans s.fore, s.back.trans hx.hi⟩
theorem tail (h : Tail c x) : Tail c y := Fuzzy.trans h s.fore
theorem east (h : East c x) : East c y := by rw [East,s.cost]; exact h
theorem calm (h : Calm c x) : Calm c y := by rw [Calm,s.cost]; exact h
theorem dark (h : Dark c x) : Dark c y := by rw [Dark,s.cost]; exact h
theorem risk_eq (c) : risk c y = risk c x := by
  unfold risk; split
  · rename_i h; rw [ite_eq_left (s.symm.east h)]
  · rename_i h; rw [ite_eq_right (mt s.east h)]

end Step

namespace Strip
variable (h : Strip c x)
include h

theorem pos : 0 < x := h.lo.pos (start_pos c)
theorem price : Price (rear c) x := h.hi.price h.pos.le (by zprice [brim_exact c])
theorem low : Low (lip c) x := h.lo.low (start_pos c).le (start_exact c).low
theorem exact : ExactPrice (RoadRates.price x) x := RoadRates.exact_price h.pos.ne'
theorem cost : rear c ≤ RoadRates.price x ∧ RoadRates.price x ≤ lip c := by
  zprice [h.price,h.low,h.exact]

theorem lower : c.d.a ≤ x := by linarith only [h.lo.two_mul h.pos.le]
theorem upper : x ≤ 1e-9 * c.d.Ldiam := by
  have b := h.hi.coeff (mul_nonneg (by norm_num) (brim_pos c).le)
    (show (1:ℝ) < 5/4 by norm_num)
  rw [map_div₀,map_ofNat,map_ofNat] at b
  exact b.trans_eq (by change _ * (_ * (1e-10 * c.d.Ldiam)) = _; ring)

theorem wide : High (11*g c) x := h.price.high (by price [clock_ranks c])

end Strip

theorem watch_iff (p : 0 < x) :
    Watch c x ↔ ¬ East c x ∧ ¬ Dark c x := by
  simp only [East,Dark,not_lt]
  constructor
  · intro h; zprice [h.price,h.low,RoadRates.exact_price p.ne']
  · rintro ⟨a,b⟩; exact ⟨p,(RoadRates.exact_price p.ne').price.mono a,
      (RoadRates.exact_price p.ne').low.mono b⟩

theorem Strip.tri (h : Strip c x) : East c x ∨ Watch c x ∨ Dark c x := by
  rw [watch_iff h.pos]; tauto

theorem Dark.calm (h : Dark c x) : Calm c x := le_of_lt h
theorem Calm.west (h : Calm c x) : ¬ East c x :=
  not_lt_of_ge ((show early c ≤ late c by price [cheap c]).trans h)

theorem Tail.east (h : Tail c x) : East c x := by
  have p := (mul_pos (by norm_num) (brim_pos c) : 0 < 6 * brim c)
  have l : Low (rear c) x := Fuzzy.low h p.le (by zprice [brim_exact c])
  unfold East; zprice [RoadRates.exact_price l.ne_zero,l,clock_ranks c]

theorem Watch.west (h : Watch c x) : ¬ East c x := ((watch_iff h.pos).mp h).1

theorem Watch.strip (h : Watch c x) : Strip c x := by
  refine ⟨.of_le ?_, .of_le ?_⟩
  · zprice +sign [start_exact c,h.low,h.pos,clock_ranks c]
  · zprice +sign [h.price,brim_exact c,brim_pos c,clock_ranks c]

theorem range_risk (c x) : 0.098 * coreFee c ≤ risk c x ∧ risk c x ≤ 0.69 * coreFee c := by
  unfold risk; split <;> price [clock_ranks c]

/-! ## Overlap with earning regions -/

theorem east_far (h : East c x) (p : 0 < x) :
    mon (0.273*c.ω) ≤ x ∧ 2 * c.emit.width ≤ x := by
  have w : ExactPrice (c.ω*0.272) c.emit.width := c.emit.width_exact
  unfold East at h
  constructor
  · zprice +sign [RoadRates.exact_price p.ne',p,h,cheap c]
  · zprice +sign [RoadRates.exact_price p.ne',p,h,cheap c,w]

theorem west_price (h : ¬ East c x) (p : 0 < x) : Price (early c) x :=
  (RoadRates.exact_price p.ne').price.mono (le_of_not_gt h)

theorem west_box (v : c.Valid) {u : Posn} (p : 0 < u 2) (h : ¬ East c (u 2)) :
    u ∈ c.box := by
  refine ⟨⟨Fuzzy.of_le ?_,Fuzzy.of_le ?_⟩,(west_price h p).mono (by price [cheap c])⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (c.emit.floor_pos v _).le).trans p.le
  · zprice +sign [west_price h p,c.L_pos,c.L_exact,clock_ranks c]

theorem Calm.price (h : Calm c x) (p : 0 < x) : Price (late c) x :=
  (RoadRates.exact_price p.ne').price.mono h

theorem Here.loud (h : Here c x) : ¬ Calm c x := by
  intro q
  have l := Fuzzy.low (.of_le h.lo) (mul_nonneg (by norm_num) (noon_pos c).le)
    (show Low (c.ω*0.275) _ by zprice [])
  exact l ((q.price h.watch.pos).high (by price [cheap c]))

theorem Calm.quiet {f : Gateway} (h : Calm f.c x) (p : 0 < x) : f.road.Quiet x := by
  suffices x + mon f.c.outletRate ≤ noon f.c from .inl (le_sub_iff_add_le.mpr this)
  have z : Price (late f.c) (x + mon f.c.outletRate) := by zprice [h.price p,cheap f.c]
  zprice +sign [z,cheap f.c]

/-! ## Width economics for wave envelopes -/

namespace Clock

variable (h : Clock c)
include h

theorem annFee_le : c.annFee ≤ g c := by
  have p : ExactPrice c.annFee c.b.a := RoadRates.exact_price h.yard.a.pos.ne'
  zprice [p,h.yard.a.inv]

omit h [Request] [Design] [Forecast] in
private theorem max_price {p} {x y : K} (a : Price p x) (b : Price p y) : Price p (max x y) := by
  rcases max_choice x y with h|h <;> rw [h] <;> assumption

theorem y_width (wx : Watch c x) : c.yWidth (noon c) x ≤ range c x := by
  let m := max c.dSlope (noon c - x).sqrt
  have p : ExactPrice (c.turnPrice (noon c) x) m :=
    RoadRates.exact_price ((mon_pos _).trans_le (le_max_left ..)).ne'
  unfold range; split

  · rename_i e
    have u : Price (plait c) (noon c - x) := Price.sub_symm e
    have t : Price c.dWidth m := max_price (Price.mon _) (u.sqrt.mono (by price [cheap c]))
    zprice [p,t,cheap c,h.annFee_le]

  · have u : Price (early c) (noon c - x) := by zprice [cheap c,wx.price]
    have t : Price 0 m := max_price ((Price.mon _).mono (by price [cheap c]))
      (u.sqrt.mono (by price [cheap c]))
    zprice [p,t,cheap c,h.annFee_le]

theorem normal_width (x) : c.normalWidth (noon c) .regular x ≤ radial c := by
  unfold Chance.normalWidth
  split
  · change c.hiWidth ≤ _; price [h.annFee_le,cheap c]
  · price [h.annFee_le,cheap c]

theorem radial_width (wx : Watch c x) (y) :
    (c.width (noon c) .regular x y).radial ≤ radial c := by
  have p := wx.pos.trans_le (le_max_left x (c.emitFloor y))
  have t := (Fuzzy.of_le (le_max_left x (c.emitFloor y))).low wx.pos.le wx.low
  have s : c.zeta ≤ c.ω / 10 := by ezprice [c.y.pos]
  exact max_le (h.normal_width _) (by zprice [t,c.price_floorPrice p.ne',cheap c,s])

theorem wave_width {z q} (hz : Place c z) (hq : Pair c z q) :
    q.1 ∈ (c.width (noon c) .regular (z.1 2) (z.1 3)).cart z.1 :=
  have k : 2*c.η ≤ range c (z.1 2) :=
    le_trans (show _ ≤ crest c by price [cheap c]) (crest_le_range ..)
  ⟨(hq.wide.apply 0).mono k,(hq.wide.apply 1).mono k,
    hq.depth.mono (h.radial_width hz.watch _),
    (hq.wide.apply 3).mono (h.y_width hz.watch)⟩

end Clock

/-! ## Fan widths -/

/-- Fan width. -/
abbrev driftFee (c : Chance) (x : K) := RoadRates.price x + 6*c.db

namespace Strip
variable (h : Strip c x)
include h

theorem east_fee (e : East c x) :
    8*c.db ≤ driftFee c x ∧ driftFee c x ≤ c.ω := by
  price [h.cost,show RoadRates.price x < _ from e,clock_ranks c]

end Strip

/-! ## Cartesian discs -/

abbrev depth (c : Chance) := c.b.level

def belt (c : Chance) := {X | Strip c (depth c X)}
def ribbon (c : Chance) := {z : Pt | z.1 ∈ belt c ∧ ExactPrice 0 z.2}
def roll (c : Chance) := {z : Pt | z.1 ∈ belt c ∧ z.2 ≠ 0}

namespace Clock

open Yard
variable (h : Clock c)
include h

variable {X Y u : Posn} {z q : Pt}

theorem depth_turn (a : Sky) (X) : depth c (a.turn.pos X) = depth c X := by
  rw [J.Eye.turn_pos,depth,Ann.level,h.yard.pitch_time,h.yard.pitch_rot]
  rfl

theorem turn_belt (a : Sky) (X) : a.turn.pos X ∈ belt c ↔ X ∈ belt c :=
  show Strip .. ↔ Strip .. from by rw [h.depth_turn]

theorem turf (hx : X ∈ belt c) : X ∈ turf c.b (g c) :=
  h.yard.turf_of_level (Strip.wide hx)

theorem sky_band (hu : Strip c (u 2)) : u ∈ Yard.site c.b (g c) :=
  h.yard.site_of_depth hu.wide

theorem depth_view (hz : Place c z) : depth c (view c z).1 = z.1 2 :=
  h.yard.level_at (h.site hz.watch)

theorem ribbon_place (hz : Place c z) : view c z ∈ ribbon c :=
  ⟨show Strip c _ from (h.depth_view hz).symm ▸ hz.watch.strip,hz.band⟩

theorem as_place (w : Watch c (depth c X)) {p} (ep : ExactPrice 0 p) :
    ∃ z, Place c z ∧ view c z = (X,p) :=
  let ⟨u,hu,e⟩ := h.yard.onto_site (h.turf w.strip)
  have d : depth c X = u 2 := e ▸ h.yard.level_at hu
  ⟨(u,p),⟨show Watch c (u 2) from d ▸ w,ep⟩,Prod.ext e rfl⟩

theorem step {r} (hx : X ∈ belt c) (hr : RoadRates.price (depth c X) + 2*g c ≤ r)
    (hy : Y ∈ disc r X) : Step (depth c X) (depth c Y) :=
  ⟨(Strip.pos hx).ne',(h.yard.level_high hy).mono (by linarith only [hr])⟩

theorem step_baud (hx : X ∈ belt c) (hy : Y ∈ disc (baud c) X) :
    Step (depth c X) (depth c Y) :=
  h.step hx (by price [Strip.cost hx,clock_ranks c]) hy

theorem step_east (hx : X ∈ belt c) (hy : Y ∈ disc (driftFee c (depth c X)) X) :
    Step (depth c X) (depth c Y) :=
  h.step hx (by price [clock_ranks c]) hy

theorem disc_belt (hx : X ∈ belt c) : disc (baud c) X ⊆ belt c :=
  fun _ hy => (h.step_baud hx hy).strip hx

theorem wide_belt : WideZ (belt c) :=
  ⟨_,fun _ hx => h.disc_belt hx⟩

theorem disc_ribbon (hz : z ∈ ribbon c) : disc (baud c) z ⊆ ribbon c :=
  fun _ k => ⟨h.disc_belt hz.1 (high_prod_iff.mp k).1,
    J.Eye.exact_disc hz.2 ((high_prod_iff.mp k).2.mono (by price [clock_ranks c]))⟩

theorem wide_ribbon : WideZ (ribbon c) :=
  ⟨_,fun _ hz => h.disc_ribbon hz⟩

theorem step_baud' (hz : z ∈ ribbon c) (hq : q ∈ disc (baud c) z) :
    Step (depth c z.1) (depth c q.1) :=
  h.step_baud hz.1 (high_prod_iff.mp hq).1

theorem step_east' (hz : z ∈ ribbon c) (hq : q ∈ disc (driftFee c (depth c z.1)) z) :
    Step (depth c z.1) (depth c q.1) :=
  h.step_east hz.1 (high_prod_iff.mp hq).1

theorem disc_fan (hz : z ∈ ribbon c) : disc (driftFee c (depth c z.1)) z ⊆ ribbon c :=
  fun _ k => ⟨(h.step_east' hz k).strip hz.1,
    J.Eye.exact_disc hz.2 ((high_prod_iff.mp k).2.mono
      (by price [Strip.cost hz.1,clock_ranks c]))⟩

end Clock

theorem roll_ribbon : ribbon c ⊆ roll c := fun _ h => ⟨h.1,h.2.ne_zero⟩

/-! ## Radial profiles -/

/-- A depth cutoff budgeted at each nonzero depth's own scale. -/
structure Profile (f : K → K) : Prop where
  lifts : Lifts f
  price (x : K) : Price 0 (f x)
  hol {x : K} : x ≠ 0 → Hol f (disc (RoadRates.price x) x)

namespace Profile
omit [Request] [Design] [Forecast]

variable {a b x : K}

theorem switch_zero (h : a < b) (l : x ≤ a) : Frame.switch a b x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) (sub_nonneg.mpr h.le))

theorem switch_one (h : a < b) (l : b ≤ x) : Frame.switch a b x = 1 :=
  K.smoothTransition.one_of_one_le (by
    rw [le_div_iff₀ (sub_pos.mpr h),one_mul,sub_le_sub_iff_right]
    exact l)

theorem switch [ElemTheory] {r} (h : a < b)
    (ha : Price r a) (hb : Price r b) (l : Low r (b-a)) : Profile (Frame.switch a b) := by
  have u := Frame.switch_uniform l
  refine ⟨u.lifts,fun _ => Price.smoothTransition _, ?_⟩
  intro x hx
  rcases le_or_gt r (RoadRates.price x) with hr|hr
  · exact (u.hol x).mono (disc_anti hr)
  have p := RoadRates.exact_price hx
  rcases lt_or_gt_of_ne hx with s|s
  · refine (Hol.const 0).congr fun y hy => (switch_zero h ?_).symm
    zprice +sign [hy,s,p,ha,hr]
  · refine (Hol.const 1).congr fun y hy => (switch_one h ?_).symm
    zprice +sign [hy,s,p,hb,hr]

end Profile

variable (c)

/-- Turn on the meridian/glider divider from its outboard zero. -/
def dawn := Frame.switch (mon (late c)) (2*mon (late c))

theorem dawn_step : mon (late c) < 2*mon (late c) := by linarith only [mon_pos (late c)]

theorem dawn_profile [ElemTheory] : Profile (dawn c) :=
  Profile.switch (dawn_step c) (Price.mon _) (by zprice [])
    (by rw [two_mul,add_sub_cancel_right]; zprice [])

/-- Load the approximation of the old generator. -/
def don := Frame.switch (2*brim c) (3*brim c)

/-- Reattach to the old plate. -/
def spliceTail := Frame.switch (4*brim c) (5*brim c)

theorem don_step : 2*brim c < 3*brim c := by linarith only [brim_pos c]
theorem splice_step : 4*brim c < 5*brim c := by linarith only [brim_pos c]

theorem don_profile [ElemTheory] : Profile (don c) := by
  apply Profile.switch (r := rear c) (don_step c) _ _ _
  · zprice [brim_exact c]
  · zprice [brim_exact c]
  · rw [show 3*brim c - _ = brim c by ring]; exact (brim_exact c).low

theorem splice_profile [ElemTheory] : Profile (spliceTail c) := by
  apply Profile.switch (r := rear c) (splice_step c) _ _ _
  · zprice [brim_exact c]
  · zprice [brim_exact c]
  · rw [show 5*brim c - _ = brim c by ring]; exact (brim_exact c).low

variable {c}

theorem dawn_zero (d : Dark c x) (ne : x ≠ 0) : dawn c x = 0 :=
  Profile.switch_zero (dawn_step c) (by
    unfold Dark at d; zprice +sign [d,RoadRates.exact_price ne])

theorem dawn_one (p : 0 < x) (h : ¬ Calm c x) : dawn c x = 1 :=
  Profile.switch_one (dawn_step c) (by
    unfold Calm at h; zprice +sign [p,h,RoadRates.exact_price p.ne'])

theorem west_lt (p : 0 < x) (h : ¬ East c x) : x < brim c := by
  zprice +sign [west_price h p,brim_exact c,brim_pos c,clock_ranks c]

theorem loads_don (h : don c x ≠ 0) : 2*brim c < x :=
  lt_of_not_ge (fun l => h (Profile.switch_zero (don_step c) l))

theorem loads_splice (h : spliceTail c x ≠ 0) : 4*brim c < x :=
  lt_of_not_ge (fun l => h (Profile.switch_zero (splice_step c) l))

theorem don_of_splice (h : spliceTail c x ≠ 0) : don c x = 1 :=
  Profile.switch_one (don_step c) (by linarith only [loads_splice h,brim_pos c])

theorem Tail.splice (h : Tail c x) : spliceTail c x = 1 := by
  apply Profile.switch_one (splice_step c)
  have p := (Fuzzy.pos h (mul_pos (by norm_num) (brim_pos c)))
  have t := Fuzzy.coeff h p.le (show (1 : ℝ) < 6/5 by norm_num)
  rw [map_div₀,map_ofNat,map_ofNat] at t
  linarith only [t]

theorem don_west (p : 0 < x) (h : ¬ East c x) : don c x = 0 :=
  Profile.switch_zero (don_step c) (by linarith only [west_lt p h,brim_pos c])

theorem splice_west (p : 0 < x) (h : ¬ East c x) : spliceTail c x = 0 :=
  Profile.switch_zero (splice_step c) (by linarith only [west_lt p h,brim_pos c])

namespace Profile

variable {f : K → K} (u : Profile f)
include u

theorem room {z} (hz : Place c z) :
    Hol (fun q => f (q.1 2)) (Sun.room c z) := by
  intro a ha m
  apply u.hol hz.watch.pos.ne' (ha.fst.apply 2)
  intro t ht
  exact (Pair.depth (m ht)).mono
    (by zprice [hz.watch.low,RoadRates.exact_price hz.watch.pos.ne',cheap c])

end Profile

namespace Clock
variable (h : Clock c) {X : Posn}
include h

theorem depth_hol (hx : X ∈ belt c) : Hol (depth c) (disc (g c) X) := by
  have p := h.yard.pitch_reg.hol _ (h.yard.tube (h.turf hx))
  exact (Hol.const _).mul (p.sub (.const _))

theorem depth_lifts : Lifts (depth c) :=
  (LiftsOn.const _).mul (h.yard.pitch_lifts.sub (.const _))

variable {f : K → K} (u : Profile f)
include u

theorem profile_east {z} (hz : z ∈ ribbon c) :
    Hol (fun q => f (depth c q.1)) (disc (driftFee c (depth c z.1)) z) :=
  fun _ ha m => u.hol (Strip.pos hz.1).ne'
    (h.depth_hol hz.1 ha.fst (fun _ t => ((high_prod_iff.mp (m t)).1).mono
      (by price [Strip.cost hz.1,clock_ranks c])))
    (fun _ t => (h.step_east' hz (m t)).diff)

theorem profile_baud {z} (hz : z ∈ ribbon c) :
    Hol (fun q => f (depth c q.1)) (disc (baud c) z) :=
  (h.profile_east u hz).mono (disc_anti (by price [Strip.cost hz.1,clock_ranks c]))

end Clock

/-! ## Abstract split interface

We separate spectral and Newton work here. The scalar fields depend
on parameters; the Newton iteration need not understand the scale
of oscillation in those parameters. Widths, support, symmetries
and homogeneous zooms in this interface are on the momentum band.

`τ` below consists of a passive stamp angle and Sky (time, axial,
passive). Yaw (time and axial) is relevant to symmetry of our plate
and spectrum. But we put the condition separately from the packet
spaces used for calculation: ordinary Cartesian components and
derivatives can then be taken freely.
-/

abbrev Param := K × Sky
abbrev Film := Param → Pt → K

def act (a : Sky) (τ : Param) : Param := (τ.1,still a + τ.2)

/-- Lift a scalar depth profile. -/
def paper (c : Chance) (f : K → K) : Film := fun _ z => f (depth c z.1)

def pilotFilm (c : Chance) : Film := fun _ => pilot c.b.gCart

variable (c)

/-- Mixed coordinate mismatch. -/
def miss (e s h : Film) : Film := fun τ z =>
  h τ (Plate.src (s τ) z) + Plate.dt (s τ) z - e τ (Plate.dst (s τ) z)

def stir (s : Film) : Film :=
  fun τ => Plate.drift (pilot c.b.gCart) (s τ)

/-- Shape carrying scalar symmetry and conicity. -/
structure Pose (f : Film) : Prop where
  conic (τ) {z} : z ∈ ribbon c → ∀ {a}, 0 < a → ExactPrice 0 a →
    f τ (Plate.zoom a z) = a * f τ z
  yaw (τ) {z} : z ∈ ribbon c → ∀ a, f (act a τ) z = f τ (J.Eye.yaw a z)

/-- Standard price tested over the whole domain. -/
def Paid (t : ℝ) (f : Film) := ∀ τ, ∀ z ∈ ribbon c, Price t (f τ z)

/-- Price with extra bonus in station and quiet (outside East). -/
def Bid (t : ℝ) (f : Film) :=
  ∀ τ, ∀ z ∈ ribbon c, Price (risk c (depth c z.1) + t) (f τ z)

def TipZero (f : Film) := ∀ τ, ∀ z ∈ ribbon c, Tail c (depth c z.1) → f τ z = 0
def DarkZero (f : Film) := ∀ τ, ∀ z ∈ ribbon c, Dark c (depth c z.1) → f τ z = 0

/-- Nothing left on the full cone aperture. -/
def Off (f : Film) :=
  ∀ τ, ∀ z ∈ ribbon c, stop z.1 z.2 = 1 → f τ z = 0

/-- Packet bookkeeping. Units arbitrary. -/
structure Box where
  has : ℕ → Film → Prop
  retains : Film → Prop

abbrev quota := c.m.v 241.2

structure Basket (b : Box) : Prop where
  hol {n f} : n ≤ quota c → b.has n f → ∀ τ, ∀ z ∈ ribbon c, Hol (f τ) (disc (baud c) z)
  const (x : K) : b.has 0 (fun _ _ => x)
  add {n f g} : n ≤ quota c → b.has n f → b.has n g → b.has n (f+g)
  mono {n m f} : n ≤ m → m ≤ quota c → b.has n f → b.has m f
  mul {n m f g} : n+m ≤ quota c → b.has n f → b.has m g → b.has (n+m) (f*g)

  dif {n f} : n ≤ quota c → b.has n f → ∀ v, b.has n (fun τ z => difZ (f τ) z v)
  congr {n f g} : n ≤ quota c → b.has n f → (∀ τ, ∀ z ∈ ribbon c, f τ z = g τ z) → b.has n g
  paper : b.has 0 (Sun.paper c (spliceTail c))
  pilot : b.has 0 (pilotFilm c)
  keeps_zero : b.retains 0
  keeps_add {f g} : b.retains f → b.retains g → b.retains (f+g)

/-- State at the specified price and cost. -/
structure Asset (b : Box) (n : ℕ) (t : ℝ) (f : Film) : Prop where
  has : b.has n f
  pose : Pose c f
  bid : Bid c t f

/-- One stroke. -/
def Divide (b : Box) :=
  ∀ ⦃n t f⦄, n ≤ quota c → Asset c b n t f → TipZero c f →
    ∃ g o s, Asset c b n t g ∧ Asset c b n t o ∧ Asset c b n t s ∧
      TipZero c g ∧ TipZero c o ∧ TipZero c s ∧
      b.retains g ∧ Off c o ∧ DarkZero c s ∧
      Bid c (t + raise c) (f - (g + o + stir c s))

/-- Final earning floor. -/
abbrev payday := c.f * c.m.v 241.10

/-- Newton pair of solutions. Both target the given energy (pilot plus e).

* The first is reference-only (keep the generator s unchanged).
  Its deviation from pilot is h; in applications it should reproduce
  the old graph on overlap, to needed accuracy.
* In the second we only take a `spliceTail`-fraction of h. The
  additional correction decomposes into a keeper g and an off-cone o;
  the generator correction is d.
-/
def Solved (b : Box) (e s : Film) :=
  ∃ h g o d,
    Asset c b (quota c) 0 h ∧ Asset c b (quota c) 0 g ∧
    Asset c b (quota c) 0 o ∧ Asset c b (quota c) 0 d ∧
    TipZero c g ∧ TipZero c o ∧ TipZero c d ∧ b.retains g ∧ Off c o ∧ DarkZero c d ∧
    Paid c (payday c) (miss (pilotFilm c+e) s (pilotFilm c+h)) ∧
    Paid c (payday c) (miss (pilotFilm c+e) (s+d)
      (pilotFilm c + paper c (spliceTail c) * h + g + o))

abbrev seedBonus := 0.0009 * coreFee c

/-- Abstract Hamilton–Jacobi iteration after one-step division. -/
class Newton : Prop where
  solve [Zoom]
      {c : Chance} (hc : Clock c) {b : Box} (hb : Basket c b) (split : Divide c b) {e s}
      (ve : Asset c b 1 (seedBonus c) e) (vs : Asset c b 1 (seedBonus c) s) : Solved c b e s

/-! ## Helpers for the iteration and its application -/

open J.Eye

variable {c} {z : Pt}

theorem ribbon_zoom (hz : z ∈ ribbon c) {a} (ha : ExactPrice 0 a) :
    Plate.zoom a z ∈ ribbon c :=
  ⟨hz.1,show ExactPrice 0 (a • z.2) by zprice [ha,hz.2]⟩

namespace Pose

variable {f g : Film}

theorem zero : Pose c 0 := ⟨by intros; exact (mul_zero _).symm,by intros; rfl⟩

theorem add (u : Pose c f) (v : Pose c g) : Pose c (f + g) where
  conic τ _ hz _ ha e := by simp only [Pi.add_apply,u.conic τ hz ha e,v.conic τ hz ha e,mul_add]
  yaw τ _ hz a := by simp only [Pi.add_apply,u.yaw τ hz,v.yaw τ hz]

theorem sub (u : Pose c f) (v : Pose c g) : Pose c (f - g) where
  conic τ _ hz _ ha e := by simp only [Pi.sub_apply,u.conic τ hz ha e,v.conic τ hz ha e,mul_sub]
  yaw τ _ hz a := by simp only [Pi.sub_apply,u.yaw τ hz,v.yaw τ hz]

theorem paper_mul (u : Pose c f) (h : Clock c) (m : K → K) : Pose c (paper c m * f) where
  conic τ _ hz _ ha e := by
    simp only [Pi.mul_apply,u.conic τ hz ha e,paper]
    exact mul_left_comm ..
  yaw τ _ hz a := by
    simp only [Pi.mul_apply,u.yaw τ hz,paper]
    rw [yaw_eq,h.depth_turn]

end Pose

namespace Clock

variable (h : Clock c)
include h

theorem ribbon_yaw (hz : z ∈ ribbon c) (a) : J.Eye.yaw a z ∈ ribbon c := by
  rw [yaw_eq]
  refine ⟨(h.turn_belt _ _).mpr hz.1, ?_⟩
  have ep := dot_exact hz.2
  rw [← swing_dot a] at ep
  have ne : swing a z.2 ≠ 0 := mt (fun e => by rw [e,dotProduct_zero]) ep.ne_zero
  obtain ⟨s,e⟩ := exists_exact ne
  have t : s = 0 := by zprice [dot_exact e,ep]
  exact t ▸ e

variable [ArcTheory] [Silo.Warden.LowTheory]

theorem well {X} (hx : X ∈ belt c) : Well c.b.gCart X (baud c) :=
  h.yard.world (h.turf hx) (by price [clock_ranks c])

theorem pilot_paid : Paid c 0 (pilotFilm c) :=
  fun _ _ hz => (Shell.exact_energy (h.well hz.1).base hz.2).price

theorem pilot_pose : Pose c (pilotFilm c) where
  conic _ _ hz _ ha _ := Shell.energy_smul (h.well hz.1).base ha.le _
  yaw _ _ hz a := by
    rw [yaw_eq]
    exact (turn_root (turn_gCart h.yard.regular.toRegular (h.yard.tube (h.turf hz.1)) a) _).symm

end Clock

namespace Bid

variable {t r : ℝ} {f g : Film}

theorem paid (u : Bid c t f) : Paid c (0.098 * coreFee c + t) f :=
  fun τ _ hz => (u τ _ hz).mono (add_le_add_left (range_risk _ _).1 _)

theorem zero : Bid c t 0 := fun _ _ _ => Price.zero

theorem add (u : Bid c t f) (v : Bid c t g) : Bid c t (f+g) :=
  fun τ _ hz => (u τ _ hz).add (v τ _ hz)

theorem sub (u : Bid c t f) (v : Bid c t g) : Bid c t (f-g) :=
  fun τ _ hz => (u τ _ hz).sub (v τ _ hz)

theorem mono (u : Bid c t f) (h : r ≤ t) : Bid c r f :=
  fun τ _ hz => (u τ _ hz).mono (by linarith only [h])

theorem paper_mul (u : Bid c t f) {m} (p : Profile m) : Bid c t (paper c m * f) :=
  fun τ z hz => ((p.price (depth c z.1)).mul (u τ _ hz)).mono (by linarith only)

theorem move (u : Bid c t f) (h : Clock c) (hz : z ∈ ribbon c)
    (τ) {v} (hv : v ∈ disc (baud c) z) :
    Price (risk c (depth c z.1) + t) (f τ v) := by
  rw [←(h.step_baud' hz hv).risk_eq]
  exact u τ _ (h.disc_ribbon hz hv)

end Bid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
