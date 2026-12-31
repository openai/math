module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsForeshore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album

/-!
# A blended scalloped roof

Geometry to the edge of the G bands. The charge for the distance
to the nearest sector, its roof view, transmission and cutoffs.
ADS `dann`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Shore

open ZoomCalc

open T.Glide DSL Signals Set

variable [Zoom]

namespace Canopy

/-- G lattice geometry. -/
structure Tent (p : Pattern) (g : Comb) : Prop extends g.Good p 827 where
  valid : p.Valid
  mesh : g.v ≤ 0.15625*p.ℓ

def charge (p : Pattern) (y : K) := blend p y * bend p.b y

namespace Tent

variable {p : Pattern} {g : Comb} (t : Tent p g)
include t

/-! ## Blend across the aperture -/

theorem step : p.d.edge p.b 847 < p.d.edge p.b 838 := by
  unfold Dial.edge
  kshore [t.valid.Δ_pos]

omit t in
theorem blend_range (p : Pattern) (y) : blend p y ∈ Icc 0 1 := by
  unfold blend
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact fall_range ..

theorem blend_turn (y) {v} (h : Turn v) :
    blend p (y+p.b.a*v) = blend p y := by
  unfold blend
  rw [t.posts.turn _ h]

theorem blend_ap {y} (h : blend p y ≠ 0) : p.d.Ap p.b 835 y := by
  rw [t.posts.ap]
  unfold blend at h
  split at h
  · exact .inl ‹_›
  · right; intro r hr
    have b := fall_support t.step (lt_of_le_of_ne (fall_range ..).1 (Ne.symm h))
    unfold Dial.edge at *
    have u : 0 < K.real r := map_zero K.real ▸ K.real_strictMono hr
    kshore [b,u*t.valid.Δ_pos]

theorem blend_on {y} (h : p.d.Ap p.b 855 y) : blend p y = 1 := by
  rw [t.posts.ap] at h
  unfold blend; split
  · rfl
  · rename_i n
    have b := h.resolve_left n 1 one_pos
    apply fall_one t.step
    unfold Dial.edge at *
    kshore [b,t.valid.Δ_pos]

theorem blend_blind [ElemTheory] : Blind p.room (blend p) := by
  unfold blend
  by_cases o : p.b.orient = 1
  · simp only [ite_eq_left o]
    exact .one
  simp only [ite_eq_right o]
  have hp := t.valid
  have low := (Cove.pos_low hp.regular.a).mul (Cove.pos_low hp.regular.door)
  have lap := lap_zero (hp.Δ.price.high
    (by linarith only [hp.cost_pos,hp.buffer_ge,hp.buffer_room])) low
  have rewrite (x) : fall (p.d.edge p.b 847) (p.d.edge p.b 838) (apGap p.b x) =
      slot (p.d.edge p.b 847) (p.d.edge p.b 838) (apGap p.b x) := by
    obtain ⟨_,_,k⟩ := t.posts.nearest x
    have a : -apGap p.b x ≤ p.d.edge p.b 847 := by
      unfold Dial.edge
      kshore [lap,k,hp.regular.a.pos * hp.regular.door.pos]
    rw [slot,fall_one t.step a,mul_one]
  simp only [rewrite]
  refine ⟨post_slot t.step ?_ ?_ t.posts.nearest t.posts.near t.posts.lifts, fun _ => slot_range ..⟩
  · apply low_guard hp.Δ.low
    unfold Dial.edge
    kshore [hp.Δ_pos]
  · unfold Dial.edge; kshore [hp.Δ_pos]

variable [Locate]

theorem charge_turn (y) {v} (h : Turn v) :
    charge p (y+p.b.a*v) = charge p y := by
  rw [charge,t.blend_turn y h,t.valid.bends.turn _ h]; rfl

theorem charge_range (y) : charge p y ∈ Icc 0 0.501 := by
  unfold charge
  by_cases h : blend p y = 0
  · rw [h,zero_mul]; constructor <;> norm_num
  kshore [blend_range p y * t.valid.bend_range (t.blend_ap h) (by norm_num)]

theorem charge_blind [ElemTheory] : Blind p.room (charge p) := by
  have a := t.blend_blind
  have b := t.valid.bends.rate.toAdapted.mono t.valid.bend_cost.le
  exact ⟨⟨a.lifts.mul b.lifts,fun x => (a.hol x).mul (b.hol x trivial)⟩,
    fun y => by kshore [t.charge_range y]⟩

/-! ## Nick: the depth charged -/

omit [Locate] in
theorem gap {y} (h : p.d.Ap p.b 835 y) :
    g.gap y ∈ Icc 0 (0.08*p.ℓ) := by
  have q := t.inside (t.inner (h.mono t.valid.Δ_pos.le (by norm_num)))
  exact ⟨t.nonneg _,by kshore [q,t.mesh,t.valid.ℓ_pos]⟩

omit [Locate] in
theorem sq {y} (h : p.d.Ap p.b 835 y) :
    g.gap y ^ 2 ∈ Icc 0 (0.0064*p.diam) := by
  kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [t.gap h * t.gap h]

omit [Locate] in
theorem rectangular {y} (h : ¬p.d.Ap p.b 835 y) : nick p g y = 0 := by
  have z : blend p y = 0 := by_contra fun k => h (t.blend_ap k)
  rw [nick,z,zero_mul,zero_mul]

theorem range (y) : nick p g y ∈ Icc 0 (0.004*p.diam) := by
  by_cases h : p.d.Ap p.b 835 y
  · change charge p y * g.gap y ^ 2 ∈ _
    kshore (units := [t.valid.diam_pos]) [t.charge_range y * t.sq h]
  kshore [t.rectangular h,t.valid.diam_pos]

theorem nick_turn (y) {v} (h : Turn v) :
    nick p g (y+p.b.a*v) = nick p g y := by
  rw [nick,nick,t.blend_turn y h,t.valid.bends.turn _ h,t.turn _ h]

variable [ElemTheory] [ArcTheory]

theorem lip_charge {y z} (d : Price p.fee (z-y)) :
    LapEq 1 (charge p z) (charge p y) :=
  .of_high (t.charge_blind.high_diff (d.high t.valid.room_fee)) ExactPrice.one.low

theorem nudge (y z) :
    Lap p.diam (nick p g z) (nick p g y + 10*p.ℓ*|z-y|) := by
  by_cases h : p.d.Ap p.b 835 z
  swap
  · kshore (units := [t.valid.ℓ_pos]) [t.rectangular h,(t.range y).1]
  by_cases u : |z-y| ≤ p.ℓ
  swap
  · kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [t.range z,t.range y,u]
  have d := t.valid.allowanceℓ (x:=y-z) (by kshore [u])
  have k := t.valid.ap_nudge h d
  have m : (g.gap z)^2 - (g.gap y)^2 ≤ p.ℓ*|z-y| := by
    have add : g.gap z + g.gap y ∈ Icc 0 p.ℓ := by kshore [t.gap h,t.gap k]
    kshore (units := [t.valid.ℓ_pos]) [abs_le.mp (t.lip z y) * add]
  change Lap _ (charge p z * _) (charge p y * g.gap y ^ 2 + _)
  kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [m * (t.charge_range y).1,
    abs_nonneg (z-y) * (t.charge_range y).2,
    t.lip_charge d * (g.gap z ^ 2), t.sq h]

theorem roof : Roof p g where
  nick_range := t.range
  rectangular := t.rectangular
  mono e h := by
    unfold Under at *
    kshore (units := [t.valid.diam_pos]) [e,h]
  nudge {y _ z _ _} h d := by
    unfold Under at *
    kshore [h,d,t.nudge y z]
  turn _ _ _ _ h := by unfold Under; rw [t.nick_turn _ h]

/-! ## The movement -/

omit t [Locate] [ElemTheory] [ArcTheory] in
private theorem interpolate {d x y a b c : K} (h : c ∈ Icc 0 1)
    (u : Lap d x y) (v : Lap d (x+a) (y+b)) :
    Lap d (x+c*a) (y+c*b) := by
  have i : 0 ≤ 1-c := sub_nonneg.mpr h.2
  have k : 0 ≤ c := h.1
  rcases le_total 0 d with e | e
  · kshore [u * i,v*k,h * e]
  · kshore [u * i,v*k,h * e]

omit [ElemTheory] in
theorem apex {H x y z} (a : p.Spot H x y z) (hz : g.Tooth z) :
    Lap p.diam (x + nick p g y) (H*p.diam) := by
  have d : |g.gap y| ≤ |y-z| := (abs_of_nonneg (t.nonneg y)).trans_le (t.le _ hz)
  have k := interpolate (a:=p.dent y (g.gap y)) (b:=0) (blend_range p y) (a.cap t.valid)
    (by rw [add_zero]; exact a.bound t.valid d)
  rw [mul_zero,add_zero] at k
  rw [nick,mul_assoc]
  exact k

theorem carry {H x y z u v} (r : p.Ride H 0 x y u v z) (hz : g.Tooth z) :
    Lap p.diam (u + nick p g v) (x + nick p g y) := by
  have hp := t.valid
  have d := r.descends hp (.inl rfl)
  by_cases h : p.d.Ap p.b 835 v
  swap
  · kshore [t.rectangular h,d,(t.range y).1]
  have m := r.gaps hp t.toGood hz (by intros; rw [zero_mul])
  have k := interpolate (blend_range p y) d m
  have q := hp.allowanceℓ (x:=v-y) (by kshore [r.angle,hp.ℓ_pos])
  have lap := LapEq.of_high (t.blend_blind.high_diff (q.high hp.room_fee)) ExactPrice.one.low
  have w : p.dent v (g.gap v) ∈ Icc 0 p.diam := by
    unfold Pattern.dent
    kshore (units := [hp.diam_pos]) [hp.bend_range h (by norm_num) * t.sq h]
  rw [nick,nick,mul_assoc,mul_assoc]
  change Lap _ (u + _ * p.dent _ _) (x + _ * p.dent _ _)
  kshore (units := [hp.diam_pos]) [k,lap * (p.dent v (g.gap v)),w]

end Tent

/-! ## The nickel test

Prepare the normalized nick contribution with each seat's family
of centers. Cap away from the centers of that seat, so the function
is smooth, but high enough that the minimum across all seats is
exactly the desired value.
-/

namespace Test

def gate : K → K := slot 0.2 0.3

def cap (x : K) : K := gate x * x^2 + (1-gate x) * 0.1

theorem cap_far {x} (d : 0.3 ≤ |x|) : cap x = 0.1 := by
  rw [cap,gate,slot_zero (by norm_num) d,zero_mul,sub_zero,one_mul,zero_add]

theorem cap_near {x} (d : |x| ≤ 0.2) : cap x = x^2 := by
  rw [cap,gate,slot_one (by norm_num) d,sub_self,one_mul,zero_mul,add_zero]

theorem cap_high {x} (d : 0.2 ≤ |x|) : 0.04 ≤ cap x := by
  have k : 0.04 ≤ x^2 := by kshore [d*d, sq_abs x]
  unfold cap gate
  kshore [slot_range 0.2 0.3 x * k]

theorem cap_blind [ElemTheory] : Blind 0 cap := by
  have h : Blind 0 gate := .slot (low_const (by kshore))
  unfold cap
  simp only [pow_two]
  refine ⟨⟨(h.lifts.mul (LiftsOn.id.mul .id)).add (h.inv.lifts.mul (.const _)),
    fun x => ((h.hol x).mul (Hol.id.mul .id)).add ((h.inv.hol x).mul (.const _))⟩, ?_⟩
  intro x
  rw [← sq]
  rcases le_total 0.3 |x| with d|d
  · change cap x ∈ _
    rw [cap_far d]; constructor <;> norm_num
  · have s : x^2 ∈ Icc 0 0.09 := by
      kshore [sq_nonneg x,(abs_le.mp d).1 * (abs_le.mp d).2]
    kshore [s * h.range x]

/-- Offered ticket: cost of using a seat, normalized. -/
def ticket (p : Pattern) (r : Ribbon K) (y : K) :=
  charge p y * cap (r.offset p false y)

end Test

/-- The seating of the grid. -/
structure Booth (p : Pattern) (g : Comb) {ι : Type}
    (r : ι → Ribbon K) : Prop extends Tent p g where
  layout : g.Displays p (fun _ => True) (fun _ => false) r

namespace Booth

open Test

variable [Locate] {ι : Type} {p : Pattern} {g : Comb} {r : ι → Ribbon K}
  (t : Booth p g r)
include t

omit t [Locate] in
theorem nick_eq (p : Pattern) (g : Comb) (y) : nick p g y / p.diam = charge p y * (g.gap y / p.ℓ)^2 := by
  rw [nick,charge,p.sq_ℓ,div_pow,mul_div_assoc]

theorem nickel (i y) : nick p g y / p.diam ≤ ticket p (r i) y := by
  rw [nick_eq,ticket]
  by_cases h : p.d.Ap p.b 835 y
  swap
  · have z : blend p y = 0 := by_contra fun k => h (t.blend_ap k)
    rw [charge,z,zero_mul,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (t.charge_range y).1
  rcases le_total |(r i).offset p false y| 0.2 with d|d
  · obtain ⟨z,k,e⟩ := Ribbon.posted (d.trans_lt (by norm_num))
    rw [cap_near d,e]
    have m : |g.gap y| ≤ |y-z| :=
      (abs_of_nonneg (t.nonneg y)).trans_le (t.le _ (t.layout.tooth trivial k))
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.mpr m) (sq_nonneg _)
  kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [cap_high d, t.sq h]

variable [Scanner]

omit [Locate] in
theorem exact_ticket (y) : ∃ i, ticket p (r i) y = nick p g y / p.diam := by
  obtain ⟨z,hz,d⟩ := t.nearest y
  obtain ⟨i,_,k⟩ := t.layout.full hz
  refine ⟨i,?_⟩
  rw [ticket,nick_eq]
  by_cases h : p.d.Ap p.b 835 y
  swap
  · have z : blend p y = 0 := by_contra fun k => h (t.blend_ap k)
    rw [charge,z,zero_mul,zero_mul,zero_mul]
  have near : |(y-z)/p.ℓ| ≤ 0.2 := by
    kshore (units := [t.valid.ℓ_pos]) [t.gap h,d]
  rw [(t.layout.ribbon trivial).offset_eq t.valid k
      (by kshore (units := [t.valid.ℓ_pos]) [near]),
    cap_near near,d,div_pow,div_pow,sq_abs]

theorem ticket_turn (i y) {v} (h : Turn v) :
    ticket p (r i) (y+p.b.a*v) = ticket p (r i) y := by
  rw [ticket,ticket,t.charge_turn y h,(t.layout.ribbon trivial).offset_turn t.valid y h]

variable [ElemTheory]

theorem ticket_blind (i) : Blind p.fee (ticket p (r i)) :=
  (t.charge_blind.mono t.valid.room_fee.le).mul
    ⟨(t.layout.ribbon trivial).uniform t.valid _ cap_blind.toUniformZ
      (fun _ h => (cap_far (h.trans' (by norm_num))).trans (cap_far (by norm_num)).symm),
     fun _ => cap_blind.range _⟩

variable [ArcTheory]

/-! ## Roof cutoff by a unanimous test -/

private theorem ballot_blind {a b : K} (h : Low 0 (b-a)) (i) :
    Blind p.fee (fun w : K × K => rise a b (w.2*p.ℓ⁻¹ + ticket p (r i) w.1)) := by
  refine (Blind.rise h).pre
    (((Adapted.id.snd).mul (.const _)).add (t.ticket_blind i).fst.adapted) ?_
  intro w u hu
  rw [disc_prod] at hu
  apply mem_disc.mpr
  dsimp only
  rw [add_sub_add_comm,← sub_mul,← div_eq_mul_inv]
  exact (((mem_disc.mp hu.2).div t.valid.length.low).mono (sub_self _).ge).add
    ((t.ticket_blind i).high_diff (mem_disc.mp hu.1))

theorem curtain [Fintype ι] {a b : ℝ} (h : a < b) : ∃ f, Shields p g a b f := by
  obtain ⟨l,ha,hl⟩ := exists_between h
  have step := K.real_strictMono hl
  let f := rise (K.real l) (K.real b)
  let m (w : K × K) := 1 - ∏ i, f (w.2*p.ℓ⁻¹ + ticket p (r i) w.1)
  have low : Low 0 (K.real b - K.real l) := low_const (by kshore [hl])
  have u : Blind p.fee m := (Blind.prod (fun i _ => t.ballot_blind low i)).inv
  refine ⟨fun y x => m (y,x*p.ℓ⁻¹), ?_, ?_, fun _ _ => u.range _, ?_, ?_, ?_⟩
  · exact u.lifts.comp (.pair (.fst .id) (.mul (.snd .id) (.const _))) (mapsTo_univ ..)
  · intro y x
    refine (u.hol (y,x*p.ℓ⁻¹)).comp
      (.pair (.fst .id) (.mul (.snd .id) (.const _))) ?_
    intro w hw
    rw [disc_prod]
    refine ⟨hw.1, mem_disc.mpr ?_⟩
    dsimp only
    rw [← sub_mul,← div_eq_mul_inv]
    exact ((mem_disc.mp hw.2).div t.valid.length.low).mono (by linarith only)
  · intro y x z hz
    dsimp only [m]
    simp only [fun i => t.ticket_turn i y hz]
  · intro y x k
    obtain ⟨i,e⟩ := t.exact_ticket y
    dsimp only [m]
    rw [Finset.prod_eq_zero (Finset.mem_univ i),sub_zero]
    apply rise_zero step
    unfold Under at k
    kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [e,k,ha]
  · intro y x k
    dsimp only [m]
    rw [Finset.prod_eq_one, sub_self]
    intro i _
    apply rise_one step
    unfold Under at k
    kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [t.nickel i y,k]

/-! ## Seat assignment arbitrarily near a roof -/

def Wins (p : Pattern) (g : Comb) (r : ι → Ribbon K) (i : ι) (d : ℝ) (y : K) : Prop :=
  ticket p (r i) y ≤ nick p g y / p.diam + K.real d

omit [Scanner] in
theorem wins_center {i y u d}
    (a : p.d.Ap p.b 855 y) (win : Wins p g r i d y) (hd : d ≤ 0.001)
    (e : LapEq p.ℓ y u) :
    ∃ z, (r i).Shows p.b false z ∧ |u-z| ≤ p.ℓ ∧
      Lap 1 (bend p.b z * ((u-z)/p.ℓ)^2) (nick p g u / p.diam + K.real d) := by
  have b := t.valid.bend_range a (by norm_num)
  rw [Wins,ticket,charge,t.blend_on a,one_mul] at win
  have h : |(r i).offset p false y| ≤ 0.2 := by
    by_contra! h
    kshore (units := [t.valid.diam_pos]) [b.1 * cap_high h.le,win,t.range y,hd]
  obtain ⟨z,hz,k⟩ := Ribbon.posted (h.trans_lt (by norm_num))
  rw [k] at h win
  have near : |(u-z)/p.ℓ| ≤ 1 := by
    kshore (units := [t.valid.ℓ_pos]) [e,h]
  refine ⟨_,hz,by kshore (units := [t.valid.ℓ_pos]) [near], ?_⟩
  rw [cap_near h] at win
  have lap := t.valid.bend_lap (t.valid.allowanceℓ (x:=y-z)
    (by kshore (units := [t.valid.ℓ_pos]) [h]))
  have sq : LapEq 1 (((y-z)/p.ℓ)^2) (((u-z)/p.ℓ)^2) := by
    kshore (units := [t.valid.ℓ_pos]) [e * ((y-z)/p.ℓ+(u-z)/p.ℓ),
      abs_le.mp near,abs_le.mp h]
  kshore (units := [t.valid.ℓ_pos,p.sq_ℓ]) [sq * bend p.b y, b, lap * ((u-z)/p.ℓ)^2,
    (abs_le.mp near).1 * (abs_le.mp near).2,sq_nonneg ((u-z)/p.ℓ), win,e,t.nudge u y]

theorem winnings [Fintype ι] [VisorTheory] {d : ℝ} (hd : 0 < d) :
    ∃ f, Shares p Finset.univ 855 (fun i => Wins p g r i d) f := by
  let m i j y := fall 0 (K.real d) (ticket p (r i) y - ticket p (r j) y)
  have c : 0 < K.real d := by kshore [hd]
  refine Shares.allocate t.valid (by norm_num) (used:=fun _ => True)
    (f:=fun i y => ∏ j, m i j y) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    refine Blind.prod (fun j _ => (Blind.fall (low_const (by kshore [hd]))).pre
      ((t.ticket_blind i).adapted.sub (t.ticket_blind j).adapted) ?_)
    intro x y h
    apply mem_disc.mpr
    dsimp only
    rw [sub_sub_sub_comm]
    exact ((t.ticket_blind i).high_diff (mem_disc.mp h)).sub
      ((t.ticket_blind j).high_diff (mem_disc.mp h))
  · intro i _ y u h
    simp only [m,fun i => t.ticket_turn i y h]
  · intro y _
    obtain ⟨i,eq⟩ := t.exact_ticket y
    exact ⟨i,trivial,Finset.prod_eq_one (fun j _ => fall_one c (by kshore [eq,t.nickel j y]))⟩
  · intro i _ y _ h
    obtain ⟨j,eq⟩ := t.exact_ticket y
    unfold Wins
    by_contra! l
    exact h (Finset.prod_eq_zero (Finset.mem_univ j) (fall_zero c (by kshore [l,eq])))

end Booth
end Canopy

/-! ## The G chord palette -/

namespace Picture.Album

variable [Camera] {p : Picture} {a : p.Album}

namespace Geometry

variable (g : a.Geometry)
include g

private theorem hp : p.toPattern.Valid := (g.tuned 0).pattern

private theorem booth : Canopy.Booth p.toPattern a.comb a.ribbon :=
  ⟨⟨g.comb,g.hp,g.spacing.2⟩,g.layout⟩

private theorem tooth {i z} (h : (a.coil i).Shows z) : a.comb.Tooth z :=
  g.layout.tooth trivial h

private theorem side (i y) : (a.coil i).ribbon.side y = 0 := by
  change (a.ribbon i).side y = _
  rw [Ribbon.side, ite_eq_right (by simp only [g.west]; rintro ⟨h,_⟩; cases h),
      ite_eq_right (by simp only [g.east]; rintro ⟨h,_⟩; cases h)]

variable [Jump] [Locate] [ArcTheory] [ElemTheory]

private theorem look (i) : a.Look i where
  range := by
    rintro _ ⟨d,h,rfl⟩
    have q := g.tuned i
    have s := q.spot h
    have l := ((Jump.coil q).glint h).launch
    change _ ∈ Icc _ (2 + 2*fuzz) at l
    rw [show p.b = (a.coil i).b from rfl,q.level (q.lit.wavy h)]
    change _ ∈ Icc (-0.2*(a.coil i).diam) (2.01*(a.coil i).diam)
    kshore (units := [q.pattern.diam_pos]) [s.lo,s.cap q.pattern,l.2,fuzz_small]
  admit := by
    rintro _ ⟨d,h,rfl⟩
    have q := g.tuned i
    have w := q.lit.wavy h
    exact (q.sight w).admit ((g.hp.ap_nudge (g.comb.ap (g.tooth (w.face.shows q)))
      ((q.spot h).near q.pattern)).mono g.hp.Δ_pos.le (by norm_num))
  canvas shine lit x := by
    have q := g.tuned i
    have w := q.lit.wavy lit
    exact (Jump.coil q).full shine w (x.trans_eq (q.level w))
  hinge {l} h := by
    have q := g.tuned i
    have s : (a.coil i).switch l = 0 := by
      rw [Coil.switch,Signals.switch,g.side,zero_mul,zero_mul,zero_div,zero_mul]
    have k := Jump.coil q
    constructor
    · intro t
      rw [q.lit.hinge (q.lit.pure h),Coil.offset,s,sub_zero]
      rfl
    · intro t ht
      change t ∈ Icc (-(half (a.coil i).toPattern)) (half (a.coil i).toPattern) at ht
      exact (k.middle h (by dsimp only; kshore [s,ht])).1
  pad := (g.tuned i).pad_steady (by
    change Low (2*p.fee) (-0.1*p.diam - -0.2*p.diam)
    exact low_guard g.hp.diam.low (by kshore [g.hp.diam_pos]))

omit [ArcTheory] [ElemTheory] in
private theorem ride {i d f} (r : (a.coil i).Run d f) :
    p.toPattern.Ride ((a.coil i).crest d.1) 0
      ((a.coil i).depth d) ((a.coil i).mer d)
      ((a.coil i).depth f) ((a.coil i).mer f) ((a.coil i).pole d) := by
  have k := r.ride (g.tuned i)
  rwa [Coil.shove_zero (g.side ..)] at k

omit [Jump] in
private theorem appears {i d y r} (w : (a.coil i).Wavy d)
    (s : Sight p.b ((a.coil i).wing.chart.pos d) y) :
    a.Under r y (p.b.level ((a.coil i).wing.chart.pos d)) ↔
    a.Under r ((a.coil i).mer d) ((a.coil i).depth d) := by
  obtain ⟨_,ht,rfl⟩ := Viewfinder.sight_turn g.hp.regular ((g.tuned i).sight w) s
  have l : p.b.level ((a.coil i).wing.chart.pos d) = _ := (g.tuned i).level w
  rw [l]
  exact g.booth.roof.turn _ _ _ ht

private theorem propels (i) : a.Propels i where
  apex lit s h := by
    have q := g.tuned i
    have w := q.lit.wavy lit
    apply (g.appears w s).mpr
    exact (g.booth.apex (q.spot lit) (g.tooth (w.face.shows q))).trans
      (by kshore (units := [g.hp.diam_pos]) [h])
  depth s := by
    have q := g.tuned i
    obtain ⟨_,_,r,rfl,rfl⟩ := q.run s
    rw [show p.b = (a.coil i).b from rfl,
      q.level (q.lit.wavy r.lit),q.level (q.lit.wavy r.lit')]
    exact ⟨(g.ride r).descends g.hp (.inl rfl), fun k => by
      kshore (units := [g.hp.ℓ_pos]) [(g.ride r).gap g.hp (.inl k)]⟩
  carry s h k v := by
    have q := g.tuned i
    obtain ⟨_,_,r,rfl,rfl⟩ := q.run s
    have w := q.lit.wavy r.lit
    exact (g.appears (q.lit.wavy r.lit') k).mpr
      ((g.booth.carry (g.ride r) (g.tooth (w.face.shows q))).trans ((g.appears w h).mp v))

/-! ## Coverage -/

omit [ArcTheory] [ElemTheory] in
private theorem cover {i} {u : Vec K} {z} {P : K → K → Prop}
    (h : (a.coil i).Shows z) (d : |u 3-z| ≤ p.ℓ)
    (k : u 2 ∈ Icc (-0.02*p.diam) (2*p.diam))
    (accept : bend p.b z ∈ Icc 0.499 0.501 →
      ∀ H, LapEq 1 (u 2 / p.diam + bend p.b z * ((u 3-z)/p.ℓ)^2) H →
      ∀ s v, v ∈ Icc 0.99 1.01 → LapEq 1 ((u 3-z)/p.ℓ) (v * (s/p.ℓ)) →
        H ∈ Icc 1e-4 2 ∧ P H s) :
    ∃ j, a.Covers i u j ∧ P ((a.coil i).crest j.1) j.2 := by
  have m : p.short z u :=
    ⟨g.hp.allowanceD (by kshore [k]),g.hp.allowanceℓ (by kshore [d])⟩
  have q := g.tuned i
  obtain ⟨j,f,pos,play⟩ := q.hit h m
  obtain ⟨v,hv,r⟩ := f.angle q
  obtain ⟨e,l⟩ := accept (f.bend_range q) _ (f.parabola q) _ _ hv r
  obtain ⟨n,c,s⟩ := f.full q e
    (show -0.1*p.diam ≤ u 2 by kshore [k])
  exact ⟨j,⟨pos,play,n,c,s⟩,l⟩

end Geometry

private abbrev Tinted (p : Picture) := Shares p.toPattern (Finset.univ (α:=Fin 65536)) 855

private def low (a : p.Album) :=
  Tinted p (Comb.Aims p.toPattern (fun _ => True) (fun _ => false) a.ribbon (-0.4) 0.09)

private def high (a : p.Album) (e : ℝ) (f : Fin 65536 → K → K) :=
  ∃ d, d < e ∧ d ≤ 0.001 ∧
    Tinted p (fun i => Canopy.Booth.Wins p.toPattern a.comb a.ribbon i d) f

namespace Geometry

variable (g : a.Geometry)
include g

private theorem tint {ok f} (h : Tinted p ok f) : Canopy.Tints p.toPattern f where
  uniform i := (h.blind i).toUniformZ
  range i := (h.blind i).range
  turn i := h.turn i
  sum k := h.sum (k.mono g.hp.Δ_pos.le (by norm_num))
  ap v := (h.support v).1

variable [Jump] [Locate]

private theorem reach_low (f : low a a.shades.low) : a.ReachesLow where
  tints := g.tint f
  cover {i y} nz q e x := by
    unfold low at f
    obtain ⟨_,_,z,hz,k⟩ := f.support nz
    change |(y-z)/p.ℓ - -0.4| ≤ _ at k
    have r : (q 3-z)/p.ℓ ∈ Icc (-0.5) (-0.3) := by
      kshore (units := [g.hp.ℓ_pos]) [e,k]
    refine g.cover (P:=fun H s => H ∈ Icc 0.01 0.85 ∧ s ≤ -0.2*p.ℓ)
      hz (by kshore (units := [g.hp.ℓ_pos]) [r]) (by kshore [x]) ?_
    intro b H t s v hv d
    have l : ((q 3-z)/p.ℓ)^2 ∈ Icc 0.09 0.25 := by kshore [r*r]
    have a : H ∈ Icc 0.01 0.85 := by
      kshore (units := [g.hp.diam_pos]) [t,x,b*l]
    refine ⟨by kshore [a], a, ?_⟩
    by_contra! u
    have pos : 0 < v := by kshore [hv.1]
    kshore (units := [g.hp.ℓ_pos]) [d,r,u*pos,hv]

variable [ElemTheory] [ArcTheory]

private theorem reach_high {e} (f : high a e (a.shades.high e)) :
    a.ReachesHigh e := by
  obtain ⟨d,lt,hd,m⟩ := f
  refine ⟨g.tint m,?_⟩
  intro i y nz r hr q eq x u
  obtain ⟨ap,w⟩ := m.support nz
  obtain ⟨z,hz,s,j⟩ := g.booth.wins_center ap w hd eq
  change Lap p.diam (q 2 + _) (K.real r*p.diam) at u
  refine g.cover (P:=fun H _ => H ∈ Icc 0.04 (K.real (r+e))) hz s
    (by kshore (units := [g.hp.diam_pos]) [x,u,hr.2,(g.booth.range (q 3)).1]) ?_
  intro b H t _ _ _ _
  have pos : 0 ≤ bend p.b z := by kshore [b.1]
  kshore (units := [g.hp.diam_pos]) [pos*sq_nonneg ((q 3-z)/p.ℓ),x,t,u,j,lt,hd,hr.2]

variable [Scanner] [VisorTheory]

private theorem album : ∃ b : p.Album, b.Valid := by
  have s (r t) : ∃ f, r < t → Canopy.Shields p.toPattern a.comb r t f := by
    by_cases u : r < t
    · obtain ⟨f,h⟩ := g.booth.curtain u
      exact ⟨f,fun _ => h⟩
    · exact ⟨0, fun k => (u k).elim⟩
  have h (e) : ∃ f, 0 < e → high a e f := by
    by_cases v : 0 < e
    · obtain ⟨d,q,j⟩ := exists_between (lt_min v (by norm_num : (0:ℝ)<0.001))
      obtain ⟨f,u⟩ := g.booth.winnings q
      exact ⟨f, fun _ => ⟨d,(lt_min_iff.mp j).1,(lt_min_iff.mp j).2.le,u⟩⟩
    · exact ⟨0, fun k => (v k).elim⟩
  choose screen ss using s
  choose hi hh using h
  obtain ⟨lo,ll⟩ : ∃ f, low a f :=
    Comb.slices g.hp g.comb g.layout (b:=0.08) (fun _ _ => Finset.mem_univ _)
      (by unfold Comb.Aligned; intros; rfl) (by norm_num) (by norm_num) (by norm_num)
      (by kshore [g.spacing,g.hp.ℓ_pos]) (by norm_num) (by norm_num)
      (low_const (by kshore))
  let b : p.Album := {a with shades := ⟨screen,lo,hi⟩}
  have v : b.Geometry :=
    ⟨g.comb,g.spacing,g.layout,g.tuned,g.fits,g.renders,g.west,g.east⟩
  exact ⟨b,v,v.booth.roof,ss _ _,v.reach_low ll,fun k => v.reach_high (hh _ k),v.look,v.propels⟩

end Geometry
end Picture.Album

omit [Zoom] in
theorem makeCanopy [Jump] [Locate] [ElemTheory] [ArcTheory] [Scanner] [VisorTheory] :
    CanopyTheory where
  album _ _ g := g.album

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.Geo.makeCanopy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
