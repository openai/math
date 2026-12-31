module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.RayShort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.GlidePocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Plane-wave launch in a pocket

First step in fitting generating functions around a tangency.
After launch on a screen of fixed pocket angle Y,
we use the pocket angle itself as time. We find affine time,
then launch depth, by short analytic inversion. Cartan then
gives a generating function.

* With seat-to-endpoint increments (x,y) and plane-wave
  tilt q, phase is T + z₀ Z + G(q,x,y), in pocket coordinates
  relative to seat. The function G, launch depth R,
  endpoint momentum P, and ray affine velocity n are
  holomorphic at the scale `cost` (a modest multiple of the
  base geometrical fee).
* With launch depth r instead of endpoint depth x,
  `X` gives x in terms of (q,r,y).
* Argument order is always ((q,x),y) or ((q,r),y).
* With varying seats and aims, all formulas also lift.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Set
open scoped Matrix

/-! ## Disc inversions -/

variable [Zoom]

abbrev pool {A : Type} [Prices A] (r : ℝ) : Set A := {x | High r x}

omit [Zoom] in
theorem pool_eq {A : Type} [Prices A] [AddCommGroup A] (r) :
    pool r = disc r (0 : A) := by ext; simp [pool, mem_disc]

section
variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {p q r : ℝ} {f : A → B} {x y : A}

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem pool_at (h : Hol f (pool r)) (hx : High r x) : HolAt f x := by
  rw [pool_eq] at h
  apply h.at_disc
  rw [← pool_eq]
  exact hx

omit [Arcs B] [Cart B] in
theorem pool_congr {g : A → B} {u} (hx : High r x) (h : HasDifZ f x y u)
    (e : ∀ z, High r z → f z = g z) : HasDifZ g x y u := by
  refine h.congr ⟨r, fun z hz => e z ?_⟩
  rw [← sub_add_cancel z x]
  exact (mem_disc.mp hz).add hx

theorem pool_uniq {g : A → B} {u v} (hx : High r x)
    (h : HasDifZ f x y u) (k : HasDifZ g x y v)
    (e : ∀ z, High r z → f z = g z) : u = v :=
  (pool_congr hx h e).uniq k

variable [ArcTheory]

theorem pool_gap (h : Hol f (pool r)) (hp : ∀ y, High r y → Price p (f y))
    (hx : High r x) (hy : High r y) (hd : Price q (x - y)) :
    Price (p + q - r) (f x - f y) := by
  rw [pool_eq] at h
  apply h.price_sub_disc _ _ _ hd <;> rw [← pool_eq]
  all_goals assumption

theorem linear_error (h : Hol f (pool r)) (hp : ∀ y, High r y → Price p (f y))
    (hx : High r x) (hd : Price q x) :
    Price (p + 2 * (q - r)) (f x - f 0 - difZ f 0 x) := by
  rw [pool_eq] at h
  simpa only [sub_zero] using h.price_sub_difZ_disc (p := p)
    (by rw [← pool_eq]; exact hp) (by rw [← pool_eq]; exact hx)
    (by simpa using hd : Price q (x - 0))
end

section
variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A]
  {r : ℝ} {f : A × K → K}

def plug {P : Type} (r : ℝ) (f : P × K → K) (x : P) : K :=
  fixedZ (fun t => f (x,t)) (pool (3*r))

structure Socket (r : ℝ) (f : A × K → K) : Prop where
  pos : 0 < r
  hol : Hol f (pool r)
  price {x} : High r x → Price 0 (f x)
  center : f 0 = 0
  flat : difZ (fun t => f (0,t)) 0 1 = 0

namespace Socket
variable [ArcTheory] (h : Socket r f) {x : A} (hx : High (5*r) x)
include h

omit [Module K A] [Cart A] [ArcTheory] in
theorem span {t} (hx : High (5*r) x) (ht : High (3*r) t) :
    High r (x,(t:K)) :=
  ((hx.mono (by linarith only [h.pos])).pair (ht.mono (by linarith only [h.pos])))

include hx

/-- For passing one socket, input fee 5r and internal unknown
of fee 3r. -/
theorem gain {t} (ht : High (3*r) t) : Price (4*r) (f (x,t)) := by
  have b : Hol (fun t => f (0,t)) (pool r) :=
    h.hol.comp ((Hol.const _).pair Hol.id) (fun _ ht => High.zero.pair ht)
  have a := linear_error b (fun _ u => h.price (High.zero.pair u))
    (ht.mono (by linarith only [h.pos])) ht.price
  have d := (pool_at b High.zero).difZ_dir_smul t 1
  rw [h.flat, smul_zero, smul_eq_mul, mul_one] at d
  rw [d, show f (0,0) = 0 from h.center, sub_zero, sub_zero] at a
  have dif : Price (5*r) ((x,t) - ((0,t) : A × K)) := by
    change Price _ (x - 0, t - t); rw [sub_zero, sub_self]
    exact hx.price.pair .zero
  have c := pool_gap h.hol (fun _ => h.price) (h.span hx ht) (h.span High.zero ht) dif
  rw [show 0 + 5*r - r = 4*r by ring] at c
  simpa only [sub_add_cancel] using c.add (a.mono (by linarith only))

theorem basin : BasinZ (fun t => f (x,t)) (pool (3*r)) := by
  rw [pool_eq]
  refine .of_hol ?_ ?_ (show 3*r < 4*r by linarith only [h.pos])
  · rw [← pool_eq]
    exact h.hol.comp ((Hol.const _).pair Hol.id) (fun _ => h.span hx)
  · rw [← pool_eq]; exact fun _ ht => by rw [sub_zero]; exact h.gain hx ht

theorem mem : High (3*r) (plug r f x) := (h.basin hx).mem

theorem fixed : f (x, plug r f x) = plug r f x := (h.basin hx).fixed

omit hx

theorem hol_plug : Hol (plug r f) (pool (5*r)) :=
  hol_fixedZ_prod (fun _ => h.basin)
    (h.hol.mono (fun _ a => h.span a.1 a.2))

end Socket

theorem lifts_plug [GenericTheory] [ArcTheory]
    {I R : Type} [Reps I R] {S : Set I} {g : I → A × K → K} {x : I → A}
    (h : ∀ i ∈ S, Socket r (g i))
    (m : ∀ i ∈ S, High (5*r) (x i))
    (l : LiftsOn (fun z => g z.1 (x z.1,z.2)) (S ×ˢ pool (3*r))) :
    LiftsOn (fun i => plug r (g i) (x i)) S := by
  have b := fun i hi => (h i hi).basin (m i hi)
  unfold plug
  rw [pool_eq] at b l ⊢
  exact BasinZ.lifts_fixedZ b (.const _) l
end

/-! ## Bench -/

open Geo (Flyer MeridianTheory)
open Geo.Flyer

variable [Request] [Design] [Forecast]

/-- A bench is a seat and aimed momentum. We'll launch at the angle
of this seat and vary the depth component of momentum by q. -/
structure Bench (c : Chance) where
  seat : KV 4
  aim : KV 4

namespace Bench

abbrev w (c : Chance) : ℝ := 1e7 * geo c.y
abbrev a (c : Chance) : ℝ := 5 * w c
abbrev step (c : Chance) : ℝ := 2 * a c
abbrev b (c : Chance) : ℝ := 5 * step c
abbrev cost (c : Chance) : ℝ := 5 * b c

open Classical in
def ray (c : Chance) : Flyer K :=
  if h : ∃ f : Flyer K, f.Safe c.b (geo c.y) then h.choose else ⟨Prod.fst⟩

variable {c : Chance} (d : Bench c)
local notation "g" => c.b.gPocket

abbrev mtx := g d.seat
def n₀ : KV 4 := d.mtx⁻¹ *ᵥ d.aim
def h : K := d.n₀ 3

structure Good : Prop where
  valid : c.Valid
  depth : High (1e3 * geo c.y) (d.seat 2)
  price : Price 0 d.aim
  leading : d.aim 0 = 1
  null : d.aim ⬝ᵥ d.n₀ = 0
  tangent : d.n₀ 2 = 0
  speed : Low 0 d.h

/-! ### Launch momentum -/

abbrev Pair := K × K
/-- q (depth momentum correction), r or x (launch or endpoint
depth difference), y (angular offset), grouped as ((q,r),y). -/
abbrev Arg := Pair × K

abbrev ex : KV 4 := Pi.single 2 1
abbrev ey : KV 4 := Pi.single 3 1

def here (r : K) : KV 4 := d.seat + r • ex

def cov (z : Pair × K) : KV 4 := d.aim + z.1.1 • ex + z.2 • ey

def adjust (z : Pair × K) : K :=
  let e := d.cov z
  z.2 - e ⬝ᵥ ((g (d.here z.1.2))⁻¹ *ᵥ e) * (2*d.h)⁻¹

def p (z : Pair) := d.cov (z, plug (w c) d.adjust z)

def init (z : Pair) : State :=
  (d.here z.2, (g (d.here z.2))⁻¹ *ᵥ d.p z)

omit [Request] [Design] [Forecast] in
theorem ex_price : Price 0 ex := by
  intro i; rw [ex, Pi.single_apply]; split
  · exact .one
  · exact .zero

omit [Request] [Design] [Forecast] in
theorem ey_price : Price 0 ey := by
  intro i; rw [ey, Pi.single_apply]; split
  · exact .one
  · exact .zero

theorem here_zero : d.here 0 = d.seat := by rw [here, zero_smul, add_zero]

theorem cov_zero : d.cov 0 = d.aim := by simp [cov]

theorem here_hol {S} : Hol d.here S :=
  .add (.const _) (.smul .id (.const _))

theorem cov_hol {S} : Hol d.cov S :=
  .add (.add (.const _) (.smul Hol.id.fst.fst (.const _))) (.smul Hol.id.snd (.const _))

theorem geo_pos (c : Chance) : 0 < geo c.y := by eprice [c.y.pos]

theorem w_pos (c : Chance) : 0 < w c := mul_pos (by norm_num) (geo_pos c)

theorem fly [Geo.Short] (v : c.Valid) : (ray c).Safe c.b (geo c.y) := by
  obtain ⟨_, hy⟩ := Geo.Short.renderer
  obtain ⟨f,h,_⟩ := hy v.regular (geo_pos c)
  have ex : ∃ f : Flyer K, f.Safe c.b (geo c.y) := ⟨f,h⟩
  rw [ray, dite_eq_left ex]
  exact ex.choose_spec

local macro "budget" : tactic =>
  `(tactic| ((try simp only [cost, b, step, a, w]); linarith only [geo_pos c]))

namespace Good
variable {d : Bench c} (v : d.Good)
include v

theorem seat_band : d.seat ∈ c.b.pocketBand :=
  v.valid.band_depth (v.depth.mono (by budget))

omit v in
theorem diff_here {r} (hr : High (w c) r) :
    High (1e3 * geo c.y) (d.here r - d.seat) := by
  rw [here, add_sub_cancel_left]
  exact (hr.smul_price ex_price).mono (by budget)

theorem depth_here {r} (hr : High (w c) r) :
    High (1e3 * geo c.y) (d.here r 2) := by
  rw [← sub_add_cancel (d.here r 2) (d.seat 2)]
  exact ((diff_here hr).apply 2).add v.depth

theorem band_here {r} (hr : High (w c) r) : d.here r ∈ c.b.pocketBand :=
  v.valid.band_depth ((v.depth_here hr).mono (by budget))

theorem close_here {r} (hr : High (w c) r) :
    Geo.Meridian.Close (g (d.here r)) :=
  v.valid.close_band (v.band_here hr)

theorem cov_price {z} (hz : High (w c) z) : Price 0 (d.cov z) :=
  (v.price.add ((hz.fst.fst.price.smul ex_price).mono (by budget))).add
    ((hz.snd.price.smul ey_price).mono (by budget))

theorem ginv_hol : Hol (fun r => (g (d.here r))⁻¹) (pool (w c)) :=
  (v.valid.regular.pocket_inv_reg.hol _ v.seat_band).comp d.here_hol
    (fun _ hr => (diff_here hr).mono (by budget))

theorem seat_close : Geo.Meridian.Close d.mtx :=
  v.valid.close_band v.seat_band

open Matrix in
theorem variation {f : K → KV 4} {p} (h : HasDifZ f 0 1 p) (e : f 0 = d.aim) :
    HasDifZ (fun t => f t ⬝ᵥ (d.mtx⁻¹ *ᵥ f t)) 0 1 (2 * (p ⬝ᵥ d.n₀)) := by
  refine (h.dotZ ((HasDifZ.const _).mulVecZ h)).congr_value ?_
  rw [e, zero_mulVec, zero_add]
  have m : (d.mtx⁻¹).IsSymm := IsSymm.inv v.seat_close.symm
  rw [dotProduct_mulVec d.aim, ← mulVec_transpose, m.eq, dotProduct_comm _ p, two_mul]
  rfl

variable [MeridianTheory]

theorem frame : Geo.Meridian.IsFrame d.mtx true :=
  MeridianTheory.isFrame v.seat_close _

theorem n₀_price : Price 0 d.n₀ := by
  simpa only [n₀, zero_add] using (Radar.inverse_price v.frame).mulVec v.price

theorem h_exact : ExactPrice 0 d.h := ⟨v.n₀_price 3, v.speed⟩

theorem ginv_price {r} (hr : High (w c) r) :
    Price 0 (g (d.here r))⁻¹ :=
  Radar.inverse_price (MeridianTheory.isFrame (v.close_here hr) true)

theorem socket₁ : Socket (w c) d.adjust where
  pos := w_pos c
  hol := by
    refine Hol.id.snd.sub ((d.cov_hol.dotZ (Hol.mulVecZ ?_ d.cov_hol)).mul (.const _))
    exact v.ginv_hol.comp Hol.id.fst.snd (fun _ hz => (High.fst hz).snd)
  price {z} hz := by
    have pc := v.cov_price hz
    have j := (v.ginv_price hz.fst.snd).mulVec pc
    rw [zero_add] at j
    have dot : Price 0 (d.cov z ⬝ᵥ ((g (d.here z.1.2))⁻¹ *ᵥ d.cov z)) :=
      Price.sum fun i _ => by simpa using (pc i).mul (j i)
    unfold adjust; dsimp only
    zprice [dot, hz.snd.price.mono (w_pos c).le, v.speed]
  center := by
    change 0 - d.cov 0 ⬝ᵥ ((g (d.here 0))⁻¹ *ᵥ d.cov 0) * _ = 0
    rw [here_zero, cov_zero]
    rw [show (g d.seat)⁻¹ *ᵥ d.aim = d.n₀ from rfl, v.null, zero_mul, sub_self]
  flat := by
    have dx : HasDifZ (fun t => d.cov (0,t)) 0 1 ey := by
      change HasDifZ (fun t => d.aim + (0 : K) • ex + t • ey) _ _ _
      refine ((HasDifZ.const _).add (HasDifZ.id.smul (.const ey))).congr_value ?_
      simp
    have ds := v.variation dx d.cov_zero
    unfold adjust; simp only [Prod.snd_zero, here_zero]
    refine (((HasDifZ.id).sub (ds.mul (.const _))).congr_value ?_).difZ
    rw [ey, single_dotProduct, one_mul, mul_zero, add_zero]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (mul_ne_zero (by norm_num) v.speed.ne_zero)).symm

variable [ArcTheory]

theorem p_zero : d.p 0 = d.aim := by
  have t : plug (w c) d.adjust 0 = 0 :=
    (v.socket₁.basin High.zero).eq High.zero v.socket₁.center
  rw [p,t]; exact d.cov_zero

theorem init_zero : d.init 0 = (d.seat,d.n₀) := by
  rw [init, v.p_zero, Prod.snd_zero, here_zero]
  rfl

variable {z : Pair} (hz : High (a c) z)

theorem p_hol : Hol d.p (pool (a c)) :=
  d.cov_hol (S := univ) |>.comp (Hol.id.pair v.socket₁.hol_plug) (mapsTo_univ ..)

theorem init_hol : Hol d.init (pool (a c)) :=
  (d.here_hol.comp Hol.id.snd (mapsTo_univ ..)).pair
    ((v.ginv_hol.comp Hol.id.snd (fun _ h => (High.snd h).mono (by budget))).mulVecZ v.p_hol)

include hz

theorem p_price : Price 0 (d.p z) :=
  v.cov_price (v.socket₁.span hz (v.socket₁.mem hz))

theorem init_ready : Ready (geo c.y) (d.init z) := by
  have s := hz.snd.mono (show w c ≤ _ by budget)
  refine ⟨v.depth_here s, ?_⟩
  simpa only [init, zero_add] using (v.ginv_price s).mulVec (v.p_price hz)

theorem init_null : d.p z ⬝ᵥ (d.init z).2 = 0 := by
  have f := v.socket₁.fixed hz
  unfold adjust at f; dsimp only at f
  rw [sub_eq_self, mul_eq_zero] at f
  exact f.resolve_right (inv_ne_zero (mul_ne_zero (by norm_num) v.speed.ne_zero))

omit [ArcTheory] in
open Matrix in
theorem init_momentum : momentum c.b (d.init z) = d.p z := by
  have fr := MeridianTheory.isFrame (v.close_here (hz.snd.mono (by budget))) true
  unfold momentum init; dsimp only
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr fr.g_det), one_mulVec]

theorem init_kinetic : kinetic c.b (d.init z) = 0 := by
  rw [kinetic, v.init_momentum hz, v.init_null hz, zero_div]

omit hz

/-! The aimed variation in q has no angular momentum variation
to first order at the central launch. -/

theorem p_q : HasDifZ (fun t => d.p (t,0)) 0 1 ex := by
  let P t := plug (w c) d.adjust (t,0)
  let dp := difZ P 0 1
  have hp : Hol P (pool (a c)) :=
    v.socket₁.hol_plug.comp (Hol.id.pair (.const _)) (fun _ h => High.pair h High.zero)
  have pf : HasDifZ (fun t => d.p (t,0)) 0 1 (ex + dp • ey) := by
    change HasDifZ (fun t => d.aim + t • ex + P t • ey) _ _ _
    refine ((((HasDifZ.const _).add (HasDifZ.id.smul (.const ex))).add
      (((pool_at hp High.zero).hasDifZ _).smul (.const ey)))).congr_value ?_
    simp [dp]
  have e := v.variation pf v.p_zero
  have de : 2 * ((ex + dp • ey) ⬝ᵥ d.n₀) = 0 := by
    refine pool_uniq (r := a c) High.zero e (.const 0) (fun t ht => ?_)
    have q := v.init_null (ht.pair (High.zero (A := K)))
    simp only [init, here_zero] at q; exact q
  rw [add_dotProduct, smul_dotProduct, ex, ey, single_dotProduct, single_dotProduct,
      v.tangent, mul_zero, zero_add, one_mul, smul_eq_mul] at de
  have dc : dp = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp de).resolve_left (by norm_num))).resolve_right
      v.speed.ne_zero
  simpa only [dc, zero_smul, add_zero] using pf

end Good

/-! ### Affine flight, then pocket-time flight -/

def pack (z : Arg) : Trip := (d.init z.1,z.2)

def run (z : Arg) := (ray c).run (d.pack z)

def sync (z : Arg × K) : K :=
  let s := (d.run (z.1.1,z.2)).1
  z.2 + (z.1.2 - (s 3 - d.seat 3)) * d.h⁻¹

def time : Arg → K := plug (step c) d.sync

def arc (z : Arg) := d.run (z.1,d.time z)

def X (z : Arg) : K := (d.arc z).1 2 - d.seat 2

namespace Good
variable {d : Bench c} (v : d.Good) [MeridianTheory] [ArcTheory]
include v

theorem route {z} (hz : High (step c) z) : d.pack z ∈ routes (geo c.y) :=
  ⟨v.init_ready (hz.fst.mono (by budget)), hz.snd.mono (by budget)⟩

theorem pack_hol : Hol d.pack (pool (step c)) :=
  (v.init_hol.comp Hol.id.fst (fun _ hz => (High.fst hz).mono (by budget))).pair Hol.id.snd

theorem pack_change {z} (hz : High (step c) z) :
    High (1e6 * geo c.y) (d.pack z - d.pack 0) := by
  have h0 := hz.fst.mono (show a c ≤ step c by budget)
  have gap := pool_gap v.init_hol.snd (fun _ h => (v.init_ready h).2)
    h0 High.zero (by rw [sub_zero]; exact hz.fst.price)
  have t : High (1e6 * geo c.y) ((d.init z.1).1 - (d.init 0).1) := by
    change High _ (d.here z.1.2 - d.here 0)
    rw [here_zero, here, add_sub_cancel_left]
    exact (hz.fst.snd.smul_price ex_price).mono (by budget)
  exact (t.pair (gap.high (by budget))).pair
    (show High _ (z.2 - 0) by rw [sub_zero]; exact hz.snd.mono (by budget))

variable [Geo.Short]

theorem run_hol : Hol d.run (pool (step c)) :=
  ((fly v.valid).regular.hol _ (v.route High.zero)).comp v.pack_hol (fun _ => v.pack_change)

theorem run_change {z} (hz : High (step c) z) :
    High (1e3 * geo c.y) (d.run z - (d.seat,d.n₀)) := by
  have k := (v.pack_change hz).mono (show 1e3 * geo c.y ≤ _ by budget)
  rw [← v.init_zero, ← sub_add_sub_cancel (d.run z) (d.pack z).1]
  exact ((fly v.valid).change (v.route hz)).add k.fst

theorem run_launch {z} (hz : High (a c) z) : d.run (z,0) = d.init z :=
  (fly v.valid).launch (v.init_ready hz)

theorem run_zero : d.run 0 = (d.seat,d.n₀) :=
  (v.run_launch High.zero).trans v.init_zero

theorem run_t {z : Arg} (hz : High (step c) z) :
    HasDifZ (fun t => d.run (z.1,t)) z.2 1
      ((d.run z).2, -connection g (d.run z).1 (d.run z).2) := by
  have s := fly v.valid
  have r : HasDifZ (fun t => (d.init z.1,t)) z.2 1 (0,1) :=
    (HasDifZ.const _).pair HasDifZ.id
  have h : HolAt (ray c).run (d.init z.1,z.2) := ⟨_, s.regular.hol _ (v.route hz)⟩
  have t := (r.comp h)
  exact t.congr_value (s.ode (v.route hz))

theorem socket₂ : Socket (step c) d.sync where
  pos := by budget
  hol := by
    have r : Hol (fun z : Arg × K => d.run (z.1.1,z.2)) (pool (step c)) :=
      v.run_hol.comp (Hol.id.fst.fst.pair Hol.id.snd)
        (fun _ hz => (High.fst hz).fst.pair (High.snd hz))
    exact Hol.id.snd.add ((Hol.id.fst.snd.sub ((r.fst.apply 3).sub (.const _))).mul (.const _))
  price {z} hz := by
    have s : Price 0 z := hz.price.mono (by budget)
    have r : Price 0 ((d.run (z.1.1,z.2)).1 3 - d.seat 3) :=
      (((v.run_change (hz.fst.fst.pair hz.snd)).fst.apply 3).price).mono (by budget)
    exact s.2.add (((s.1.2.sub r).mul v.speed.inv).mono (by norm_num))
  center := by
    change 0 + (0 - ((d.run 0).1 3 - d.seat 3)) * _ = 0
    rw [v.run_zero]; simp
  flat := by
    have k : HasDifZ (fun t => (d.run (0,t)).1 3) 0 1 d.h := by
      have a := (v.run_t High.zero).fst.apply 3
      rw [v.run_zero] at a
      exact a
    change difZ (fun t => t + (0 - ((d.run (0,t)).1 3 - d.seat 3)) * d.h⁻¹) _ _ = _
    refine ((HasDifZ.id.add (((HasDifZ.const (0 : K)).sub
      (k.sub (.const _))).mul (.const _))).congr_value ?_).difZ
    rw [mul_zero, add_zero, sub_zero, zero_sub, neg_mul, mul_inv_cancel₀ v.speed.ne_zero]
    simp

theorem time_hol : Hol d.time (pool (b c)) := v.socket₂.hol_plug

theorem time_high {z} (hz : High (b c) z) :
    High (step c) (z.1,d.time z) :=
  (hz.fst.mono (by budget)).pair ((v.socket₂.mem hz).mono (by budget))

theorem arc_hol : Hol d.arc (pool (b c)) :=
  v.run_hol.comp (Hol.id.fst.pair v.time_hol) (fun _ => v.time_high)

theorem X_hol : Hol d.X (pool (b c)) :=
  (v.arc_hol.fst.apply 2).sub (.const _)

theorem arc_y {z} (hz : High (b c) z) : (d.arc z).1 3 - d.seat 3 = z.2 := by
  have e := v.socket₂.fixed hz
  change d.time z + (z.2 - ((d.arc z).1 3 - d.seat 3)) * d.h⁻¹ = d.time z at e
  rw [add_eq_left, mul_eq_zero] at e
  exact (sub_eq_zero.mp (e.resolve_right (inv_ne_zero v.speed.ne_zero))).symm

theorem time_launch {z} (hz : High (b c) z) : d.time (z,0) = 0 := by
  refine (v.socket₂.basin (hz.pair High.zero)).eq High.zero ?_
  change 0 + (0 - ((d.run (z,0)).1 3 - d.seat 3)) * _ = 0
  rw [v.run_launch (hz.mono (by budget))]
  change 0 + (0 - ((d.seat 3 + z.2 * 0) - d.seat 3)) * _ = 0
  simp

theorem arc_launch {z} (hz : High (b c) z) : d.arc (z,0) = d.init z := by
  simp only [arc, v.time_launch hz, v.run_launch (hz.mono (by budget))]

theorem X_launch {z} (hz : High (b c) z) : d.X (z,0) = z.2 := by
  rw [X, v.arc_launch hz]
  change d.seat 2 + z.2 * 1 - _ = _
  rw [mul_one, add_sub_cancel_left]

theorem arc_zero : d.arc 0 = (d.seat,d.n₀) :=
  (v.arc_launch High.zero).trans v.init_zero

theorem X_zero : d.X 0 = 0 := v.X_launch High.zero

variable {z : Arg} (hz : High (b c) z)
include hz

theorem arc_change : High (1e3 * geo c.y) (d.arc z - (d.seat,d.n₀)) :=
  v.run_change (v.time_high hz)

theorem X_price : Price 0 (d.X z) :=
  ((v.arc_change hz).fst.apply 2).price.mono (by budget)

theorem arc_price : Price 0 (d.arc z).2 := by
  rw [← sub_add_cancel (d.arc z).2 d.n₀]
  exact ((v.arc_change hz).snd.price.mono (by budget)).add v.n₀_price

theorem arc_fast : Low 0 ((d.arc z).2 3) := by
  have h : High 0 ((d.arc z).2 3 - d.h) :=
    ((v.arc_change hz).snd.apply 3).mono (by budget)
  simpa only [add_sub_cancel] using v.speed.add h

theorem affine :
    HasDifZ (fun y => d.arc (z.1,y)) z.2 1
      (((d.arc z).2 3)⁻¹ •
        ((d.arc z).2, -connection g (d.arc z).1 (d.arc z).2)) := by
  let dT := difZ d.time z (0,1)
  have t : HasDifZ (fun y => d.time (z.1,y)) z.2 1 dT :=
    ((HasDifZ.const z.1).pair HasDifZ.id).comp (pool_at v.time_hol hz)
  have time := v.time_high hz
  have hol : HolAt (fun u => d.run (z.1,u)) (d.time z) :=
    pool_at (v.run_hol.comp ((Hol.const z.1).pair Hol.id)
      (fun _ h => time.fst.pair h)) time.snd
  have diff : HasDifZ (fun y => d.arc (z.1,y)) z.2 1
      (dT • ((d.arc z).2, -connection g (d.arc z).1 (d.arc z).2)) := by
    have e := hol.difZ_dir_smul dT 1
    have k : difZ (fun u => d.run (z.1,u)) (d.time z) 1 =
        ((d.arc z).2, -connection g (d.arc z).1 (d.arc z).2) :=
      (v.run_t time).difZ
    rw [k, smul_eq_mul, mul_one] at e
    exact (t.comp hol).congr_value e
  have p := pool_uniq hz.snd ((diff.fst.apply 3).sub (.const (d.seat 3)))
    HasDifZ.id (fun _ h => v.arc_y (hz.fst.pair h))
  rw [sub_zero] at p
  rw [show ((d.arc z).2 3)⁻¹ = dT from (eq_inv_of_mul_eq_one_left p).symm]
  exact diff

end Good

/-! ### Returning from the endpoint -/

/-- Find launch depth from endpoint depths. -/
def residual (z : Arg × K) :=
  z.2 - d.X ((z.1.1.1,z.2),z.1.2) + z.1.1.2

def R : Arg → K := plug (b c) d.residual

def shot (z : Arg) : Arg := ((z.1.1,d.R z),z.2)

def hit (z : Arg) := d.arc (d.shot z)

def trip (z : Arg) : Trip :=
  let w := d.shot z
  d.pack (w.1,d.time w)

namespace Good

variable {d : Bench c} (v : d.Good) [MeridianTheory] [ArcTheory] [Geo.Short]
include v

theorem socket₃ : Socket (b c) d.residual where
  pos := by budget
  hol :=
    (Hol.id.snd.sub (v.X_hol.comp ((Hol.id.fst.fst.fst.pair Hol.id.snd).pair Hol.id.fst.snd)
      (fun _ hz => (((High.fst hz).fst.fst).pair (High.snd hz)).pair (High.fst hz).snd))).add
      Hol.id.fst.fst.snd
  price {z} hz := by
    have s : Price 0 z := hz.price.mono (by budget)
    exact (s.2.sub (v.X_price ((hz.fst.fst.fst.pair hz.snd).pair hz.fst.snd))).add s.1.1.2
  center := by
    change 0 - d.X 0 + 0 = 0
    rw [v.X_zero, sub_zero, add_zero]
  flat := by
    refine (pool_congr (r := b c) High.zero (HasDifZ.const 0) (fun t ht => ?_)).difZ
    change 0 = t - d.X ((0,t),0) + 0
    rw [v.X_launch (High.zero.pair ht), add_zero]
    exact (sub_self t).symm

theorem R_hol : Hol d.R (pool (cost c)) := v.socket₃.hol_plug

theorem shot_hol : Hol d.shot (pool (cost c)) :=
  (Hol.id.fst.fst.pair v.R_hol).pair Hol.id.snd

theorem R_eq {z} (hz : High (cost c) z) {r}
    (hr : High (3*b c) r) (e : d.X ((z.1.1,r),z.2) = z.1.2) :
    d.R z = r := by
  refine (v.socket₃.basin hz).eq hr ?_
  change r - d.X ((z.1.1,r),z.2) + z.1.2 = r
  rw [e, sub_add_cancel]

theorem R_launch {z : Pair} (hz : High (cost c) z) : d.R (z,0) = z.2 :=
  v.R_eq (hz.pair High.zero) (hz.snd.mono (by budget))
    (v.X_launch (hz.mono (by budget)))

theorem X_shot {z} (hz : High (cost c) z) : d.X (d.shot z) = z.1.2 := by
  have k := v.socket₃.fixed hz
  change d.R z - d.X (d.shot z) + z.1.2 = d.R z at k
  exact sub_eq_zero.mp (by linear_combination -k)

theorem shot_high {z} (hz : High (cost c) z) : High (b c) (d.shot z) :=
  ((hz.fst.fst.mono (by budget)).pair ((v.socket₃.mem hz).mono (by budget))).pair
    (hz.snd.mono (by budget))

theorem hit_hol : Hol d.hit (pool (cost c)) :=
  v.arc_hol.comp v.shot_hol (fun _ => v.shot_high)

theorem hit_launch {z : Pair} (hz : High (cost c) z) : d.hit (z,0) = d.init z := by
  rw [hit, shot, v.R_launch hz]
  exact v.arc_launch (hz.mono (by budget))

theorem hit_zero : d.hit 0 = (d.seat,d.n₀) :=
  (v.hit_launch High.zero).trans v.init_zero

theorem R_zero : d.R 0 = 0 := v.R_launch High.zero

end Good

/-! ## The phase -/

/-- Generating phase as a function of endpoint and q. Normalized
with time-momentum 1, at seat time and axial position. -/
def G (z : Arg) : K :=
  (d.aim 2 + z.1.1) * d.R z -
    ((d.hit z).1 0 - d.seat 0) -
    d.aim 1 * ((d.hit z).1 1 - d.seat 1)

def P (z : Arg) := momentum c.b (d.hit z)

def n (z : Arg) := (d.hit z).2

namespace Good

variable {d : Bench c} (v : d.Good) [MeridianTheory] [ArcTheory] [Geo.Short]
include v

theorem G_hol : Hol d.G (pool (cost c)) :=
  ((((Hol.const _).add Hol.id.fst.fst).mul v.R_hol).sub
    ((v.hit_hol.fst.apply 0).sub (.const _))).sub
    ((Hol.const _).mul ((v.hit_hol.fst.apply 1).sub (.const _)))

theorem G_zero : d.G 0 = 0 := by simp [G, v.R_zero, v.hit_zero]

theorem trip_hol : Hol d.trip (pool (cost c)) :=
  (v.pack_hol.comp (Hol.id.fst.pair v.time_hol) (fun _ => v.time_high)).comp v.shot_hol
    (fun _ => v.shot_high)

theorem hit_change {z} (hz : High (cost c) z) :
    High (1e3 * geo c.y) (d.hit z - (d.seat,d.n₀)) :=
  v.arc_change (v.shot_high hz)

theorem n_hol : Hol d.n (pool (cost c)) := v.hit_hol.snd

theorem P_hol : Hol d.P (pool (cost c)) :=
  ((v.valid.regular.pocket_reg.hol _ v.seat_band).comp v.hit_hol.fst
    (fun _ hz => (v.hit_change hz).fst.mono (by budget))).mulVecZ v.hit_hol.snd

variable {z : Arg} (hz : High (cost c) z)
include hz

theorem n_price : Price 0 (d.n z) := v.arc_price (v.shot_high hz)

theorem fast : Low 0 (d.n z 3) := v.arc_fast (v.shot_high hz)

theorem trip_route : d.trip z ∈ routes (geo c.y) :=
  v.route (v.time_high (v.shot_high hz))

theorem takeoff : High (a c) (d.shot z).1 :=
  (v.shot_high hz).fst.mono (by budget)

theorem hit_x : (d.hit z).1 2 - d.seat 2 = z.1.2 := v.X_shot hz

theorem hit_y : (d.hit z).1 3 - d.seat 3 = z.2 := v.arc_y (v.shot_high hz)

theorem hit_band : (d.hit z).1 ∈ c.b.pocketBand := by
  apply v.valid.band_depth
  rw [← sub_add_cancel ((d.hit z).1 2) (d.seat 2), v.hit_x hz]
  exact (hz.fst.snd.mono (by budget)).add (v.depth.mono (by budget))

theorem P_price : Price 0 (d.P z) :=
  ((Radar.metric_price (v.valid.close_band (v.hit_band hz))).mulVec
    (v.n_price hz)).mono (by rw [zero_add])

open Matrix in
theorem inverse : (g (d.hit z).1)⁻¹ *ᵥ d.P z = d.n z := by
  have m := MeridianTheory.isFrame (v.valid.close_band (v.hit_band hz)) true
  rw [P, momentum, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr m.g_det),
    one_mulVec, n]

theorem eikonal : d.P z ⬝ᵥ d.n z = 0 := by
  have k : kinetic c.b (d.hit z) = 0 :=
    ((fly v.valid).kinetic_eq (v.trip_route hz)).trans (v.init_kinetic (v.takeoff hz))
  exact (div_eq_zero_iff.mp k).resolve_right (by norm_num)

theorem departure : momentum c.b (d.trip z).1 = d.p (d.shot z).1 :=
  v.init_momentum (v.takeoff hz)

theorem P_time : d.P z 0 = 1 := by
  have k := (fly v.valid).time (v.trip_route hz)
  rw [v.departure hz] at k
  exact k.trans (by simp [p, cov, ex, ey, v.leading])

theorem P_axis : d.P z 1 = d.aim 1 := by
  have k := (fly v.valid).axial (v.trip_route hz)
  rw [v.departure hz] at k
  exact k.trans (by simp [p, cov, ex, ey])

theorem contact (e) :
    d.P z ⬝ᵥ (difZ d.hit z e).1 = (d.aim 2 + z.1.1) * difZ d.R z e := by
  have pos : (d.trip z).1.1 ∈ c.b.pocketBand :=
    v.band_here ((v.takeoff hz).snd.mono (by budget))
  have gh : HolAt g (d.trip z).1.1 := ⟨_, v.valid.regular.pocket_reg.hol _ pos⟩
  have kh : HolAt (kinetic c.b) (d.trip z).1 :=
    (((gh.comp HolAt.id.fst).mulVecZ HolAt.id.snd).dotZ HolAt.id.snd).div
      (.const _) (by norm_num)
  have t := (pool_at v.trip_hol hz).hasDifZ e
  have k {w} (hw : High (cost c) w) : kinetic c.b (d.trip w).1 = 0 :=
    v.init_kinetic (v.takeoff hw)
  have dk := pool_uniq hz (t.fst.comp kh) (.const 0) (fun _ => k)
  have run : HolAt (ray c).run (d.trip z) := ⟨_,(fly v.valid).regular.hol _ (v.trip_route hz)⟩
  have de : difZ d.hit z e = difZ (ray c).run (d.trip z) (difZ d.trip z e) :=
    (t.comp run).difZ
  have dx : (difZ d.trip z e).1.1 = difZ d.R z e • ex := by
    have ia : HasDifZ (fun w => d.seat + d.R w • ex) z e _ :=
      (HasDifZ.const _).add (((pool_at v.R_hol hz).hasDifZ e).smul (.const _))
    exact t.fst.fst.uniq (ia.congr_value (by simp))
  have dep : momentum c.b (d.trip z).1 2 = d.aim 2 + z.1.1 := by
    rw [v.departure hz]
    simp [p, cov, shot, ex, ey]
  rw [de]
  change momentum c.b ((ray c).run (d.trip z)) ⬝ᵥ _ = _
  rw [(fly v.valid).cartan (v.trip_route hz), dk, k hz, mul_zero, mul_zero, zero_mul,
      add_zero, add_zero, dx, dotProduct_smul, ex, dotProduct_single,
      mul_one, dep, smul_eq_mul, mul_comm]

theorem dG (e) : difZ d.G z e =
    e.1.1 * d.R z + (d.P z 2 * e.1.2 + d.P z 3 * e.2) := by
  have hit := ((pool_at v.hit_hol hz).hasDifZ e).fst
  have hx := pool_uniq hz ((hit.apply 2).sub (.const (d.seat 2))) HasDifZ.id.fst.snd
    (fun _ => v.hit_x)
  have hy := pool_uniq hz ((hit.apply 3).sub (.const (d.seat 3))) HasDifZ.id.snd
    (fun _ => v.hit_y)
  rw [sub_zero] at hx hy
  have k := v.contact hz e
  rw [dotProduct, Fin.sum_univ_four, v.P_time hz, one_mul, v.P_axis hz, hx, hy] at k
  unfold G
  refine ((((((HasDifZ.const (d.aim 2)).add HasDifZ.id.fst.fst).mul
    ((pool_at v.R_hol hz).hasDifZ e)).sub ((hit.apply 0).sub (.const _))).sub
    ((HasDifZ.const (d.aim 1)).mul ((hit.apply 1).sub (.const _)))).congr_value ?_).difZ
  linear_combination -k

theorem R_price : Price 0 (d.R z) := (v.socket₃.mem hz).price.mono (by budget)

theorem G_price : Price 0 (d.G z) := by
  have h (i) : Price 0 ((d.hit z).1 i - d.seat i) :=
    ((v.hit_change hz).fst.apply i).price.mono (by budget)
  unfold G
  have u := hz.fst.fst.price.mono (show 0 ≤ cost c by budget)
  zprice [h 0, h 1, v.price 2, v.price 1, v.R_price hz, u]

omit hz

theorem n_zero : d.n 0 = d.n₀ := congrArg Prod.snd v.hit_zero

theorem P_zero : d.P 0 = d.aim := by
  change momentum c.b (d.hit (0,0)) = _
  rw [v.hit_launch High.zero, v.init_momentum High.zero, v.p_zero]

end Good

/-! ## Families -/

open ZoomCalc.LiftsOn renaming id → lid

variable {I J U V : Type} [Reps I U] [Reps J V]

structure Family (S : Set I) (d : I → Bench c) : Prop where
  valid : c.Valid
  good : ∀ i ∈ S, (d i).Good
  seat : LiftsOn (fun i => (d i).seat) S
  aim : LiftsOn (fun i => (d i).aim) S

namespace Family

variable {S : Set I} {D : I → Bench c} (F : Family S D)
include F

theorem reindex {T : Set J} {j : J → I} (l : LiftsOn j T)
    (m : MapsTo j T S) : Family T (fun i => D (j i)) :=
  ⟨F.valid, fun _ h => F.good _ (m h), F.seat.comp l m, F.aim.comp l m⟩

theorem here {r} (l : LiftsOn r S) : LiftsOn (fun i => (D i).here (r i)) S :=
  F.seat.add (l.smul (.const _))

theorem ginv {r} (l : LiftsOn r S) (m : ∀ i ∈ S, High (w c) (r i)) :
    LiftsOn (fun i => (g ((D i).here (r i)))⁻¹) S :=
  F.valid.regular.pocket_inv_reg.lifts.comp (F.here l)
    (fun i h => (F.good i h).band_here (m i h))

theorem mtx : LiftsOn (fun i => (D i).mtx) S :=
  F.valid.regular.pocket_reg.lifts.comp F.seat (fun i h => (F.good i h).seat_band)

theorem inv : LiftsOn (fun i => (D i).mtx⁻¹) S :=
  F.valid.regular.pocket_inv_reg.lifts.comp F.seat (fun i h => (F.good i h).seat_band)

theorem n₀ : LiftsOn (fun i => (D i).n₀) S := F.inv.mulVec F.aim

theorem h : LiftsOn (fun i => (D i).h) S := F.n₀.apply 3

theorem cov {z} (l : LiftsOn z S) :
    LiftsOn (fun i => (D i).cov (z i)) S :=
  (F.aim.add (l.fst.fst.smul (.const _))).add (l.snd.smul (.const _))

theorem adjust {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (w c) (z i)) :
    LiftsOn (fun i => (D i).adjust (z i)) S := by
  have u := F.cov l
  have k := (F.ginv l.fst.snd (fun i h => (m i h).fst.snd)).mulVec u
  refine l.snd.sub (LiftsOn.mul (.sum (fun j _ => (u.apply j).mul (k.apply j)))
    (((LiftsOn.const (2 : K)).mul F.h).inv ?_))
  exact fun i h => mul_ne_zero (by norm_num) (F.good i h).speed.ne_zero

variable [GenericTheory] [MeridianTheory] [ArcTheory]

theorem p {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (a c) (z i)) :
    LiftsOn (fun i => (D i).p (z i)) S := by
  refine F.cov (l.pair (lifts_plug (fun i h => (F.good i h).socket₁) m ?_))
  exact (F.reindex lid.fst (fun _ h => h.1)).adjust
    ((l.comp lid.fst (fun _ h => h.1)).pair lid.snd)
    (fun _ h => (F.good _ h.1).socket₁.span (m _ h.1) h.2)

theorem init {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (a c) (z i)) :
    LiftsOn (fun i => (D i).init (z i)) S :=
  (F.here l.snd).pair
    ((F.ginv l.snd (fun i h => (m i h).snd.mono (by budget))).mulVec (F.p l m))

variable [Geo.Short]

theorem run {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (step c) (z i)) :
    LiftsOn (fun i => (D i).run (z i)) S :=
  (fly F.valid).regular.lifts.comp
    ((F.init l.fst (fun i h => (m i h).fst.mono (by budget))).pair l.snd)
    (fun i h => (F.good i h).route (m i h))

theorem sync {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (step c) (z i)) :
    LiftsOn (fun i => (D i).sync (z i)) S := by
  have r := F.run (l.fst.fst.pair l.snd) (fun i h => (m i h).fst.fst.pair (m i h).snd)
  exact l.snd.add ((l.fst.snd.sub ((r.fst.apply 3).sub (F.seat.apply 3))).mul
    (F.h.inv (fun i h => (F.good i h).speed.ne_zero)))

theorem time {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (b c) (z i)) :
    LiftsOn (fun i => (D i).time (z i)) S :=
  lifts_plug (fun i h => (F.good i h).socket₂) m
    ((F.reindex lid.fst (fun _ h => h.1)).sync
      ((l.comp lid.fst (fun _ h => h.1)).pair lid.snd)
      (fun _ h => (F.good _ h.1).socket₂.span (m _ h.1) h.2))

theorem arc {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (b c) (z i)) :
    LiftsOn (fun i => (D i).arc (z i)) S :=
  F.run (l.fst.pair (F.time l m)) (fun i h => (F.good i h).time_high (m i h))

theorem X {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (b c) (z i)) :
    LiftsOn (fun i => (D i).X (z i)) S :=
  ((F.arc l m).fst.apply 2).sub (F.seat.apply 2)

theorem residual {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (b c) (z i)) :
    LiftsOn (fun i => (D i).residual (z i)) S :=
  (l.snd.sub (F.X ((l.fst.fst.fst.pair l.snd).pair l.fst.snd)
    (fun i h => ((m i h).fst.fst.fst.pair (m i h).snd).pair (m i h).fst.snd))).add l.fst.fst.snd

theorem R {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).R (z i)) S :=
  lifts_plug (fun i h => (F.good i h).socket₃) m
    ((F.reindex lid.fst (fun _ h => h.1)).residual
      ((l.comp lid.fst (fun _ h => h.1)).pair lid.snd)
      (fun _ h => (F.good _ h.1).socket₃.span (m _ h.1) h.2))

theorem shot {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).shot (z i)) S :=
  (l.fst.fst.pair (F.R l m)).pair l.snd

theorem hit {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).hit (z i)) S :=
  F.arc (F.shot l m) (fun i h => (F.good i h).shot_high (m i h))

theorem n {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).n (z i)) S :=
  (F.hit l m).snd

theorem P {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).P (z i)) S :=
  (F.valid.regular.pocket_reg.lifts.comp (F.hit l m).fst
    (fun i h => (F.good i h).hit_band (m i h))).mulVec (F.n l m)

theorem G {z} (l : LiftsOn z S) (m : ∀ i ∈ S, High (cost c) (z i)) :
    LiftsOn (fun i => (D i).G (z i)) S := by
  have u := (F.hit l m).fst
  exact ((((F.aim.apply 2).add l.fst.fst).mul (F.R l m)).sub
    ((u.apply 0).sub (F.seat.apply 0))).sub
      ((F.aim.apply 1).mul ((u.apply 1).sub (F.seat.apply 1)))

end Family

end Bench

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout
