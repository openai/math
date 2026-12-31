module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Verse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Budget and assembly data for wall launches

We set up the studio `atelier`, in particular placing pitches of
launch and tile on integral meshes (including for echo compatibility).
Also set up some accounting for using these builders in any year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Weft
open scoped Grease

/-! ## Pitch

A fixed small rational relation to the date pitch. -/

section
variable [Grain]

private def denom : ℝ := (⌈100 / (Real.sqrt 27 * Grain.p)⌉ : ℤ)

@[no_expose] def interval : ℝ := 1 / (Real.sqrt 27 * denom)

private theorem denom_pos : 0 < denom :=
  (by have := Grain.pos; positivity : (0:ℝ)<100/(Real.sqrt 27 * Grain.p)).trans_le
    (Int.le_ceil _)

theorem interval_pos : 0 < interval := by
  have := denom_pos
  unfold interval; positivity

private theorem approx : |interval / Grain.p - 0.01| ≤ Grain.p := by
  let x := Real.sqrt 27 * Grain.p
  have hx := Grain.pos
  have s : Real.sqrt 27 ≤ 100 := by rw [Real.sqrt_le_iff]; norm_num
  have xp : 0 < x := by unfold x; positivity
  have he : interval / Grain.p = 1 / (denom*x) := by unfold x interval; ring
  rw [he]
  have a : 100 ≤ denom*x := (div_le_iff₀ xp).mp (Int.le_ceil _)
  have b : denom*x < 100 + x := by
    apply (lt_div_iff₀ xp).mp
    rw [add_div,div_self xp.ne']
    exact Int.ceil_lt_add_one _
  have h : 0 < denom*x := mul_pos denom_pos xp
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ h,sub_le_iff_le_add,div_le_iff₀ h]
  have w : x ≤ 100*Grain.p := mul_le_mul_of_nonneg_right s hx.le
  constructor <;> linarith [mul_le_mul_of_nonneg_left a hx.le]

variable [Zoom]

theorem integral : IntK (1 / (K.sqrt 27 * K.real interval)) := by
  have e : 1 / (Real.sqrt 27 * interval) = denom := by
    unfold interval
    field_simp
  have a := congrArg K.real e
  rw [map_div₀,map_one,map_mul,←K.sqrt_real,map_ofNat] at a
  rw [a,denom,map_intCast]
  exact IntK.intCast _

theorem width_small : K.real Grain.p ≤ 1 / 10^120 := by
  simpa only [map_div₀,map_one,map_pow,map_ofNat] using K.real_strictMono.monotone Grain.tiny

theorem width_pos : 0 < K.real Grain.p := by simpa using K.real_strictMono Grain.pos

theorem interval_close : |K.real interval / K.real Grain.p - 0.01| ≤ K.real Grain.p := by
  obtain ⟨a,b⟩ := abs_le.mp approx
  have d : K.real 0.01 = 0.01 := by norm_num; rw [map_ofNat,one_div]
  apply abs_le.mpr
  simpa only [map_div₀,map_sub,map_neg,d] using And.intro (K.real_strictMono.monotone a)
    (K.real_strictMono.monotone b)

theorem pitch_range : K.real interval ∈ Set.Icc (0.009*K.real Grain.p) (0.011*K.real Grain.p) := by
  have h := abs_le.mp interval_close
  constructor
  · exact (le_div_iff₀ width_pos).mp (by linarith only [h.1,width_small])
  · exact (div_le_iff₀ width_pos).mp (by linarith only [h.2,width_small])

theorem pitch_pos : 0 < K.real interval := by simpa using K.real_strictMono interval_pos

end

/-! ## Fixing the tile factor by rounding -/

def counter {A : Type} [Zero A] (m : A) : Knitting A := ⟨0,0,m⟩

/-- Round the inverse tile unit and report the actual factor. -/
def factorRaw (m : ℝ) := (counter m).weft.freq * m

def factor [Zoom] (r : Hy ℝ) : K := T.Glide.readExt (factorRaw r)

theorem factor_spec [Zoom] {m : K} {r : Hy ℝ} (h : Reads m r) (p : 0 < m) :
    Reads (factor r) (factorRaw r) ∧
    IntK (factor r / m) ∧ factor r ∈ Set.Icc 1 (1 + m) := by
  have k : Knitting.Link (counter m) (counter r) := ⟨.zero,.zero,h⟩
  have j := (woven_link k p.ne').freq.mul h
  have l := woven_laces k p.ne'
  unfold factor factorRaw
  rw [T.Glide.readExt_eq j]
  refine ⟨j,?_,?_,?_⟩
  · rw [mul_div_cancel_right₀ _ p.ne']; exact l.int
  · rw [←inv_mul_cancel₀ p.ne']
    exact mul_le_mul_of_nonneg_right l.lo p.le
  · calc
      _ ≤ (m⁻¹+1)*m := mul_le_mul_of_nonneg_right l.hi p.le
      _ = _ := by rw [add_mul,inv_mul_cancel₀ p.ne',one_mul]

variable [Request] [Design] [Forecast] [Block] [Grain]

/-! ## Builders -/

def seat (w : Copy) : Year.Cell := Role.wall.cell w.color

section

def seed (p : Print) (w : Copy) : ℝ :=
  p.year.leaflet.tau (seat w) / (2*Real.pi*interval)

def rawMold (p : Print) (g : Cloth ℝ) (w : Copy) (e : Bool) : Mold ℝ where
  r := ⟨Grain.p, p.hall.s, w, e, p.year.width.wide, p.hall.d ^ s 269.9,
    interval, factorRaw (seed p w)⟩
  g := g
  d := Dials.raw (p.year.leaflet.tau (seat w))

def net (p : Print) (w : Copy) : Knitting ℝ :=
  (rawMold p p.venue w false).knitting (2*Real.pi)
    (p.year.leaflet.ratio (seat w)) (p.year.leaflet.mesh (seat w))

def rawWick (p : Print) (w : Copy) : Wick ℝ :=
  ⟨p.year.leaflet.tau (seat w),(net p w).weft⟩

variable [Zoom]

def rig (p : Hy Print) (a : Hall K) (y : Almanac K) (w : Copy) (e : Bool) : Rig K :=
  ⟨K.real Grain.p, a.s, w, e, y.width.wide, a.d ^ s 269.9,
    K.real interval, factor (seed p w)⟩

def wiring (p : Hy Print) (y : Almanac K) (w : Copy) : Wick K :=
  ⟨y.leaflet.tau (seat w), woven (net p w)⟩

def fromCard (p : Hy Print) (c : Card K) (l : Ledger K) (w : Copy) (e : Bool) : Mold K :=
  ⟨rig p c.hall c.year w e,l.nom,Dials.zoom⟩

end

def atelier : Studio where
  pitch := interval
  factor p w := factor (seed p w)
  chartRaw p l w e := (rawMold p l.nom w e).raw (rawWick p w).tau
  halfRaw p l w e := (rawMold p l.nom w e).halfRaw (rawWick p w)
  chartK p l w e := (fromCard p (shadowCard p) l w e).course
  halfK p l w e :=
    (fromCard p (shadowCard p) l w e).half (wiring p (shadowCard p).year w)

/-! ## Atelier by year -/

variable [Zoom]

def cloth (t : Ticket) := rig t.print t.hall t.slip.toAlmanac
def wick (t : Ticket) := wiring t.print t.slip.toAlmanac
def paint (b : Brochure) (w : Copy) (e : Bool) : Palette :=
  ⟨cloth b.toTicket w e,b.nom⟩

theorem setup (b w e) : atelier.rig b w e = (paint b w e).r := rfl

def weave (b : Brochure) (w : Copy) (e : Bool) := (paint b w e).half (wick b.toTicket w)

def mesh (t : Ticket) (w : Copy) := t.slip.leaflet.mesh (seat w)
def ratio (t : Ticket) (w : Copy) := t.slip.leaflet.ratio (seat w)
def pace (t : Ticket) (w : Copy) : ℝ := t.slip.year.pen (seat w) 20000
def tariff (t : Ticket) (w : Copy) (o : Ext.Toll) :=
  o.gear t.slip.year t.slip.leaflet (seat w) (K.real Grain.p ^ 8) true

variable [Desk] [Calendar] [AlmanacTables] [Bell]

abbrev spinFee := Calendar.dw * T.sVal

/-- A few checks we can count on. -/
structure Swag (y : Stagebill) : Prop where
  audit : Audit y
  price : 0 ≤ y.w
  width : y.w ≤ y.b.slip.x * c 95
  air : UniformZ y.w (Function.uncurry y.b.nom)
  symm (v x) : (y.b.nom v x).IsSymm
  scale : y.b.hall.d = Calendar.scale
  thin : y.b.hall.s = season.s
  small : y.b.hall.d ≤ 1e-100
  card : ∃ g, shadowCard y.b.print = ⟨y.b.hall,y.b.slip.toAlmanac,g⟩
  hall : y.b.hall.Link y.b.print.hall
  date : y.b.slip.toAlmanac.Link y.b.print.year

omit [Grain] in
theorem swag [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Aperture] [Vista] [T.Bridge.Outlook]
    [Geod.RoundTheory] [Rider] [Margin] [Province.Trust] [Cash] {p : Province} (hp : p.OK)
    {y : Stagebill} (h : y.OK p) : Swag y where
  audit := Cash.audit hp h
  price := h.nonneg
  width := h.width
  air := h.taut.width
  symm := h.taut.symm
  scale := h.hall.symm ▸ hp.depot.d_eq
  thin := h.hall.symm ▸ hp.depot.s_eq
  small := h.hall.symm ▸ hp.depot.d_small
  card := ⟨_, h.hall.symm ▸ h.card⟩
  hall := h.edition.link
  date := h.edition.date

namespace Swag
variable {y : Stagebill} (a : Swag y)
include a

theorem chart : atelier.chart y.b = fun w e => (paint y.b w e).courses := by
  funext w e v
  obtain ⟨_,h⟩ := a.card
  simp only [Studio.chart,atelier,h]
  rfl

theorem half : atelier.half y.b = weave y.b := by
  funext w e v
  obtain ⟨_,h⟩ := a.card
  simp only [Studio.half,atelier,h]
  rfl

local notation "S" => y.b.slip
local notation "Y" => y.b.toTicket
local notation "D" => y.b.hall.d
local notation "R" => y.b.hall.s

section
omit [Grain]

theorem mag : season.Valid Calendar.dw :=
  season.valid (by rw [←a.scale]; exact a.small.trans_lt (by norm_num))

theorem pow (n : ℕ) : D^n = season.pow n := by rw [a.scale,season.nat]

theorem exact (n : ℕ) : ExactPrice (Calendar.dw*n) (D^n) := by
  rw [a.pow]
  exact a.mag.exactPrice _

theorem pos : 0 < D := a.scale.symm ▸ Calendar.stamp_scale.pos

theorem spin_pos : 0 < R := a.thin.symm ▸ season.pos _

theorem thin_one : R ≤ 1 := by
  rw [a.thin, ←season.zero]
  exact season.anti T.sVal_pos.le

theorem spin : ExactPrice spinFee R := a.thin.symm ▸ a.mag.exactPrice _

theorem ν_small : D ^ s 269.9 ≤ 0.001 := by
  have t : D ^ s 269.9 ≤ D ^ 1 := by
    rw [a.pow,a.pow]
    exact season.anti (by eprice [])
  rw [pow_one] at t
  exact t.trans (a.small.trans (by norm_num))

theorem capital : Capital S := a.audit.capital
theorem wide : Calendar.Stamp (S).fee.wide (S).width.wide := a.capital.tailored.stamps.wide
theorem leaflet : (S).leaflet.Good (S).year := a.capital.leaflet
theorem pace_lt (w) : (S).x * c 99 < pace Y w := by
  have j := a.capital.pitch (seat w)
  unfold pace
  eprice [j,(S).pos]

theorem gear_pos (w) : 0 < pace Y w :=
  (a.price.trans (a.width.trans (by eprice [(S).pos]))).trans_lt (a.pace_lt w)

theorem mesh_pos (w) : 0 < mesh Y w := a.leaflet.knob_pos ..

end

variable (w : Copy)
local notation "τ" => Wick.tau (wick Y w)

theorem cost : ExactPrice (pace Y w) τ := a.leaflet.knob ..
theorem tau_pos : 0 < τ := a.leaflet.knob_pos ..
theorem tiny : High 0 τ := ⟨_, a.gear_pos w, (a.cost w).price⟩
theorem reads : Reads τ (rawWick y.b.print w).tau := a.date.leaflet.knob a.leaflet ..

omit [Request] [Design] [Forecast] [Block] [Desk] [Calendar] [AlmanacTables] [Bell] a in
private theorem step_pos : (0:K) < 2*K.pi*K.real interval :=
  mul_pos (mul_pos (by norm_num) K.pi_pos) pitch_pos

local notation "step" => 2*K.pi*K.real interval

private theorem count : Reads (τ / step) (seed y.b.print w) :=
  (a.reads w).div (((Reads.ofNat 2).mul (Reads.real Real.pi)).mul (.real _)) step_pos.ne'

variable (e : Bool)
local notation "P" => paint y.b w e
local notation "r" => Palette.r P

theorem tile : Reads (r).k (factorRaw (seed y.b.print w)) ∧
    IntK ((r).k * step / τ) ∧ High 0 ((r).k-1) := by
  obtain ⟨m,n,o,u⟩ := factor_spec (a.count w) (div_pos (a.tau_pos w) step_pos)
  refine ⟨m, ?_, ?_⟩
  · rw [div_div_eq_mul_div] at n
    exact n
  · apply High.of_abs_le (b := τ / step)
    · zprice [a.tiny w,ExactPrice.real interval_pos.ne']
    · rw [abs_of_nonneg (sub_nonneg.mpr (show 1 ≤ (r).k from o))]
      exact ((sub_le_iff_le_add').mpr u).trans (le_abs_self _)

theorem taut : Taut r spinFee where
  p_pos := width_pos
  small := width_small.trans (by norm_num)
  s_pos := a.spin_pos
  w_pos := a.wide.pos
  ν_pos := pow_pos a.pos _
  ν_small := a.ν_small
  pitch := pitch_range
  frequency := by
    have h := ((a.tile w e).2.2).abs_lt (b := 1/10) (by zprice [])
    rw [abs_of_nonneg (by norm_num : (0:K) ≤ 1/10), abs_lt] at h
    constructor <;> linarith only [h.1,h.2]
  grain := ExactPrice.real Grain.pos.ne'
  spin := a.spin
  cost := mul_nonneg Calendar.dw_nonneg T.sVal_pos.le

theorem rig_read {g : Hy (Cloth ℝ)} :
    RigRead r (rawMold y.b.print g w e).r where
  ok := (a.taut w e).toOK
  p := Reads.real _
  spin := a.hall.s
  copy := rfl
  south := rfl
  w := a.date.width.wide
  ν := a.hall.d.pow _
  pitch := Reads.real _
  k := (a.tile w e).1

variable (v : K)
local notation "f" => Palette.mix P v

private theorem net_spec :
    Knitting.Link ((f).knitting (2*K.pi) (ratio Y w) (mesh Y w)) (net y.b.print w) where
  frame := by
    change Reads (Matrix.diagonal ![_,_,(_ * K.real interval * R)⁻¹])
      (Matrix.diagonal ![_,_,(_ * interval * y.b.print.hall.s)⁻¹])
    intro i j
    rw [Matrix.diagonal_apply]
    by_cases h : i = j <;> simp only [Matrix.diagonal_apply,h,↓reduceIte]
    · fin_cases j
      · exact (((Reads.ofNat 2).mul (Reads.real Real.pi)).inv
          (mul_ne_zero two_ne_zero K.pi_pos.ne'))
      · exact .one
      · exact ((((Reads.ofNat 2).mul (Reads.real Real.pi)).mul (.real interval)).mul
          a.hall.s).inv (mul_ne_zero step_pos.ne' a.spin_pos.ne')
    exact .zero
  mask := by
    change Reads ![ (S).leaflet.ratio (seat w) * (w.sign * K.real Grain.p) * _,_,_]
      ![ y.b.print.year.leaflet.ratio (seat w) * (w.sign * Grain.p) * _,_,_]
    intro i
    fin_cases i
    · exact ((a.date.leaflet.ratio a.leaflet (seat w)).mul
        ((sign_read w).mul (.real Grain.p))).mul ((Reads.ofNat 2).mul (Reads.real Real.pi))
    · exact .zero
    · exact .zero
  mesh := a.date.leaflet.knob a.leaflet ..

theorem wick_read : WickRead (wick Y w) (rawWick y.b.print w) :=
  ⟨a.reads w,woven_link (a.net_spec w false 0) (a.mesh_pos w).ne'⟩

theorem snap : Snapped f (wick Y w) (ratio Y w) (mesh Y w) where
  rig := (a.taut w e).toOK
  pitch := integral
  tile := (a.tile w e).2.1
  mask := woven_laces (a.net_spec w e v) (a.mesh_pos w).ne'

variable {v}

theorem negative {l : Hy (Ledger ℝ)} (h : (y.b.ledger v).Link l) :
    Negative f (rawMold y.b.print l.nom w e) (rawWick y.b.print w).tau (pace Y w) where
  rig := a.rig_read w e
  zoom := rfl
  meter := h.nom
  dial := rfl
  fine := ⟨_,_,a.reads w,a.cost w,a.gear_pos w,le_rfl⟩

end Swag

/-! ## Allowances -/

omit [AlmanacTables] [Bell] [Grain] in
private theorem static_cost :
    spinFee + Calendar.dw * s 630 + Calendar.dw * s 269.9
      ≤ Calendar.dw * s 650 := by
  unfold spinFee
  eprice [Calendar.dw_nonneg]

/-- Wrap the widths paid for by a toll, and some comparisons to
wavelength. -/
structure FareBox (y : Stagebill) (w : Copy) (o : Ext.Toll) : Prop where
  spend : spinFee + Calendar.dw*s 630 + Calendar.dw*s 269.9 +
    y.w + y.b.slip.fee.wide ≤ o.charge / 10^75
  spin : spinFee ≤ o.η / 100
  fee : 0 ≤ o.fee
  cap : 0 ≤ o.cap
  lift : o.cap ≤ o.charge
  ceiling : o.charge ≤ pace y.b.toTicket w

namespace Swag
variable {y : Stagebill} (a : Swag y)
include a
local notation "S" => y.b.slip
local notation "Y" => y.b.toTicket
local notation "D" => y.b.hall.d
local notation "R" => y.b.hall.s

section
omit [Grain]

theorem box (w) {o k}
    (h : Fees o y.i S y.w k Role.wall.rank) :
    FareBox y w o := by
  have m := a.audit.means h
  have b := a.capital.tailored
  have v : (S).fee.wide ≤ (S).fee.finer := by
    eprice [b.wide_pos,b.wide_narrow,b.narrow_deep,b.deep_finer]
  have d : 0 ≤ (S).dialPrices.Δ := by eprice [a.capital.Δ,(S).pos]
  have ch := m.charge
  have c : Calendar.dw*s 650 + y.w + (S).fee.wide ≤ o.charge / 10^75 := by
    have n : 0 ≤ Calendar.dw * s 650 + y.w := by eprice [a.price,Calendar.dw_nonneg]
    generalize Calendar.dw * (s 650 : ℝ) + y.w = u at *
    eprice [ch,d,v,n,b.wide_pos]
  have η : spinFee ≤ o.η / 100 ∧ 0 ≤ o.η := by
    unfold spinFee; eprice [m.η,Calendar.dw_nonneg]
  have f : 0 ≤ o.fee :=
    m.fee.elim (fun e => η.2.trans e.ge) fun e => e.2.ge
  have p := f.trans m.cap_fee
  exact {
    spend := le_trans (by gcongr; exact static_cost) c
    spin := η.1
    fee := f
    cap := p
    lift := by linarith only [p,m.cap_charge]
    ceiling := m.upper.trans (a.pace_lt w).le
  }

end

section
omit [Grain]
variable {w : Copy} {o : Ext.Toll}

theorem pay (b : FareBox y w o) :
    y.w + spinFee ≤ o.charge / 10^75 ∧
    Calendar.dw*s 630 ≤ o.charge / 10^75 ∧
    Calendar.dw*s 269.9 ≤ o.charge / 10^75 ∧
    (S).fee.wide ≤ o.charge / 10^75 := by
  have c := b.spend
  unfold spinFee at *
  eprice [c,Calendar.dw_nonneg,a.capital.tailored.wide_pos,a.price]

theorem pitch_pay (w : Copy) :
    y.w + spinFee ≤ pace Y w := by
  have b := a.box w (.inl (a.audit.base .full _))
  exact (a.pay b).1.trans
    ((div_le_self (b.cap.trans b.lift) (by norm_num)).trans b.ceiling)

end

variable {w : Copy} {o : Ext.Toll} (b : FareBox y w o)
include b

omit a [AlmanacTables] [Bell] in
theorem allowance : o.charge / 10^75 ≤ ask (tariff Y w o) :=
  div_le_div_of_nonneg_left (b.cap.trans b.lift) (by positivity) (by norm_num)

variable {e : Bool}
local notation "P" => paint y.b w e

theorem band :
    Price (-ask (tariff Y w o)) (D ^ s 630) ∧
    Low (ask (tariff Y w o)) (D ^ s 630) := by
  have m := (a.pay b).2.1.trans (allowance b)
  have n : 0 ≤ Calendar.dw * s 630 := by eprice [Calendar.dw_nonneg]
  exact ⟨(a.exact _).price.mono (by linarith only [m,n]),
    (a.exact _).low.mono m⟩

theorem dress (g : Grand P spinFee y.w) :
    Dress P spinFee y.w (wick Y w) (mesh Y w) (tariff Y w o) where
  toGrand := g
  pay := (a.pay b).1
  tiled := rfl
  allowance := b.spin
  allowance_cost := b.fee
  port := rfl
  offset := b.fee
  tau := a.cost w
  tau_pos := a.tau_pos w
  tau_small := by
    rw [← one_div, le_div_iff₀ (a.tau_pos w), mul_comm]
    have h := (a.tiny w).abs_lt (b := 1/10) (by zprice [])
    rw [abs_of_pos (a.tau_pos w), abs_of_pos (by norm_num : (0:K)<1/10)] at h
    linarith only [h]
  stitch := ((S).year.width_pos ..).le
  thread := a.leaflet.knob ..
  mesh_pos := a.mesh_pos w
  snap := a.snap w e
  wide := a.wide.exactPrice.low.mono ((a.pay b).2.2.2.trans (allowance b))
  ν := (a.exact (s 269.9)).low.mono ((a.pay b).2.2.1.trans (allowance b))

omit b in
theorem reads_year [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.ShootAPI]
    [TransferTheory] [FilterTheory] (g : Grand P spinFee y.w)
    {v} {l : Hy (Ledger ℝ)} (h : (y.b.ledger v).Link l) :
    ((P).courses v).Link (K.real Grain.p) (atelier.chartRaw y.b.print l w e) ∧
    (weave y.b w e v).Render (atelier.halfRaw y.b.print l w e) :=
  let k := g.develop (a.pitch_pay w) (a.negative w e h)
  ⟨k.link, k.render (a.wick_read w)⟩

end Swag

/-! ## The analytic criteria on our palettes -/

/-- In a year. -/
structure Soiree (y : Stagebill) : Prop extends Swag y where
  grand (w e) : Grand (paint y.b w e) spinFee y.w
  ready (w e v) : ((paint y.b w e).courses v).Ready (K.real Grain.p) w
    (y.b.hall.d ^ s 390) (y.b.hall.d ^ s 630)
  lips (w e) {v u} : |v-u| ≤ 1 →
    ((paint y.b w e).courses v).Dist (K.real Grain.p)
      ((paint y.b w e).courses u) (y.b.hall.d ^ s 630 * |v-u|)

/-- From run to run the geometry, up to time motion,
is quite stable even in first derivatives. -/
def Loyal (y z : Brochure) : Prop :=
  ∀ w e v u t, ((paint y w e).courses v).Dist (K.real Grain.p)
    (((paint z w e).courses u).later t) (y.hall.d ^ s 630)

/-- Stronger for consecutive years. -/
def Smooth (y z : Brochure) : Prop :=
  ∀ w e v, ((paint y w e).courses v).Close (K.real Grain.p)
    ((paint z w e).courses v) (y.slip.x * y.slip.page.v 216)

/-- Criteria throughout. -/
structure Tour [Aperture] [Vista] (p : Province) : Prop where
  one {y : Stagebill} : y.OK p → Soiree y
  two {y z : Stagebill} : y.OK p → z.OK p → Loyal y.b z.b
  step {g : Ensemble} : g.OK p → g.pair → Smooth g.y.b g.z.b

/-! ## Providing the lease -/

namespace Soiree
variable {y : Stagebill} (a : Soiree y) (w : Copy) (e : Bool)
include a

variable [ArcTheory] [ElemTheory] [Drizzle.Theory]

theorem frame (v) : Framed ((paint y.b w e).mix v) (y.w + spinFee) :=
  (a.grand w e).frame v le_rfl

section
variable [Geod.ShootAPI] [Geod.LensTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem arm : Arm atelier y.b w e where
  cinch v := by
    rw [a.chart,a.half]
    exact (a.frame w e v).cinch _
  ready v := by rw [a.chart]; exact a.ready w e v
  link {v l} h := by
    rw [a.chart]
    exact (a.reads_year (a.grand w e) (v:=v) (l:=l) h).1
  lips h := by rw [a.chart]; exact a.lips w e h
  lifts := by
    rw [a.chart]
    exact ((a.grand w e).answers a.air.lifts).fst.mono fun _ k => band_field width_pos k
  wet := by
    unfold Studio.place
    rw [a.chart]
    intro t v z ht hz sky
    have k := (a.grand w e).wet ht (Court.of_band hz) sky
    exact ⟨k.hol,fun _ j => k.cost j⟩
  head h v := by
    rw [a.half]
    exact (a.frame w e v).head h _

theorem pair [Geod.MatchAPI] : PairedView atelier y.b w where
  arm e := a.arm w e
  aligned := by
    rw [a.half]
    dsimp only [weave,Palette.half]
    intro v i j _ _ h k d
    have q : i = j :=
      (a.frame w i v).hemisphere (a.frame w j v) (.inl h) (.inl k) d
    subst j
    exact (a.frame w i v).align (.inl h) (.inl k) d

end
end Soiree

namespace Swag
variable {y z : Stagebill} (a : Swag y) (b : Swag z)
include a b

theorem pose {e j i t s} (h : Sighting e j i t s) (w v u) :
    Pose ((paint y.b w e).mix v) ((paint z.b w j).mix u) i t s :=
  ⟨rfl,rfl,b.thin.trans a.thin.symm,rfl,a.spin_pos.ne',rfl,rfl,h⟩

theorem dupe {e j i t s} (eq : y.b.toTicket = z.b.toTicket)
    (h : Sighting e j i t s) (w v u) :
    Dupe ((paint y.b w e).mix v) ((paint z.b w j).mix u) i t s where
  toPose := a.pose b h w v u
  k := congrArg (fun x => (cloth x w false).k) eq.symm
  ν := congrArg (fun x => (cloth x w false).ν) eq.symm
  width := congrArg (fun x => (cloth x w false).w) eq.symm

end Swag

variable [ArcTheory] [ElemTheory] [Drizzle.Theory] [Geod.MatchAPI]

theorem Soiree.compare {y z : Stagebill} (a : Soiree y) (b : Soiree z)
    (l : Loyal y.b z.b) (w v u) :
    Compare atelier y.b z.b w v u where
  drift e t := by
    rw [a.chart,b.chart]
    exact l w e v u t
  follow := by
    unfold Studio.place
    rw [a.chart,b.chart]
    intro e j i t s _ h k fit
    exact (a.pose b.toSwag h w v u).follow
      ((a.grand w e).frame v (le_max_left ..)).toPrinted
      ((b.grand w j).frame u (le_max_right ..)).toPrinted
      (band_field width_pos k) fit
  tip := by
    unfold Studio.place
    rw [a.chart,a.half,b.half]
    intro e _ eq k fit
    unfold weave
    rw [←eq]
    exact (a.frame w e v).tip (b.frame w e u).toPrinted
      (congrArg (fun x => cloth x w e) eq.symm) (sheet_field width_pos k) fit _

theorem Tour.lease [Geod.ShootAPI] [Geod.LensTheory]
    [IntegrationTheory] [TransferTheory] [FilterTheory] [Aperture] [Vista]
    {p : Province} (h : Tour p) : Lease atelier p where
  pair y w := (h.one y).pair w
  compare y z := Soiree.compare (h.one y) (h.one z) (h.two y z)
  close hg hp := by
    rw [(h.one hg.y).chart, (h.one hg.z).chart]
    exact h.step hg hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
