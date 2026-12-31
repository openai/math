module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Chamber

/-!
# Single-lane measurements

Making, paying for, and normalizing orders; calculus of
the corresponding observations.

* `Order` and validity. Pay to acquire **one** column measurement.
  Normalize with a fixed jewel at the requested level; actual price
  adjusted for lane-specific drum rates, constant across cases.
* Such measurements give currency in the stage's bank. At each
  site we can pick a coupon; witnesses to its correctness will
  make it possible to apply stress tests in mask slots.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

open Filter Function

-- Group contract assumptions in these internal files.

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]
variable {y : Year} {ι : Type}

theorem step_pos (n) : 0 < Pen.Badge.step n := by
  unfold Pen.Badge.step; positivity

theorem step_exact (n) : ExactPrice 0 (Pen.Badge.step n) := by
  have he : Pen.Badge.step n = K.real (1 / (32 * ((n : ℝ)+1))) := by
    rw [map_div₀,map_mul,map_add,map_natCast,map_one,map_ofNat]
    rfl
  rw [he]
  exact .real (by positivity)

def jewel (r : ℝ) : KC := mon r

theorem jewel_exact (r) : ExactPrice r (jewel r) :=
  (ExactPrice.mon r).ofK

theorem jewel_ne (r) : jewel r ≠ 0 := (jewel_exact r).ne_zero

namespace Sleeve
variable {s : Pen.Staff} {u : Sleeve s ι} {f : View ι}

theorem Hired.scale {i ink} (hf : u.Hired i f ink) (z : KC) :
    u.Hired i (z • f) (z • ink) where
  here hv := congrArg (z * ·) (hf.here hv)
  support hn := hf.support (right_ne_zero_of_mul hn)
  lifts e := (LiftsOn.const z).mul (hf.lifts e)
  shift e x _ _ h := congrArg (z * ·) (hf.shift e x h)

theorem Clean.scale [ArcTheory] {b} (hf : u.Clean f) (hw : u.Wide b f) (z : KC) :
    u.Clean (z • f) := by
  intro r t ht hc hg
  change difZ (fun t => z * f r t) t 1 = _
  have hz := hf ht hc hg
  unfold dot at hz
  rw [(HolAt.const z).difZ_mul (hw.lineAt ht), difZ_const, hz]
  simp

end Sleeve

namespace Shop
open scoped Pen

variable (s : Shop y ι)

/-- Across-mask multiplier at unboosted frequency (excluding drums). -/
def factor : KC :=
  Pen.Badge.step (staff y).lanes * (s.mill.n : KC) ^ 2

theorem Live.factor {s : Shop y ι} (h : s.Live) :
    ExactPrice (-(2 * s.key.w 200000)) s.factor := by
  have hn : ExactPrice (-s.key.w 200000) s.mill.n :=
    (h.lic.setting _).toExactPrice.inv
  rw [← mul_neg, ← zero_add (2 * _)]
  apply ExactPrice.mul (step_exact _).ofK
  simpa using hn.ofK.pow 2

/-- A normalized waveform to purchase in a single lane. -/
structure Order (_s : Shop y ι) (b : Bool) where
  l : (staff y).Lane
  wave : View ι

namespace Order
variable {s} {b : Bool} (o : s.Order b)

/-- All coupons use a common normalization jewel at an order level.
Rate witnesses can depend on the lane, even at a fixed level. -/
structure Valid (k : ℕ) (r : ℝ) : Prop where
  live : s.Live
  steps : k < s.stage.steps
  level : s.stage.floor ≤ r
  permit : s.Open b
  lane : s.Lane b o.l
  booked : s.P k o.wave
  guarded : s.Guarded o.wave
  price : s.Paid (-s.key.w 1700) o.wave
  clean : b = true → s.Clean o.wave

def wage (i : ι) (j : WZ.Leaf b) : KC :=
  s.drum i o.l (s.e i) j.species (j.sign false)

def salary : KC :=
  Classical.epsilon (fun d => ExactPrice (s.rate b) d ∧ ∀ i, ∏ j, o.wage i j = d)

/-- Price adjusting the purchase. -/
def coin (r : ℝ) : KC := jewel r / (s.factor * o.salary)

/-- Activate the single lane. -/
def paint (r : ℝ) : Paint y ι :=
  Pi.single o.l (o.coin r • o.wave)

/-- Purchased measurement. -/
def pay (r : ℝ) : Banknote ι :=
  s.purchase b (o.paint r)

theorem paint_self (r) : o.paint r o.l = o.coin r • o.wave :=
  Pi.single_eq_same ..

theorem paint_blank (r) {j} (hj : j ≠ o.l) : o.paint r j = 0 :=
  Pi.single_eq_of_ne hj _

private theorem exact_prod {α : Type} (S : Finset α) (f : α → KC)
    {p} (h : ∀ i, ExactPrice p (f i)) : ExactPrice (S.card * p) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ExactPrice.one (A:=KC)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (h i).mul ih

variable {o} {k : ℕ} {r : ℝ}

namespace Valid
variable (v : o.Valid k r)
include v

theorem wage (j) : ∃ d, ExactPrice (s.p b) d ∧ ∀ i, o.wage i j = d :=
  v.live.set.wages _ v.permit _ v.lane j.species (j.sign false)
    (by rintro rfl; rfl) (by rintro rfl; simp [WZ.Leaf.sign])

theorem wage_ne (i j) : o.wage i j ≠ 0 := by
  obtain ⟨_,hd,e⟩ := v.wage j
  rw [e]; exact hd.ne_zero

theorem salary : ExactPrice (s.rate b) o.salary ∧ ∀ i, ∏ j, o.wage i j = o.salary := by
  unfold Order.salary
  apply Classical.epsilon_spec (p := fun d => ExactPrice (s.rate b) d ∧ ∀ i, ∏ j, o.wage i j = d)
  choose d hd e using v.wage
  refine ⟨∏ j, d j, ?_, fun i => Finset.prod_congr rfl fun j _ => e j i⟩
  have h := exact_prod Finset.univ d hd
  have g : (WZ.arity b : ℝ) * s.p b = s.rate b := by
    cases b <;> simp [WZ.arity, rate]
  rw [Finset.card_univ, Fintype.card_fin,g] at h
  exact h

theorem coin : ExactPrice (r - (-(2*s.key.w 200000) + s.rate b)) (o.coin r) :=
  (jewel_exact r).div (v.live.factor.mul v.salary.1)

theorem paid (i) : s.factor * ((∏ j, o.wage i j) * o.coin r) = jewel r := by
  rw [v.salary.2, Order.coin, ← mul_assoc, mul_div_cancel₀ _
    (mul_ne_zero v.live.factor.ne_zero v.salary.1.ne_zero)]

private theorem floor_price :
    s.floors b ≤ (r - (-(2*s.key.w 200000) + s.rate b)) + -s.key.w 1700 := by
  have h := v.level
  unfold Actor.Stage.floor at h; dsimp only [stage] at h
  unfold floors; penfee [h,s.toll_gap]

variable [ArcTheory]

theorem canPay : s.CanPay k b (o.paint r) where
  entries j := by
    by_cases hj : j = o.l
    · rw [hj, o.paint_self]
      exact (v.live.terrain v.steps.le).smul _ v.booked
    · rw [o.paint_blank _ hj]
      exact (v.live.terrain v.steps.le).zero
  price j _ _ ht := by
    by_cases hj : j = o.l
    · rw [hj, o.paint_self]
      exact (v.coin.price.mul (v.price ht)).mono v.floor_price
    · rw [o.paint_blank _ hj]; exact .zero
  guard j _ _ ht hc := by
    by_cases hj : j = o.l
    · rw [hj, o.paint_self, Pi.smul_apply, Pi.smul_apply, v.guarded ht hc, smul_zero]
    · rw [o.paint_blank _ hj]; rfl
  clean j h := by
    by_cases hj : j = o.l
    · rw [hj, o.paint_self]
      exact (v.clean h).scale ((v.live.terrain v.steps.le).wide v.booked) _
    · rw [o.paint_blank _ hj]; exact Sleeve.clean_zero
  blank j hj := o.paint_blank _ (by rintro rfl; exact hj v.lane)

variable [Stave.Theory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]

theorem can : s.Can (k+1) (o.pay r) :=
  v.live.can_purchase v.steps v.permit v.canPay

theorem can_neg : s.Can (k+1) (-o.pay r) :=
  v.live.can_neg_purchase v.steps v.permit v.canPay

end Valid

/-! ## Fix a reading at a site

No coherence is needed across sites. Even when observing derivatives,
one fixed coupon serves across the chamber, since this is at one case
and one tile clock shift.
-/

variable (o)

/-- A reading of the measurement at a site. -/
structure Reading (_o : s.Order b) (x : Site ι) where
  ink : Pen.Ink K KC
  c : WZ.Coupon (s.slip b x.1.i (s.clock x.1) ink)

instance (x : Site ι) : Nonempty (o.Reading x) := ⟨⟨0,⟨0⟩⟩⟩

variable {x : Site ι}

def vouches (r : ℝ) (w : o.Reading x) : Prop :=
  s.Posted (s.ticket b) x.1.i (o.paint r) w.ink ∧ w.c.Good ∧
    w.c.vac = s.buy b (o.paint r) x.1.i (s.clock x.1)

def reading (r : ℝ) (x : Site ι) : o.Reading x :=
  Classical.epsilon (o.vouches r)

def ink (r : ℝ) (x : Site ι) := (o.reading r x).ink

abbrev slip (r : ℝ) (x : Site ι) :=
  s.slip b x.1.i (s.clock x.1) (o.ink r x)

def coupon (r : ℝ) (x : Site ι) : WZ.Coupon (o.slip r x) :=
  (o.reading r x).c

/-- Normalized ink, positive stamp. -/
def code (r : ℝ) (x : Site ι) : Bool → K × K4 → KC :=
  (o.coin r)⁻¹ • fun e => o.ink r x o.l e false

namespace Valid
variable [ArcTheory] {o} (v : o.Valid k r)
include v

theorem reading (x) : o.vouches r (o.reading r x) := by
  apply Classical.epsilon_spec
  obtain ⟨ink,p,c,g,f⟩ := v.live.bank.show_receipt (v.live.cap v.steps.le)
    v.permit v.canPay x.1.i (s.clock x.1)
  exact ⟨⟨ink,c⟩,p,g,f⟩

theorem posted (x) :
    s.Posted (s.ticket b) x.1.i (o.paint r) (o.ink r x) :=
  (v.reading x).1

theorem coupon (x) : (o.coupon r x).Good :=
  (v.reading x).2.1

theorem hop (x z) :
    o.pay r (s.hop x.1 z) = ((s.chart x.1).boostFrame z).charge
      ((o.coupon r x).vac ((s.chart x.1).hit z)) := by
  have e : (o.coupon r x).vac = _ := (v.reading x).2.2
  rw [e]; exact s.cost_hop ..

theorem blank (x) (j) (hj : (staff y).batch j = s.ticket b)
    (hn : j ≠ o.l) (e) : o.ink r x j e false = 0 :=
  funext fun q => (v.posted x j hj).zero (o.paint_blank _ hn) e q

theorem ink_coin (x e) : o.ink r x o.l e false = o.coin r • o.code r x e :=
  (smul_inv_smul₀ v.coin.ne_zero _).symm

theorem hired (x) : s.Hired x.1.i o.wave (o.code r x) := by
  have h := (v.posted x o.l v.lane.1).scale (o.coin r)⁻¹
  rw [o.paint_self, inv_smul_smul₀ v.coin.ne_zero] at h
  exact h

theorem code_price (x e q) : Price (-s.key.w 1999) (o.code r x e q) :=
  ((v.hired x).price v.price e q).mono (by penfee [])

end Valid
end Order

/-! ## Calculus of observations

Use width in the **same** chamber to commute lane stress
readings with ruling derivatives and divergences. To assemble,
we need additivity at a site for the actual readings demanded
of the bank.
-/

variable [Stave.Theory] [ArcTheory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]
variable {k : ℕ} {x : Site ι} {r : ℝ} {T T' : Banknote ι}

open EE.Spot

theorem stress_add (T T' x) :
    s.stage.stress (T + T') x = s.stage.stress T x + s.stage.stress T' x := by
  simp only [Actor.Stage.stress, Pi.add_apply, mul_add, add_mul]

theorem tx_zero (r x) : s.stage.Tx r 0 0 x where
  divergence := by
    have g : s.stage.divergence 0 x = 0 := (divDen_linear ..).zero _
    rw [g]; exact .zero
  stress := by
    rw [Actor.Stage.stress,Pi.zero_apply,mul_zero,zero_mul]; exact .zero
  trace := by
    rw [Actor.Stage.trace,Pi.zero_apply,EE.pair_zero]; exact .zero
  turn := by
    refine ⟨0, ?_⟩
    simp [Actor.Stage.turn,Actor.dot,Actor.Stage.stress]
    exact Price.zero

private theorem axis_hol (t : K) : Hol Actor.axis (disc s.stage.w t) :=
  hol_pi_iff.mpr fun i => by
    fin_cases i
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.const 0
    · exact Hol.id

variable {s}

theorem axis_wide {X} [Arcs X] {f : Site ι → X} (p : s.stage.Wide f)
    (hx : x ∈ s.stage.D) : Hol (fun t => f (x.1,t)) (disc s.stage.w x.2) :=
  ((p x hx).comp (s.axis_hol _) (fun _ => s.rect_axis)).congr
    fun t _ => congrArg f (s.hop_axis _ t)

namespace Live
variable (h : s.Live)
include h

theorem m_wide : s.stage.Wide s.stage.m :=
  fun _ hx => (((h.chart_valid hx).model.hol (h.lit hx)).mono h.strip).cmat.congr
    fun _ hz => (h.model (h.stable _ hx hz)).symm

theorem stress_wide (p : s.stage.Wide T) : s.stage.Wide (s.stage.stress T) :=
  fun _ hx => ((h.m_wide _ hx).matMulZ (p _ hx)).matMulZ (h.m_wide _ hx)

theorem stress_nice (p : s.stage.Wide T) (hx : x ∈ s.stage.D) (i j) :
    HolAt (fun t => s.stage.stress T (x.1,t) i j) x.2 :=
  ((axis_wide (h.stress_wide p) hx).entryZ i j).at_disc (by simp)

theorem turn_add (p : s.stage.Wide T) (q : s.stage.Wide T') (hx : x ∈ s.stage.D) :
    s.stage.turn (T + T') x = s.stage.turn T x + s.stage.turn T' x := by
  ext i j : 1
  simp only [Matrix.add_apply,Actor.Stage.turn, Matrix.of_apply,Actor.dot,s.stress_add]
  exact (h.stress_nice p hx _ _).difZ_add (h.stress_nice q hx _ _) 1

omit h in
theorem divergence_sub (p : s.stage.Wide T) (q : s.stage.Wide T') (hx : x ∈ s.stage.D) :
    s.stage.divergence (T - T') x = s.stage.divergence T x - s.stage.divergence T' x :=
  (divDen_linear _).sub (nice p hx) (nice q hx)

theorem tx_add (p : s.stage.Wide T) (q : s.stage.Wide T') (hx : x ∈ s.stage.D)
    {c d} (t : s.stage.Tx r c T x) (u : s.stage.Tx r d T' x) :
    s.stage.Tx r (c+d) (T+T') x where
  divergence := by
    have g : s.stage.divergence (T+T') x = _ :=
      (divDen_linear _).add (nice p hx) (nice q hx)
    rw [g]; exact t.divergence.add u.divergence
  stress := by rw [s.stress_add]; exact t.stress.add u.stress
  trace := by
    rw [Actor.Stage.trace,Pi.add_apply,EE.pair_add]; exact t.trace.add u.trace
  turn := by
    obtain ⟨a,ha⟩ := t.turn
    obtain ⟨b,hb⟩ := u.turn
    refine ⟨a+b, ?_⟩
    rw [h.turn_add p q hx,add_smul,add_sub_add_comm,add_sub_add_comm]
    exact ha.add hb

theorem tx_sum (hk : k ≤ s.stage.steps) (hx : x ∈ s.stage.D) {α : Type*}
    {S : Finset α} {c : α → Actor.Mat 2} {a : α → Banknote ι}
    (p : ∀ i ∈ S, s.Can k (a i))
    (t : ∀ i ∈ S, s.stage.Tx r (c i) (a i) x) :
    s.stage.Tx r (∑ i ∈ S, c i) (∑ i ∈ S, a i) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact s.tx_zero r x
  | insert i S hi ih =>
    rw [Finset.forall_mem_insert] at p t
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.tx_add (h.wide_can hk p.1) (h.wide_can hk (h.can_sum hk p.2))
      hx t.1 (ih p.2 t.2)

end Live

/-- Change a screen target, modulo Q. -/
theorem tx_change {c d} (t : s.stage.Tx r c T x) {z : KC}
    (p : Price (r+100*s.stage.gain) (c - d - z • s.stage.Q x)) :
    s.stage.Tx r d T x :=
  { t with
    turn := by
      obtain ⟨w,h⟩ := t.turn
      refine ⟨w+z, ?_⟩
      rw [add_smul, ← sub_add_sub_cancel (s.stage.turn T x) c d,add_sub_add_comm]
      exact h.add p }

/-! ## Screen basis reduction -/

open Pen.Print

/-- Write the screen column at unit normalized scale, one basis
matrix at a time. -/
def Stripe (s : Shop y ι) (k : ℕ) (r : ℝ) (d : Fin 4) (f : View ι) : Prop :=
  ∃ T, s.Can (k+1) T ∧ ∀ x ∈ s.stage.U 0,
    s.stage.Tx r ((jewel r * uncurry f x) • offset 1 d) T x

private theorem basis (c : Actor.Mat 2) (h : c.IsSymm) :
    c 0 0 • offset 1 1 + c 1 1 • offset 1 2 + c 0 1 • offset 1 3 = c := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp +decide [offset]
  exact h.apply ..

namespace Live
variable (h : s.Live)
include h

private theorem stripe_entry (hk : k ≤ s.stage.steps)
    (single : ∀ d f, s.P k f → s.Paid 0 f → s.Stripe k r d f)
    {f} (hf : s.P k f) (hp : s.Paid r f) (d) :
    ∃ T, s.Can (k+1) T ∧ ∀ x ∈ s.stage.U 0,
      s.stage.Tx r (uncurry f x • offset 1 d) T x := by
  obtain ⟨T,m,p⟩ := single d _ ((h.terrain hk).smul (jewel r)⁻¹ hf)
    (fun _ _ ht => ((jewel_exact r).inv.price.mul (hp ht)).mono (by simp))
  refine ⟨T,m,fun x hx => ?_⟩
  have g := p x hx
  change s.stage.Tx r ((jewel r * ((jewel r)⁻¹ * _)) • _) _ _ at g
  rw [mul_inv_cancel_left₀ (jewel_ne r)] at g
  exact g

theorem transaction (hk : k < s.stage.steps)
    (single : ∀ d f, s.P k f → s.Paid 0 f → s.Stripe k r d f)
    (c : Site ι → Actor.Mat 2) (m : s.stage.PMat k c)
    (e : Actor.SymmOn c s.stage.D) (p : ∀ x ∈ s.stage.D, Price r (c x)) :
    ∃ T, s.Can (k+1) T ∧ ∀ x ∈ s.stage.U 0, s.stage.Tx r (c x) T x := by
  have get (i j) := h.stripe_entry hk.le single
    (f:=curry (fun x => c x i j)) (m i j) (fun _ _ ht => (p _ ht).entry _ _)
  obtain ⟨A,a,u⟩ := get 0 0 1
  obtain ⟨B,b,v⟩ := get 1 1 2
  obtain ⟨C,d,w⟩ := get 0 1 3
  have ab := h.can_add hk a b
  refine ⟨_,h.can_add hk ab d, fun x hx => ?_⟩
  rw [← basis _ (e x hx.1)]
  exact h.tx_add (h.wide_can hk ab) (h.wide_can hk d) hx.1
    (h.tx_add (h.wide_can hk a) (h.wide_can hk b) hx.1 (u x hx) (v x hx))
    (w x hx)

end Live

/-! ## Physical lane layout -/

variable (s)

def soloLane (i : Fin 6) : (staff y).Lane :=
  lane y.menu (s.batch true) (.solo i)

def txLane (d : Fin 4) (p : Pols) : (staff y).Lane :=
  lane y.menu (s.batch false) (.phys d p)

theorem lane_solo (i) : s.Lane true (s.soloLane i) :=
  ⟨batch_lane .., by erw [soloLane, shape_lane]; trivial⟩

theorem lane_tx (d p) : s.Lane false (s.txLane d p) :=
  ⟨batch_lane .., by erw [txLane, shape_lane]; trivial⟩

namespace Live
variable {s} (h : s.Live)
include h

theorem soloPaint (a i) :
    (s.snap a).mill.paint (s.soloLane i) = Pen.Print.soloPaint i := by
  rw [h.mill]; exact paint_lane ..

theorem txPaint (a d p) :
    (s.snap a).mill.paint (s.txLane d p) =
      txnPaint s.mill.ζ 0 0 (offset (s.knobs 150) d) false p := by
  rw [h.mill]; exact paint_lane ..

end Live

theorem iso_cast (i j) : ((iso i j : K) : KC) = iso i j := by
  fin_cases i <;> fin_cases j <;> simp [iso]

/-! ## What to order at a solo lane

Pay with reciprocal calibration constant. The guard cut is supported
on the right region even off the apron of accuracy. Through
sufficiently high canvas the normalized order reads out exactly.
-/

/-- Isolated request. -/
structure Tune (_s : Shop y ι) where
  j : ℕ
  i : Fin 6
  r : ℝ
  f : Actor.Accent (Ray ι)

namespace Tune
variable {s} (u : s.Tune)

/-- Asking for a preset isolated response. -/
structure Asked (k : ℕ) : Prop where
  live : s.Live
  beacon : ExactPrice 0 Program.beacon
  enable : s.useIso = true
  steps : k < s.stage.steps
  level : s.stage.floor ≤ u.r
  booked : s.stage.P k u.f
  paid : ∀ x ∈ s.stage.D, Price u.r (u.f x)
  still : Actor.StillOn u.f (s.stage.W u.j)

def key : KC := jewel u.r * (-2 * (Program.beacon : KC))

def order : s.Order true where
  l := s.soloLane u.i
  wave := curry (u.key⁻¹ • (s.guard * u.f))

theorem off (hc : 0.4 ≤ s.canvas x.1 x.2) :
    u.order.wave x.1 x.2 = u.key⁻¹ * u.f x := by
  change u.key⁻¹ * (s.guard x * _) = _
  rw [guard_one hc,one_mul]

namespace Asked
variable {u} (q : u.Asked k)
include q

theorem key : ExactPrice u.r u.key := by
  have two : ExactPrice 0 (2 : KC) := by
    convert (ExactPrice.real (c:=2) (by norm_num)).ofK using 1; norm_num [map_ofNat]
  simpa only [Tune.key,add_zero] using (jewel_exact u.r).mul (two.neg.mul q.beacon.ofK)

theorem reads (hx : x ∈ s.stage.U 0) :
    jewel u.r * (-2 * ((Program.beacon : KC) * u.order.wave x.1 x.2)) = u.f x := by
  rw [← mul_assoc (-2 : KC), ← mul_assoc, u.off hx.2.lower]
  exact mul_inv_cancel_left₀ q.key.ne_zero _

theorem quiet (hx : x ∈ s.stage.D) (hc : 0.4 ≤ s.canvas x.1 x.2)
    (hq : Actor.dot u.f x = 0) : dot u.order.wave x.1 x.2 = 0 := by
  have he : u.order.wave x.1 =ᶠ[nhdsZ x.2] fun t => u.key⁻¹ * u.f (x.1,t) := by
    refine (q.live.guard_hood hx hc).mono fun t ht => ?_
    change u.key⁻¹ * (s.guard (x.1,t) * _) = _
    rw [ht.2,one_mul]
  have g := axis_wide ((q.live.narrow q.steps.le).wide q.booked) hx
  unfold Actor.dot at hq
  rw [dot,difZ_congr he,
    (HolAt.const _).difZ_mul (g.at_disc (by simp)), difZ_const, hq]; simp

theorem price : s.Paid 0 u.order.wave := by
  intro a t ht
  exact (q.key.inv.price.mul ((s.guard_price (a,t)).mul (q.paid _ ht))).mono (by simp)

theorem valid : u.order.Valid k u.r where
  live := q.live
  steps := q.steps
  level := q.level
  permit := open_iso q.enable
  lane := s.lane_solo u.i
  booked := (q.live.terrain q.steps.le).smul u.key⁻¹
    (q.live.guard_acts q.steps.le (f:=curry u.f) q.booked)
  guarded a t _ hc := by
    change u.key⁻¹ * (s.guard (a,t) * _) = _
    rw [guard_zero hc,zero_mul,mul_zero]
  price _ _ ht := (q.price ht).mono (by penfee [])
  clean _ a t ht hc g := q.quiet (x:=(a,t)) ht hc (q.still (a,t) ⟨ht,.enough g⟩)

end Asked
end Tune
end Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
