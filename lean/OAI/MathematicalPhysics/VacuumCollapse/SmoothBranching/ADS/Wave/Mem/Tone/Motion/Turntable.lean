module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion.Tower
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.ToneDeck
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Routing on the two charts

Reflecting proof, ADS hcell.

* Horizontal traversal `yaw`, using the bridge solve twice to
  arrange corners at fixed rotation speed.
* Vertical traversal `loft`, with matching between the charts.
* Combined path `tape`, parametrized by a clock comparable to the sine,
  with end, taper, level step, arc delay etc properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra WGeo Hart Tine Twin

variable [Request] [Design] [Book] [Block] [Loom] [Prime] [RimTheory]
variable [Limit] [Selection] [Hart.Theory] [Stages]
variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
variable [GenericTheory] [ElemTheory] [KmanTheory]

-- Uniform parameters on this internal namespace

set_option linter.unusedSectionVars false

/-! ## Ports -/

def width (q : Port) : Width := ⟨q.ell,q.ts⟩

theorem widths {q : Port} (h : q.Admits) : (width q).Good := ⟨q.c,q.vert,h⟩

abbrev East (q : Port) := q.Admits ∧ q.vert = 0
abbrev North (q : Port) := q.Admits ∧ q.vert = 1

theorem split {q : Port} (h : q.Admits) : East q ∨ North q :=
  h.pitch.symm.imp (fun k => ⟨h,k.1⟩) (fun k => ⟨h,k.1⟩)

namespace North
variable {q : Port} (h : North q)
include h

theorem bounds : q.c ∈ Set.Icc (1/2) 1 :=
  (h.1.pitch.resolve_right (fun j => one_ne_zero (h.2.symm.trans j.1))).2

theorem pos : 0 < q.c := lt_of_lt_of_le (by norm_num) h.bounds.1

theorem circle : q.rise^2 + q.c^2 = 1 := by
  rw [Port.rise,K.sq_sqrt, sub_add_cancel]
  nlinarith only [h.bounds.2,h.pos]

theorem rise : q.rise ∈ Set.Icc 0 0.87 :=
  ⟨K.sqrt_nonneg _, by nlinarith only [h.circle,h.bounds.1]⟩
end North

/-- Small proportion to mix into the traversal for landing at exactly the
desired cosine at zero controls. -/
def chip (q : Port) := P*q.c/q.rise

namespace East
variable {q : Port} (h : East q)
include h

theorem bounds : q.c ∈ Set.Icc (mon 5) (7/10) :=
  (h.1.pitch.resolve_left (fun j => one_ne_zero (j.1.symm.trans h.2))).2

theorem pos : 0 < q.c := (mon_pos 5).trans_le h.bounds.1

theorem circle : q.rise^2 + q.c^2 = 1 := by
  rw [Port.rise,K.sq_sqrt, sub_add_cancel]
  nlinarith only [h.bounds.2,h.pos]

theorem rise : q.rise ∈ Set.Icc 0.7 1 := by
  have : 0 ≤ q.rise := K.sqrt_nonneg _
  constructor <;> nlinarith only [this,h.circle,h.bounds.2,h.pos]

theorem rising : 0 < q.rise := lt_of_lt_of_le (by norm_num) h.rise.1
theorem same : q.rise ≐ₖ 1 := kSqueeze h.rise

theorem chip_pos : 0 < chip q := div_pos (mul_pos Ppos h.pos) h.rising

theorem chip_small : chip q ≤ 1e-10 := by
  apply (div_le_iff₀ h.rising).mpr
  exact mul_le_mul Psmall (h.bounds.2.trans ((by norm_num : (7:K)/10 ≤ 0.7).trans h.rise.1))
    h.pos.le (by norm_num)

theorem low : Low 6 (chip q) := by
  have v : Low 5 q.c := (ExactPrice.mon 5).low.of_abs_le (by
    rw [abs_of_pos (mon_pos _), abs_of_pos h.pos]; exact h.bounds.1)
  exact ((Psame.priceu.low.mul v).div h.same.1.priceu h.rising.ne').mono (by norm_num)

end East

/-! ## All through this traversal -/

variable {A R : Type} [Reps A R] {U : Set A}
variable {k : Play}

/-- Properties both on the tape (u=0) and along the little excursions from
it used to generate the corners (u small). `w` held fixed. -/
structure Knot (k : Play) (b : Width) (σ w : K) (u : K × K) (y : Reel) : Prop where
  reach : y.Reach
  ell : y.ell = b.ell
  ts : y.ts = b.ts
  mass : y.σ = σ
  rotation : y.w = w
  pos : 0 < y.w
  low : Low 6 y.w
  bound : y.ζ ≲ₖ 1
  balance : k.Balances u y

theorem knot_T (v : k.Valid) {p} (g : Tower.Good p) :
    Knot k p.b p.σ V p.u (k.T p) := by
  have w := Tower.wide (v.boxT g)
  exact ⟨g.reach w,rfl,rfl,rfl,rfl,mon_pos _,(ExactPrice.mon vmax).low.mono
    (by unfold vmax; price []), (show (k.T p).ζ = (k.tw p).2 from g.width.untune _).symm ▸ w.2,
    v.balancesT g⟩

theorem knot_B (v : k.Valid) {p} (g : Bridge.Good p) :
    Knot k p.b p.σ (k.B p).w p.u (k.B p) := by
  have w := Bridge.wide (v.boxB g)
  have e := g.spot w
  have c : (k.B p).ζ = (p.spot (k.br p)).ζ := e.width.untune _
  exact ⟨e.reach,rfl,rfl,rfl,rfl,g.wpos w,g.low_w w,c.symm ▸ e.ζ,v.balancesB g⟩

theorem finish_T (v : k.Valid) {p} (g : Tower.Good p) (vert) :
    (k.T p).Finish vert :=
  ⟨(knot_T v g).bound, .inl ⟨rfl,g.cosine,g.imbal (Tower.wide (v.boxT g))⟩⟩

/-- We can dock at any vertical tilt suitable for the Tower height if
already in balance in the Tower's regime. -/
theorem dock (v : k.Valid) {x : Spot} {u} (d : x.Good) (h : Price 100 u)
    (e : k.Balances u x.cell) (m : x.M = V) (w : x.w = V)
    (s : x.s ∈ Tower.height) (c : 0 ≤ x.c) :
    k.T ⟨x.b,x.σ,x.s,u⟩ = x.cell := by
  let p : Tower := ⟨x.b,x.σ,x.s,u⟩
  have g : p.Good := ⟨d.width,d.σ,s,h⟩
  let z := (x.cell.j / Tower.J,x.ζ)
  have jp : 0 < Tower.J := mon_pos _
  have hz : Tower.Wide z := by
    have t : 1 ≤ x.M * Tower.J := by
      rw [m,V,Tower.J,← mon_add,← mon_zero]
      exact mon_strictAnti.antitone (by unfold vmax; price [])
    refine ⟨?_,d.ζ⟩
    change x.J / x.M / Tower.J ≲ₖ 1
    rw [div_div]
    exact d.J.1.divu (.of_le zero_le_one t)
  have f : p.cell z = x.cell := by
    have cc : p.c = x.c := by
      change K.sqrt (1-x.s^2) = _
      rw [show 1-x.s^2 = x.c^2 by linear_combination -x.circle, K.sqrt_sq c]
    unfold Tower.cell
    rw [cc,show z.1 * Tower.J = x.cell.j from div_mul_cancel₀ _ jp.ne', ← w]
    rfl
  have i := v.uniqueT g hz x.spos.ne' (by rw [f]; exact e)
  rw [i] at f
  exact f

theorem finish_B {x : Spot} (g : x.Good)
    (s : 0.2 ≤ x.s) (m : x.M = x.b.S) (qr : x.Q / x.R ∈ Set.Icc 0 2) :
    x.cell.Finish 0 := by
  have a : x.a = 1 := by rw [Spot.a,m,div_self g.width.pos.ne']
  have j0 : 0 ≤ x.J := mul_nonneg g.dpos.le g.Rpos.le
  have j1 : x.J ≤ 3*50000 := mul_le_mul g.d.2 g.R.2 g.Rpos.le (by norm_num)
  have h : x.h ≤ 1e7 := by
    rw [Spot.h,a]
    have i := (le_abs_self _).trans x.unit_c
    have b := mul_le_mul_of_nonneg_left i qr.1
    linarith only [b,qr.2,j1]
  have z : x.cell.ζ = x.ζ := g.width.untune _
  have k : x.cell.k / K.sqrt x.cell.Λ = x.h := by
    rw [g.k]; change x.M*x.h/x.b.S = _
    rw [m,mul_div_cancel_left₀ _ g.width.pos.ne']
  refine ⟨by rw [z]; exact g.ζ, .inr ⟨rfl,s,?_,?_,?_⟩⟩
  · rw [k]; exact ⟨le_trans (by norm_num) g.min_h,h⟩
  · rw [g.jk, abs_of_nonneg (mul_nonneg j0 g.hpos.le)]
    exact (mul_le_mul j1 h g.hpos.le (by norm_num)).trans (by norm_num)
  · change |x.M * (x.Q/x.R)| ≤ 1e7 * x.b.S
    rw [abs_of_nonneg (mul_nonneg g.Mpos.le qr.1),mul_comm,m]
    exact mul_le_mul_of_nonneg_right (qr.2.trans (by norm_num)) g.width.pos.le

/-! ## Freezing rotation speed off center -/

namespace Bridge
variable (p : Bridge)

def lock (z : K × K) := p.r + (p.m / p.σ) / z.2

def freeze (k : Play) (u : K × K) : Bridge :=
  {p with r := p.lock (k.br p), m := 0, u := u}

structure Tight : Prop extends Good p where
  room : p.r ≤ 1

namespace Tight
variable {p} (g : p.Tight)
include g

theorem lock_eq {z} (w : Wide z) :
    p.lock z * z.2 = (p.spot z).Q := by
  rw [lock,add_mul,div_mul_cancel₀ _ (show z.2 ≠ 0 from (g.spot w).Rpos.ne')]
  rfl

theorem ratio {z} (w : Wide z) :
    (p.spot z).Q / (p.spot z).R = p.lock z :=
  (div_eq_iff (g.spot w).Rpos.ne').mpr (g.lock_eq w).symm

theorem le {z} (w : Wide z) : p.r ≤ p.lock z :=
  le_add_of_nonneg_right
    (div_nonneg (div_nonneg g.m.1 g.σpos.le) (g.spot w).Rpos.le)

theorem range {z} (w : Wide z) : p.lock z ∈ Set.Icc 0 2 := by
  refine ⟨g.r.1.trans (g.le w), ?_⟩
  have m : p.m / p.σ ≤ z.2 := by
    apply (div_le_iff₀ g.σpos).mpr
    exact g.m.2.trans (le_trans (by norm_num)
      (mul_le_mul w.2.1 g.σ.1 (by norm_num) (g.spot w).Rpos.le))
  exact (add_le_add g.room ((div_le_one (g.spot w).Rpos).mpr m)).trans (by norm_num)

variable (v : k.Valid) {u : K × K}
include v

theorem freeze (a : Price 100 u) : Good (p.freeze k u) := by
  have w := wide (v.boxB g.toGood)
  refine { g.toGood with
    r := g.range w, m := ⟨le_rfl,(by norm_num : (0:K) ≤ 1e-6)⟩, u := a
    split := g.split.imp id (fun h => h.trans (g.le w))
    low := ?_ }
  change Low _ (p.lock _ + 0)
  rw [add_zero,← g.ratio w]
  exact ((g.Qlow w).div (g.spot w).Rsame.1.priceu (g.spot w).Rpos.ne').mono (by norm_num)

theorem center : k.B (p.freeze k p.u) = k.B p := by
  let q := p.freeze k p.u
  have hz := v.boxB g.toGood
  have d : q.spot (k.br p) = p.spot (k.br p) := by
    unfold spot
    change Spot.mk p.b p.M p.σ (p.lock (k.br p)*(k.br p).2+0/p.σ) _ _ = _
    rw [zero_div,add_zero,g.lock_eq (wide hz)]
    rfl
  have e : k.br p = k.br q :=
    (v.uniqueB (g.freeze v g.u) hz).mp (by rw [d]; exact v.balancesB g.toGood)
  change (q.spot (k.br q)).cell = _
  rw [← e,d]
  rfl

theorem rotation (a : Price 100 u) :
    (k.B (p.freeze k u)).w = p.M*p.lock (k.br p) := by
  have h := g.freeze v a
  let R := (k.br (p.freeze k u)).2
  have r : R ≠ 0 := (h.spot (wide (v.boxB h))).Rpos.ne'
  change p.M * ((p.lock (k.br p)*R+0/p.σ)/R) = _
  rw [zero_div,add_zero,mul_div_cancel_right₀ _ r]

end Tight

theorem Joint.freeze {x : A → Bridge} {u : A → K × K} (l : Joint x U)
    (v : k.Valid) (a : LiftsOn u U) (d : ∀ t ∈ U, Good ((x t).freeze k (u t))) :
    Joint (fun t => (x t).freeze k (u t)) U :=
  { l with
    good := d
    r := l.r.add ((l.m.div l.σ (fun t ht => (l.good t ht).σpos.ne')).div
      (v.bridge.liftRoot l).snd (fun t ht =>
        ((l.good t ht).spot (wide (v.boxB (l.good t ht)))).Rpos.ne'))
    m := .const 0
    u := a }

theorem Film.frozen {x : K → Bridge} {u : K → K × K} (f : Film x)
    (v : k.Valid) (a : Arc u)
    (d : ∀ t ∈ delta, Good ((x t).freeze k (u t))) :
    Delay 64 (fun t => k.B ((x t).freeze k (u t))) := by
  rw [show (64:ℝ) = 22+42 by norm_num]
  apply Delay.accumulate
  apply v.bridge.delay
  have l : 0 ≤ (22:ℝ) := by norm_num
  have h := f.shrink l
  have r (t) (ht : t ∈ delta) : (k.br (x (mon 22*t))).2 ≐ₖ 1 :=
    ((h.good t ht).spot (wide (v.boxB (h.good t ht)))).Rsame
  exact
    { h with
      good := fun _ ht => d _ (Delay.mem l ht)
      m := .const 0
      u := (Delay.of_arc a l).arc
      r := h.r.add ((h.m.div h.σ (fun t ht => (h.good t ht).σsame.1.priceu)
        (h.good 0 zero_mem_delta).σsame.priceu.low).div (v.bridge.delayRoot f).arc.snd
        (fun t ht => (r t ht).1.priceu) (r 0 zero_mem_delta).priceu.low) }

end Bridge

/-! ## Yaw down from high rotation to horizontal endpoint -/

abbrev dial := Set.Icc (0:K) 1

def zoom (b : Width) (r : K) :=
  b.S + K.smoothTransition (2*r-1) * (V-b.S)

/-- Central bridge at yaw position `r`. High rotation at 1; endpoint at 0. -/
def hub (q : Port) (r σ : K) : Bridge :=
  ⟨width q,zoom (width q) r,σ,r,(1-r)*chip q,0⟩

def yaw (k : Play) (q : Port) (r σ : K) (u : K × K) :=
  k.B ((hub q r σ).freeze k u)

theorem zoom_min (b : Width) {r : K} (l : r ≤ 0.5) : zoom b r = b.S := by
  rw [zoom,K.smoothTransition.zero_of_nonpos (by linarith only [l]),zero_mul,add_zero]

theorem zoom_max (b : Width) : zoom b 1 = V := by
  rw [zoom,K.smoothTransition.one_of_one_le (by norm_num),one_mul,add_sub_cancel]

namespace East
variable {q : Port} (a : East q) {r σ : K}
include a

theorem tight (hr : r ∈ dial) (hσ : σ ∈ lake.seg) :
    (hub q r σ).Tight := by
  have g := widths a.1
  have i : (width q).S ≤ V :=
    (le_abs_self _).trans ((Width.Good.versusV.lt).le.trans (abs_of_pos (mon_pos _)).le)
  have f : (width q).S ≤ zoom (width q) r :=
    le_add_of_nonneg_right (mul_nonneg (K.smoothTransition.nonneg _) (sub_nonneg.mpr i))
  have e : zoom (width q) r ≤ V := by
    simpa [zoom] using add_le_add_right
      (mul_le_mul_of_nonneg_right (K.smoothTransition.le_one (2*r-1)) (sub_nonneg.mpr i))
      (width q).S
  have m : (1-r)*chip q ≤ chip q :=
    mul_le_of_le_one_left a.chip_pos.le (sub_le_self _ hr.1)
  refine
    { width := g, min := f, speed := ?_, σ := lake_masses hσ
      r := ⟨hr.1,hr.2.trans (by norm_num)⟩
      m := ⟨mul_nonneg (sub_nonneg.mpr hr.2) a.chip_pos.le,
        m.trans (a.chip_small.trans (by norm_num))⟩
      low := a.low.of_abs_le ?_, split := ?_, u := Price.zero, room := hr.2 }
  · exact price_iff_kbound.mpr (.of_le (g.pos.le.trans f) e)
  · rw [abs_of_pos a.chip_pos]
    apply le_trans _ (le_abs_self _)
    change _ ≤ r+(1-r)*chip q
    have := mul_le_of_le_one_right hr.1 (a.chip_small.trans (by norm_num : (1e-10:K) ≤ 1))
    linarith only [this]
  · rcases le_total r 0.5 with l|l
    · left
      change _ ≤ (width q).S / zoom _ _
      rw [zoom_min _ l,div_self g.pos.ne']; norm_num
    · exact .inr l

omit a in
private theorem angle {s t c d : K} (ht : 0 < t) (hs : 0 ≤ s) (cd : 0 ≤ c)
    (p : s^2+c^2=1) (q' : t^2+d^2=1)
    (h : d*s ≤ c*t) : d ≤ c := by
  by_contra! n
  have : c^2 ≤ d^2 := pow_le_pow_left₀ cd n.le 2
  have ts : t ≤ s := (sq_le_sq₀ ht.le hs).mp (by linarith only [this,p,q'])
  exact (not_lt_of_ge h) ((mul_lt_mul_of_pos_right n ht).trans_le
    (mul_le_mul_of_nonneg_left ts (cd.trans n.le)))

variable (v : k.Valid) {u : K × K}
include v

theorem center (hr : r ∈ dial) (hσ : σ ∈ lake.seg) :
    yaw k q r σ 0 = k.B (hub q r σ) :=
  (a.tight hr hσ).center v

theorem pitch (hr : r ∈ dial) (hσ : σ ∈ lake.seg) :
    let y := yaw k q r σ 0
    q.c ≤ y.c ∧ (r = 0 → y.c = q.c ∧ y.Finish q.vert) := by
  rw [a.center v hr hσ]
  let p := hub q r σ
  let x := p.spot (k.br p)
  change q.c ≤ x.c ∧ (r = 0 → x.c = q.c ∧ x.cell.Finish q.vert)
  have g : p.Tight := a.tight hr hσ
  have w := Bridge.wide (v.boxB g.toGood)
  have d : x.Good := g.spot w
  have det : x.c*q.rise - q.c*x.s =
      r * ((x.σ*x.R-chip q) * (q.rise/P) * x.s) := by
    have i := d.σpos.ne'
    have j := a.rising.ne'
    have l := Ppos.ne'
    rw [Spot.c,Spot.C,show x.Q = r*x.R + (1-r)*chip q/x.σ from rfl, chip]
    field_simp; ring
  have lo := angle a.rising x.spos.le (g.c_nonneg w) x.circle a.circle (by
    apply sub_nonneg.mp
    rw [det]
    have i : chip q ≤ x.σ*x.R := a.chip_small.trans
      (le_trans (by norm_num) (mul_le_mul d.σ.1 d.R.1 (by norm_num) d.σpos.le))
    exact mul_nonneg hr.1 (mul_nonneg (mul_nonneg (sub_nonneg.mpr i)
      (div_nonneg a.rising.le Ppos.le)) x.spos.le))
  refine ⟨lo, fun e => ?_⟩
  have c := le_antisymm
    (angle x.spos a.rising.le a.pos.le a.circle x.circle (sub_nonpos.mp (by rw [det,e,zero_mul])))
    lo
  refine ⟨c,?_⟩
  rw [a.2]
  apply finish_B d
  · refine le_trans (le_trans (by norm_num) a.rise.1) ?_
    apply (sq_le_sq₀ a.rising.le x.spos.le).mp
    have l := x.circle
    rw [c] at l
    linarith only [l,a.circle]
  · exact zoom_min _ (le_trans e.le (by norm_num))
  · exact (g.ratio w).symm ▸ g.range w

theorem yaw_ok (hr : r ∈ dial) (hσ : σ ∈ lake.seg) (a' : Price 100 u) :
    let y := yaw k q r σ u
    Knot k (width q) σ (yaw k q r σ 0).w u y ∧
      0 < y.s ∧ y.s ≐ₖ 1 ∧
      (r = 1 → y.s ≤ 0.01 ∧ k.T ⟨width q,σ,y.s,u⟩ = y) := by
  let p := hub q r σ
  let b := p.freeze k u
  let x := b.spot (k.br b)
  have t : p.Tight := a.tight hr hσ
  have rot : (yaw k q r σ 0).w = (k.B b).w :=
    (t.rotation v Price.zero).trans (t.rotation v a').symm
  rw [rot]
  have g : b.Good := t.freeze v a'
  have w := Bridge.wide (v.boxB g)
  have d : x.Good := g.spot w
  refine ⟨knot_B v g,x.spos,d.s,fun eq => ?_⟩
  have m : x.M = V := by change zoom _ r = _; rw [eq,zoom_max]
  have l : b.r = 1 := by
    change r + ((1-r)*chip q / _)/_ = _
    rw [eq,sub_self,zero_mul,zero_div,zero_div,add_zero]
  have n : x.w = V :=
    (t.rotation v a').trans (by change x.M * b.r = _; rw [m,l,mul_one])
  have s := (d.dominant (g.split2 w (by rw [l]; norm_num))).2.1
  exact ⟨s,dock v d a' (v.balancesB g) m n
    ⟨le_trans (by norm_num) x.spos.le,s.trans (by norm_num)⟩ (g.c_nonneg w)⟩

theorem step (hr : r ∈ dial) {z} (hσ : σ ∈ lake.seg) (hz : z ∈ lake.seg) :
    Step (yaw k q r σ 0) (yaw k q r z 0) (σ-z) := by
  rw [a.center v hr hσ,a.center v hr hz]
  have g := (a.tight hr hσ).toGood
  exact v.bridge.step (Bridge.Joint.mass g) (fun _ => Bridge.Path.mass g) hσ hz

end East

/-! ## Common inputs -/

structure Frame (q : Port) (σ : K) (u : K × K) : Prop where
  port : q.Admits
  mass : σ ∈ lake.seg
  control : Price 100 u

structure Roll (q : A → Port) (σ : A → K) (u : A → K × K) (U : Set A) : Prop where
  ok : ∀ t ∈ U, Frame (q t) (σ t) (u t)
  port : LiftsOn q U
  mass : LiftsOn σ U
  control : LiftsOn u U

namespace Roll
variable {q : A → Port} {σ : A → K} {u : A → K × K} (l : Roll q σ u U)
include l

theorem mono {s} (a : s ⊆ U) : Roll q σ u s :=
  ⟨fun t ht => l.ok t (a ht),l.port.mono a,l.mass.mono a,l.control.mono a⟩

theorem tuple : LiftsOn (fun t => Port.tuple (q t)) U := l.port

theorem width : Width.Joint (fun t => width (q t)) U :=
  ⟨fun t ht => widths (l.ok t ht).port,l.tuple.fst,l.tuple.snd.fst⟩

theorem vert : LiftsOn (fun t => (q t).vert) U := l.tuple.snd.snd.snd
theorem rise : LiftsOn (fun t => (q t).rise) U :=
  ((LiftsOn.const 1).sub (l.tuple.snd.snd.fst.pow 2)).sqrt

theorem chip (a : ∀ t ∈ U, East (q t)) : LiftsOn (fun t => chip (q t)) U :=
  ((LiftsOn.const P).mul l.tuple.snd.snd.fst).div l.rise (fun t ht => (a t ht).rising.ne')

theorem yaw (v : k.Valid) (a : ∀ t ∈ U, East (q t))
    {r : A → K} (f : LiftsOn r U) (d : Set.MapsTo r U dial) :
    LiftsOn (fun t => yaw k (q t) (r t) (σ t) (u t)) U := by
  have g (t) (ht : t ∈ U) := (a t ht).tight (d ht) (l.ok t ht).mass
  have h : Bridge.Joint (fun t => hub (q t) (r t) (σ t)) U :=
    ⟨fun t ht => (g t ht).toGood,l.width,
      l.width.S.add ((((LiftsOn.const 2).mul f).sub (.const 1)).smoothTransition.mul
        ((LiftsOn.const V).sub l.width.S)),
      l.mass,f,((LiftsOn.const 1).sub f).mul (l.chip a),.const 0⟩
  exact v.bridge.lift (h.freeze v l.control (fun t ht =>
    (g t ht).freeze v (l.ok t ht).control))

end Roll

structure Film (q : Port) (σ : K → K) (u : K → K × K) : Prop where
  ok : ∀ t ∈ delta, Frame q (σ t) (u t)
  mass : Arc σ
  control : Arc u

theorem transition {r : K → K} (f : Arc r) (d : ∀ t ∈ delta, r t ≲ₖ 1) (a b : K) [PlainK a] :
    Arc (fun t => K.smoothTransition (a*r t-b)) := by
  apply ElemTheory.arc_smoothTransition (((Arc.const a).mul f).sub (.const b))
  intro t ht
  rw [sub_sub_sub_cancel_right]
  exact (((kSmall a).mul_left (d t ht)).sub ((kSmall a).mul_left (d 0 zero_mem_delta))).priceu

namespace Film
variable {q : Port} {σ : K → K} {u : K → K × K} (l : Film q σ u)
include l

theorem port : q.Admits := (l.ok 0 zero_mem_delta).port

theorem shrink {r} (hr : 0 ≤ r) : Film q (fun t => σ (mon r*t)) (fun t => u (mon r*t)) :=
  ⟨fun _ ht => l.ok _ (Delay.mem hr ht), (Delay.of_arc l.mass hr).arc,
    (Delay.of_arc l.control hr).arc⟩

theorem yaw (v : k.Valid) (a : East q)
    {r : K → K} (f : Arc r) (d : Set.MapsTo r delta dial) :
    Delay 64 (fun t => yaw k q (r t) (σ t) (u t)) := by
  have g (t) (ht : t ∈ delta) := a.tight (d ht) (l.ok t ht).mass
  have h : Bridge.Film (fun t => hub q (r t) (σ t)) :=
    ⟨fun t ht => (g t ht).toGood,fun _ _ => rfl,
      (Arc.const _).add ((transition f (fun _ ht => kBox (d ht)) 2 1).mul (.const _)),
      l.mass,f,((Arc.const 1).sub f).mul (.const (chip q)),.const 0⟩
  exact h.frozen v l.control (fun t ht => (g t ht).freeze v (l.ok t ht).control)

end Film

/-! ## Vertical part -/

def loft (k : Play) (q : Port) (s σ : K) (u : K × K) :=
  k.T ⟨width q,σ,s,u⟩

section
variable {q : Port} {s σ : K} {u : K × K}

theorem Frame.good (l : Frame q σ u) (d : s ∈ Tower.height) :
    Tower.Good ⟨width q,σ,s,u⟩ :=
  ⟨widths l.port,lake_masses l.mass,d,l.control⟩

theorem Frame.loft (l : Frame q σ u) (v : k.Valid) (d : s ∈ Tower.height) :
    Knot k (width q) σ V u (loft k q s σ u) :=
  knot_T v (l.good d)

theorem loft_step (v : k.Valid) (l : Frame q σ u) (d : s ∈ Tower.height)
    {z} (hz : z ∈ lake.seg) :
    Step (loft k q s σ u) (loft k q s z u) (σ-z) :=
  v.tower.step (Tower.Joint.mass (l.good d)) (fun _ => Tower.Path.mass (l.good d))
    l.mass hz

end

theorem Roll.loft {q : A → Port} {s σ : A → K} {u : A → K × K}
    (l : Roll q σ u U) (v : k.Valid) (f : LiftsOn s U) (d : Set.MapsTo s U Tower.height) :
    LiftsOn (fun t => loft k (q t) (s t) (σ t) (u t)) U :=
  v.tower.lift (p := fun t => Tower.mk (Motion.width (q t)) (σ t) (s t) (u t))
    ⟨fun t ht => (l.ok t ht).good (d ht),l.width,l.mass,f,l.control⟩

theorem Film.loft {q : Port} {s σ : K → K} {u : K → K × K}
    (l : Film q σ u) (v : k.Valid) (f : Arc s) (d : Set.MapsTo s delta Tower.height) :
    Delay 42 (fun t => loft k q (s t) (σ t) (u t)) :=
  v.tower.delay (p := fun t => Tower.mk (width q) (σ t) (s t) (u t))
    ⟨fun t ht => (l.ok t ht).good (d ht),fun _ _ => rfl,l.mass,f,l.control⟩

abbrev rampRange := Set.Icc (-0.002:K) 1

/-- The joining sine is small but appreciable. -/
structure HighNote (a : K) : Prop where
  pos : 0 < a
  same : a ≐ₖ 1
  max : a ≤ 0.01

namespace HighNote
variable {a b r : K} (h : HighNote a)
include h

theorem height (hr : r ∈ rampRange) : r*a ∈ Set.Icc (-0.002) 0.01 := by
  refine ⟨?_,(mul_le_of_le_one_left h.pos.le hr.2).trans h.max⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right hr.1 h.pos.le)
  linarith only [h.max]

theorem tower (hr : r ∈ rampRange) : r*a ∈ Tower.height :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num) (h.height hr)

theorem both (hb : HighNote b) :
    ∃ I : Twin.Interval, a ∈ I.seg ∧ b ∈ I.seg ∧ ∀ t ∈ I.seg, HighNote t := by
  let m := min a b
  have hm : HighNote m := by unfold m; rcases min_choice a b with e|e <;> rw [e] <;> assumption
  refine ⟨⟨m,0.01,hm.max⟩,⟨min_le_left _ _,h.max⟩,⟨min_le_right _ _,hb.max⟩,?_⟩
  rintro t ⟨lo,hi⟩
  change m ≤ t at lo
  change t ≤ 0.01 at hi
  have p := hm.pos.trans_le lo
  exact ⟨p,⟨kBox (Set.mem_Icc.mpr ⟨p.le,hi⟩),hm.same.2.trans (.of_le hm.pos.le lo)⟩,hi⟩

variable {q : Port} {σ : K} {u : K × K} (l : Frame q σ u)
include l

theorem path (hr : r ∈ rampRange) :
    Tower.Path (fun t => ⟨width q,σ,r*(a+t),u⟩) := by
  refine ⟨?_,fun _ _ => rfl,.constK (kBox (lake_masses l.mass)),?_,.const u⟩
  · intro t ht
    apply Frame.good l
    rw [mul_add]
    apply pad (h.height hr)
    rw [mul_comm]
    simpa only [one_mul] using (tiny ht).mul_bound (kBox hr) one_ne_zero
  · refine (Fog.constK ?_).mul_right (.add_id h.same.1)
    change r ≲ₖ |r*(a+0)| + plume
    rw [add_zero]
    have : r ≲ₖ r*a := by simpa only [mul_one] using (KBound.rfl (x := r)).mul h.same.2
    exact this.trans (.of_abs_le ((le_add_of_nonneg_right plume_pos.le).trans (le_abs_self _)))

theorem step (v : k.Valid) (hb : HighNote b) (hr : r ∈ rampRange) :
    Step (loft k q (r*a) σ u) (loft k q (r*b) σ u) (a-b) := by
  obtain ⟨I,ha,hb',d⟩ := h.both hb
  have j : Tower.Joint (fun t => ⟨width q,σ,r*t,u⟩) I.seg :=
    ⟨fun t ht => l.good ((d t ht).tower hr),.const (widths l.port),.const σ,
      (LiftsOn.const r).mul .id,.const u⟩
  exact v.tower.step j (fun t ht => (d t ht).path l hr) ha hb'

end HighNote

/-- Vertical part of a tape that will later yaw towards the horizontal. -/
def hoist (k : Play) (q : Port) (r σ : K) (u : K × K) :=
  loft k q (r*(yaw k q 1 σ u).s) σ u

theorem dial_one : 1 ∈ dial := Set.right_mem_Icc.mpr zero_le_one

namespace East
variable {q : Port} (a : East q) (v : k.Valid) {r σ : K} {u : K × K}
include a v

theorem high (l : Frame q σ u) : HighNote (yaw k q 1 σ u).s :=
  let d := (a.yaw_ok v dial_one l.mass l.control).2
  ⟨d.1,d.2.1,(d.2.2 rfl).1⟩

theorem meet (l : Frame q σ u) : hoist k q 1 σ u = yaw k q 1 σ u := by
  rw [hoist, one_mul]
  exact ((a.yaw_ok v dial_one l.mass l.control).2.2.2 rfl).2

theorem climb (hr : r ∈ rampRange) {z} (hσ : σ ∈ lake.seg) (hz : z ∈ lake.seg) :
    Step (hoist k q r σ 0) (hoist k q r z 0) (σ-z) := by
  have l : Frame q σ 0 := ⟨a.1,hσ,.zero⟩
  have b := a.high v (σ := z) (u := 0) ⟨a.1,hz,.zero⟩
  exact (((a.high v l).step l v b hr).mono (a.step v dial_one hσ hz).s).trans
    (loft_step v l (b.tower hr) hz)
end East

theorem Roll.hoist {q : A → Port} {r σ : A → K} {u : A → K × K}
    (l : Roll q σ u U) (v : k.Valid) (a : ∀ t ∈ U, East (q t))
    (f : LiftsOn r U) (d : Set.MapsTo r U rampRange) :
    LiftsOn (fun t => hoist k (q t) (r t) (σ t) (u t)) U :=
  let j := l.yaw v a (.const 1) (fun _ _ => dial_one)
  l.loft v (f.mul (Reel.lifts_iff.mp j).snd.fst)
    (fun t ht => ((a t ht).high v (l.ok t ht)).tower (d ht))

theorem Film.hoist {q : Port} {r σ : K → K} {u : K → K × K}
    (l : Film q σ u) (v : k.Valid) (a : East q)
    (f : Arc r) (d : Set.MapsTo r delta rampRange) :
    Delay 106 (fun t => hoist k q (r t) (σ t) (u t)) := by
  have j := l.yaw v a (.const 1) (fun _ _ => dial_one)
  rw [show (106:ℝ) = 64+42 by norm_num]
  apply Delay.accumulate
  have n : 0 ≤ (64:ℝ) := by norm_num
  have m := l.shrink n
  exact m.loft v ((Delay.of_arc f n).arc.mul
    (Reel.arc_iff.mp j.arc).snd.fst)
    (fun t ht => (a.high v (m.ok t ht)).tower (d (Delay.mem n ht)))

/-! ## Tape, parametrized by a clock comparable to the sine -/

abbrev tick := Set.Icc (-0.002:K) 0.89
abbrev slot := Set.Icc (-0.001:K) 0.88

theorem slot_tick : slot ⊆ tick := Set.Icc_subset_Icc (by norm_num) (by norm_num)
theorem zero_slot : (0:K) ∈ slot := by constructor <;> norm_num
theorem tick_height : tick ⊆ Tower.height :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num)

def Taper (s z : K) := ∃ a : K, 0 < a ∧ a ≐ₖ 1 ∧ s = a*z

namespace Taper
variable {s z x : K}

theorem refl : Taper s s := ⟨1,zero_lt_one,.rfl,(one_mul _).symm⟩

theorem of_pos (h : 0 < s) (p : s ≐ₖ 1) (j : 0 < z) (q : z ≐ₖ 1) : Taper s z :=
  ⟨_,div_pos h j,p.divu q,(div_mul_cancel₀ _ j.ne').symm⟩

theorem trans (h : Taper s z) (j : Taper z x) : Taper s x := by
  obtain ⟨a,p,u,rfl⟩ := h
  obtain ⟨b,q,w,rfl⟩ := j
  exact ⟨_,mul_pos p q,u.mulu w,(mul_assoc _ _ _).symm⟩

end Taper

def stride (q : Port) := (0.8+0.2*q.vert)*q.rise

theorem North.stride_eq {q} (a : North q) : stride q = q.rise := by
  rw [stride,a.2, show (0.8:K)+0.2*1 = 1 by norm_num, one_mul]

theorem East.stride_eq {q} (a : East q) : stride q = 0.8*q.rise := by
  rw [stride,a.2,mul_zero,add_zero]

theorem stride_mem {q : Port} (h : q.Admits) :
    stride q ∈ Set.Icc 0 0.87 := by
  rcases split h with a|a
  · rw [a.stride_eq]
    constructor <;> linarith only [a.rise.1,a.rise.2]
  · rw [a.stride_eq]; exact a.rise

theorem stride_slot {q : Port} (h : q.Admits) {t} (ht : t ∈ road) :
    t*stride q ∈ slot := by
  have d := stride_mem h
  constructor
  · exact le_trans (by linarith only [d.2])
      (mul_le_mul_of_nonneg_right ht.1 d.1)
  · exact (mul_le_mul ht.2 d.2 d.1 (by norm_num)).trans (by norm_num)

theorem stride_tick {q : Port} (h : q.Admits) : stride q ∈ tick :=
  Set.Icc_subset_Icc (by norm_num) (by norm_num) (stride_mem h)

theorem stride_taper {q : Port} (h : q.Admits) (t) :
    Taper (t*stride q) (t*q.rise) := by
  rcases split h with a|a
  · rw [a.stride_eq]; exact ⟨0.8,by norm_num,kUnit _,mul_left_comm _ _ _⟩
  · rw [a.stride_eq]; exact .refl

theorem Roll.stride {q : A → Port} {σ u} (l : Roll q σ u U) :
    LiftsOn (fun t => stride (q t)) U :=
  ((LiftsOn.const 0.8).add ((LiftsOn.const 0.2).mul l.vert)).mul l.rise

/-- Grow vertical tilt; plateau beyond tick 0.2. -/
def ramp (z : K) := z + K.smoothTransition (10*z-1)*(1-z)

/-- Move towards horizontal; plateau thru tick 0.4. -/
def slide (z : K) := 1 - K.smoothTransition (10*z-4)

theorem slide_dial (z) : slide z ∈ dial :=
  ⟨sub_nonneg.mpr (K.smoothTransition.le_one _),
    sub_le_self _ (K.smoothTransition.nonneg _)⟩

theorem slide_start {z} (h : z ≤ 0.4) : slide z = 1 := by
  rw [slide,K.smoothTransition.zero_of_nonpos (by linarith only [h]),sub_zero]

theorem slide_end {z} (h : 0.5 ≤ z) : slide z = 0 := by
  rw [slide,K.smoothTransition.one_of_one_le (by linarith only [h]),sub_self]

theorem ramp_le {z} (hz : z ∈ tick) : ramp z ∈ Set.Icc z 1 := by
  have d : 0 ≤ 1-z := sub_nonneg.mpr (hz.2.trans (by norm_num))
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (K.smoothTransition.nonneg _) d)
  · exact (add_le_add le_rfl (mul_le_of_le_one_left d (K.smoothTransition.le_one _))).trans
      (add_sub_cancel _ _).le

theorem ramp_mem {z} (hz : z ∈ tick) : ramp z ∈ rampRange :=
  ⟨hz.1.trans (ramp_le hz).1,(ramp_le hz).2⟩

theorem ramp_start {z} (h : z ≤ 0.1) : ramp z = z := by
  rw [ramp,K.smoothTransition.zero_of_nonpos (by linarith only [h]),zero_mul,add_zero]

theorem ramp_plateau {z} (h : 0.2 ≤ z) : ramp z = 1 := by
  rw [ramp,K.smoothTransition.one_of_one_le (by linarith only [h]),one_mul,add_sub_cancel]

theorem ramp_taper {z} (hz : z ∈ tick) : Taper (ramp z) z := by
  rcases le_total z 0.1 with h|h
  · rw [ramp_start h]; exact .refl
  · have p : 0 < z := lt_of_lt_of_le (by norm_num) h
    have d := (ramp_le hz).1
    exact .of_pos (p.trans_le d) ⟨kBox (ramp_mem hz),kFloor (h.trans d)⟩
      p ⟨kBox hz,kFloor h⟩

/-- Run the tape (at zero controls); the control excursions solve slightly
different equations to provide both corners. -/
def tape (k : Play) (q : Port) (z σ : K) (u : K × K) : Reel :=
  if q.vert = 0 then
    if z ≤ 0.3 then hoist k q (ramp z) σ u else yaw k q (slide z) σ u
  else loft k q z σ u

theorem North.tape_eq {q} (a : North q) (k z σ u) :
    tape k q z σ u = loft k q z σ u := by
  rw [tape,a.2,ite_eq_right one_ne_zero]

namespace East
variable {q : Port} (a : East q) (v : k.Valid) {z σ : K} {u : K × K}
include a v

theorem early (l : Frame q σ u) (d : z ≤ 0.4) :
    tape k q z σ u = hoist k q (ramp z) σ u := by
  rw [tape,ite_eq_left a.2]
  split
  · rfl
  · rename_i h
    rw [slide_start d,ramp_plateau (by linarith only [h]),a.meet v l]

theorem late (l : Frame q σ u) (d : 0.2 ≤ z) :
    tape k q z σ u = yaw k q (slide z) σ u := by
  rw [tape,ite_eq_left a.2]
  split
  · rename_i h; rw [slide_start (by linarith only [h]),ramp_plateau d,a.meet v l]
  · rfl

end East

namespace Play.Valid
variable (v : k.Valid) {q : Port} {z σ : K} {u : K × K}
include v

theorem knot (l : Frame q σ u) (hz : z ∈ tick) :
    Knot k (width q) σ (tape k q z σ 0).w u (tape k q z σ u) ∧
      Taper (tape k q z σ u).s z := by
  have b : Frame q σ 0 := ⟨l.port,l.mass,.zero⟩
  rcases split l.port with a|a
  · rcases le_total z 0.2 with d|d
    · have g := d.trans (by norm_num : (0.2:K) ≤ 0.4)
      rw [a.early v b g,a.early v l g]
      have n := a.high v l
      refine ⟨l.loft v (n.tower (ramp_mem hz)), Taper.trans ?_ (ramp_taper hz)⟩
      exact ⟨_,n.pos,n.same,mul_comm _ _⟩
    · rw [a.late v b d,a.late v l d]
      have m := a.yaw_ok v (slide_dial z) l.mass l.control
      exact ⟨m.1,.of_pos m.2.1 m.2.2.1 (lt_of_lt_of_le (by norm_num) d)
        ⟨kBox hz,kFloor d⟩⟩
  · rw [a.tape_eq,a.tape_eq]
    exact ⟨l.loft v (tick_height hz), Taper.refl (s := z)⟩

theorem cosine (h : q.Admits) (hz : z ∈ tick) (hσ : σ ∈ lake.seg) :
    mon 5 ≤ (tape k q z σ 0).c := by
  have p : mon 5 ≤ (0.4:K) :=
    (le_abs_self _).trans ((tiny ((Price.mon 5).high (by norm_num))).less _).le
  have l : Frame q σ 0 := ⟨h,hσ,.zero⟩
  rcases split h with a|a
  · rcases le_total z 0.2 with d|d
    · rw [a.early v l (d.trans (by norm_num))]
      exact p.trans (l.good ((a.high v l).tower (ramp_mem hz))).cosine
    · rw [a.late v l d]
      exact a.bounds.1.trans (a.pitch v (slide_dial z) hσ).1
  · rw [a.tape_eq]; exact p.trans (l.good (tick_height hz)).cosine

theorem start (l : Frame q σ u) :
    tape k q 0 σ u = loft k q 0 σ u := by
  rcases split l.port with a|a
  · rw [a.early v l (by norm_num),hoist,ramp_start (by norm_num),zero_mul]
  · rw [a.tape_eq]

theorem endpt (h : q.Admits) (hσ : σ ∈ lake.seg) :
    let y := tape k q (stride q) σ 0
    y.c = q.c ∧ y.Finish q.vert := by
  have l : Frame q σ 0 := ⟨h,hσ,.zero⟩
  rcases split h with a|a
  · have s : 0.5 ≤ stride q := by rw [a.stride_eq]; linarith only [a.rise.1]
    rw [a.late v l (le_trans (by norm_num) s)]
    exact (a.pitch v (slide_dial _) hσ).2 (slide_end s)
  · rw [a.tape_eq]
    refine ⟨?_,finish_T v (l.good (tick_height (stride_tick h))) _⟩
    change K.sqrt (1-(stride q)^2) = q.c
    rw [a.stride_eq, show 1-q.rise^2 = q.c^2 by linear_combination -a.circle, K.sqrt_sq a.pos.le]

theorem step (h : q.Admits) (hz : z ∈ tick)
    {x y} (hx : x ∈ lake.seg) (hy : y ∈ lake.seg) :
    Step (tape k q z x 0) (tape k q z y 0) (x-y) := by
  have l : Frame q x 0 := ⟨h,hx,.zero⟩
  rcases split h with a|a
  · rw [tape,tape,ite_eq_left a.2,ite_eq_left a.2]
    split
    · exact a.climb v (ramp_mem hz) hx hy
    · exact a.step v (slide_dial _) hx hy
  · rw [a.tape_eq,a.tape_eq]; exact loft_step v l (tick_height hz) hy

end Play.Valid

namespace Roll
variable {q : A → Port} {z σ : A → K} {u : A → K × K}
variable (l : Roll q σ u U) (v : k.Valid) (f : LiftsOn z U)
variable (d : Set.MapsTo z U tick)
include l v f d

theorem east (a : ∀ t ∈ U, East (q t)) :
    LiftsOn (fun t => tape k (q t) (z t) (σ t) (u t)) U := by
  refine .glue₂ (.lt f (.const 0.4)) (.lt (.const 0.2) f)
    (fun t _ => lt_or_ge (z t) 0.4 |>.imp id (lt_of_lt_of_le (by norm_num))) ?_ ?_
  · have g : LiftsOn (fun t => ramp (z t)) U :=
      f.add ((((LiftsOn.const 10).mul f).sub (.const 1)).smoothTransition.mul
        ((LiftsOn.const 1).sub f))
    have y := l.hoist v a g (fun _ ht => ramp_mem (d ht))
    exact (y.mono (Set.sep_subset _ _)).congr (fun t ht =>
      ((a t ht.1).early v (l.ok _ ht.1) ht.2.le).symm)
  · have g : LiftsOn (fun t => slide (z t)) U :=
      (LiftsOn.const 1).sub (((LiftsOn.const 10).mul f).sub (.const 4)).smoothTransition
    have y := l.yaw v a g (fun _ _ => slide_dial _)
    exact (y.mono (Set.sep_subset _ _)).congr (fun t ht =>
      ((a t ht.1).late v (l.ok _ ht.1) ht.2.le).symm)

theorem tape : LiftsOn (fun t => tape k (q t) (z t) (σ t) (u t)) U := by
  refine .glue₂ (.neK l.vert (.const 1)) (.neK l.vert (.const 0))
    (fun _ _ => or_iff_not_imp_left.mpr fun h e => one_ne_zero ((not_ne_iff.mp h).symm.trans e))
    ?_ ?_
  · exact (l.mono (Set.sep_subset _ _)).east v (f.mono (Set.sep_subset _ _))
      (fun _ ht => d ht.1) (fun t ht =>
        (split (l.ok t ht.1).port).resolve_right (fun h => ht.2 h.2))
  · have y := l.loft v f (fun _ ht => tick_height (d ht))
    exact (y.mono (Set.sep_subset _ _)).congr (fun t ht => by
      have a := (split (l.ok t ht.1).port).resolve_left (fun h => ht.2 h.2)
      rw [a.tape_eq])

end Roll

theorem delay_reel {f : K → Reel} {r s} (h : Delay r f) (e : r ≤ s) : Delay s f :=
  let d : Delay r (Reel.tuple ∘ f) := h
  show Delay s (Reel.tuple ∘ f) from d.mono e

theorem Film.tape {q : Port} {z σ : K → K} {u : K → K × K}
    (l : Film q σ u) (v : k.Valid) (f : Arc z) (d : Set.MapsTo z delta tick) :
    Delay 106 (fun t => tape k q (z t) (σ t) (u t)) := by
  have b t ht := kBox (b := Budget.base) (d (x := t) ht)
  have near (t : K) (ht : High 106 t) : t ∈ delta := ht.mono (by norm_num)
  have m (t : K) (ht : t ∈ delta) : |z t - z 0| < 0.1 :=
    (tiny (f.high_sub (fun t ht => (b t ht).priceu) ht zero_mem_delta)).less _
  rcases split l.port with a|a
  · rcases le_total (z 0) 0.3 with e|e
    · have g : Arc (fun t => ramp (z t)) :=
        f.add ((transition f b 10 1).mul ((Arc.const 1).sub f))
      refine (l.hoist v a g (fun _ ht => ramp_mem (d ht))).congr (fun t ht => ?_)
      exact (a.early v (l.ok _ (near _ ht)) (by
        linarith only [e,m t (near _ ht), le_abs_self (z t - z 0)])).symm
    · have g : Arc (fun t => slide (z t)) :=
        (Arc.const 1).sub (transition f b 10 4)
      refine (delay_reel (l.yaw v a g (fun _ _ => slide_dial _)) (by norm_num)).congr (fun t ht => ?_)
      exact (a.late v (l.ok _ (near _ ht)) (by
        linarith only [e,m t (near _ ht), neg_le_abs (z t - z 0)])).symm
  · exact (delay_reel (l.loft v f (fun _ ht => tick_height (d ht))) (by norm_num)).congr
      (fun _ _ => (a.tape_eq ..).symm)

/-! ## Control of the final mass solve via the level offset -/

variable [Through] [Deck]

def level (α : K) (p : Reel) :=
  (p.stem α).b + (p.stem α).σ * (gasH p.beta - K.real Vv * K.logSize)

def bias (α : K) (p : Reel) := (p.stem α).b - p.σ*p.Λ/2

def basePart (p : Reel) :=
  (p.base p.hue).b - p.σ*p.Λ/2

theorem bias_eq (α) (p : Reel) :
    bias α p = basePart p + (p.drift α).b :=
  add_sub_right_comm _ _ _

theorem drift_price {p : Reel} (h : p.Reach) (α) :
    Price (100*flare) (p.drift α) := by
  have s := Deck.station h α
  have d := s.resolution.near.light.price
  apply d.mono
  change 100*p.meter.H ≤ _
  price [s.head.good.ledger]

theorem bias_trace {p} (h : Reel.Sweep 3 p) (α) :
    bias α (p 0) ≲ₖ[haze] 1 ∧ Twin.Rate haze (bias α ∘ p) := by
  have q := Deck.path h α
  have f : Fog haze 3 1 (basePart ∘ p) := q.baseFog.level
  have z : After (fun t => ((p t).drift α).b) :=
    (Vars.arc_iff.mp q.drift.arc).2.2.2.2.1
  have w := Speck.of_price z (by price [] : 50*flare < 100*flare)
    (fun _ ht => (Vars.price_iff.mp (drift_price (h.reach _ (patch_subset ht)) α)).2.2.2.2.1)
  rw [bias_eq, show bias α ∘ p = (fun t => basePart (p t) + ((p t).drift α).b)
    from funext fun _ => bias_eq _ _]
  exact ⟨f.zero_val.add w.val.bound.up,
    _, (f.arc.hasDifZ zero_mem_delta 1).add (ArcTheory.hasDifZ z.holAt 1),
      f.deriv.zero_val.add w.der.bound.up⟩

theorem bias_can (α) : Marker haze (bias α) where
  rate d := (bias_trace d.sweep _).2
  joint l d :=
    let j := Deck.joint (fun t ht => (d t ht).1) l (.const α)
    let t := Reel.lifts_iff.mp l
    j.stem.bud.b.sub (((t.snd.snd.snd.fst).mul
      (t.fst.fst.log (fun t ht => (d t ht).1.ell_pos.ne')).neg).div (.const 2)
        (fun _ _ => by norm_num))

theorem clear {x d : K} (h : x ≲ₖ[haze] d) : |x| ≤ K.logSize*|d| := by
  by_cases e : d = 0
  · subst d; rw [kbound_zero_iff.mp h]; simp
  have i := (haze_logSize.mul_bound h e).lt.le
  rwa [one_mul,abs_mul,abs_of_pos K.logSize_pos] at i

def gamma : K := K.log 2 - const0

theorem gamma_bound : |gamma| ≤ K.logSize := by
  have h : gamma ≲ₖ[haze] 1 := by
    unfold gamma
    rw [show (2:K) = K.real 2 by rw [map_ofNat],K.log_real]
    exact (KBound.real _).sub (.real _)
  simpa only [abs_one,mul_one] using clear h

def centerLine (p : Reel) := p.Λ/2 - K.log p.beta + gamma

namespace Knot
variable {p q : Reel} {b : Width} {σ τ w v : K} {u} (h : Knot k b σ w u p)
include h

theorem mass_unit : p.σ ≐ₖ 1 := kSqueeze h.reach.mass

theorem beta_pos : 0 < p.beta :=
  mul_pos (lt_of_lt_of_le (by norm_num) h.reach.mass.1) h.pos

theorem beta_price : Price (-10) p.beta :=
  (h.mass_unit.1.priceu.mul h.reach.right).mono (by price [])

theorem beta_low : Low 10 p.beta :=
  (h.mass_unit.priceu.low.mul h.low).mono (by norm_num)

theorem line (α) : level α p = bias α p + p.σ * centerLine p := by
  unfold level bias gasH centerLine gamma
  rw [(Deck.station h.reach α).mass,K.log_div (by norm_num)
    (mul_ne_zero (mon_pos _).ne' h.beta_pos.ne'),K.log_mul (mon_pos _).ne' h.beta_pos.ne',
    K.log_mon]
  ring

theorem log : |K.log p.beta| ≤ 11*K.logSize := by
  rw [abs_le]
  have lo := h.beta_low.mon_lt_abs (by norm_num : (10:ℝ) < 11)
  have hi := (high_iff_kstrict.mp (h.beta_price.high
    (by norm_num : (-11:ℝ) < -10))).lt
  rw [abs_of_pos h.beta_pos] at lo hi
  rw [abs_of_pos (mon_pos _)] at hi
  have a := K.log_le_log (mon_pos _) lo.le
  have b' := K.log_le_log h.beta_pos hi.le
  rw [K.log_mon] at a b'
  rw [map_ofNat,neg_mul] at a
  rw [map_neg,map_ofNat,neg_neg] at b'
  exact ⟨a,b'⟩

theorem center : |centerLine p| ≤ 13*K.logSize := by
  unfold centerLine
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h.log, h.reach.Λ_pos, h.reach.Λ_hi,
    abs_le.mp gamma_bound]

theorem level_bound (α) : |level α p| ≤ 100 * K.logSize := by
  rw [h.line]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  have m : |p.σ| ≤ 2 := abs_le.mpr ⟨le_trans (by norm_num) h.reach.mass.1,h.reach.mass.2⟩
  have f := (bias_trace (ClothCalc.sweep_const h.reach) α).1
  exact (add_le_add (clear f) (mul_le_mul m h.center (abs_nonneg _) (by norm_num))).trans
    (by rw [abs_one]; linarith only [K.logSize_pos])

theorem level_step (j : Knot k b τ v u q) (s : Step p q (σ-τ)) (α) :
    |level α p - level α q| ≤ 100 * K.logSize * |σ-τ| := by
  have c : centerLine p - centerLine q ≲ₖ σ-τ := by
    rw [centerLine, centerLine, show p.Λ = q.Λ by rw [Reel.Λ, Reel.Λ,h.ell,j.ell],
      add_sub_add_right_eq_sub,sub_sub_sub_cancel_left, ← neg_sub (K.log p.beta)]
    exact s.log_beta.neg
  have d := (s (bias_can α)).add (h.mass_unit.1.mul_left c).up
  rw [show level α p - level α q = (bias α p - bias α q +
    p.σ * (centerLine p - centerLine q)) + centerLine q * (σ-τ) by
      rw [h.line,j.line,h.mass,j.mass]; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add (clear d)
    (mul_le_mul_of_nonneg_right j.center (abs_nonneg _))).trans
      (by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith only [K.logSize_pos]) (abs_nonneg _))

end Knot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Motion
