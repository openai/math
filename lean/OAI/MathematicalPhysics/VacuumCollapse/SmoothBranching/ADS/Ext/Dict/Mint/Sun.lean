module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop.Columns

/-!
# The isolated power reading

Independent of ledger closure and the shop, read the density payout
of an isolated lane with both signs marked. Here the ink at both
signs is offset-independent, and the location need not be in a
shaded apron as in the pressure matching service. In particular
keep the glow factor.

The mean in a successful experiment pushes to the full payout,
with the *absolute* frame determinant. In this push only component
33 survives at the desired accuracy: this is component 00 after
lowering in the model, just what the isolated stress reading
determines.

Closes the dictionary contract.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc
open scoped Matrix

open Filter Function

-- Group contract assumptions in these internal files.

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief]

open Solo Pen Stress
open Shop (radio_hz)
open Shop.Bias
variable [Stave.Theory] [ArcTheory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]
variable [IntegrationTheory] [DigitTheory] [Solo.Theory] [StressTheory] [ProgramTheory]
variable [DSL.ChartTheory] [SpotTheory]

namespace Power

theorem κ_price (s : Staff) : 0 < κ s ∧ ExactPrice 0 (κ s) := by
  refine ⟨mul_pos (mul_pos (by norm_num) (step_pos _)) ProgramTheory.beacon_pos,?_⟩
  have h : ExactPrice 0 (2:K) := by
    simpa [map_ofNat] using ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num)
  simpa [κ] using (h.mul (step_exact s.lanes)).mul ProgramTheory.beacon_exact

/-- Bundle a particular isolated reading with solo, signs fixed. -/
abbrev isolated {s : Staff} (l : WZ.Slip s) : WZ.Slip s :=
  { l with solo := true, neg := false }

structure Day (s : Staff) where
  p : Power s
  l : WZ.Slip s
  c : WZ.Coupon (isolated l)
  q : Spot
  g : Stave.Gear

namespace Day
variable {s : Staff} (d : Day s)

abbrev slip := isolated d.l

def pen := d.l.snap.wing d.p.e

def glyph := d.l.snap.mill.paint d.p.i

def v : Fin 2 → KC := KC.cvec (d.glyph.t 0)

def ticket : Ticket s where
  i := d.p.i
  rate := d.p.rate
  code n x := d.p.w n x.2

def seat : Seat where
  e := d.p.e
  z := d.q.z
  l := d.q.l
  base := d.q.r
  pin _ := 0

def scene := d.seat.stage d.slip

def lane : Lane (Fin 2) := d.ticket.lane d.seat d.c

def band : Band (Fin 2) := d.ticket.band d.seat d.slip

def z := Solo.axis d.q.r

def T := d.lane.mean d.scene d.z

def frame := d.pen.frame 0 d.q.z d.q.a

def α := d.l.snap.mill.α

def boost := d.pen.boostFrame d.α d.q.z d.q.a

def vac := d.c.vac (d.l.snap.hit d.p.e d.q)

def weight : KC :=
  KC.ofK (d.l.snap.stave.glow d.p.e d.q.z d.q.l)^2 *
  ∏ n, d.p.w n (d.pen.chart.pos d.q.a)

/-- 33 scalar. -/
def sigma := -2 * ((Program.beacon : KC) * d.weight)

def multiplier := (Badge.step s.lanes : KC) * (KC.ofK |d.frame.det|)⁻¹

structure Good : Prop where
  setup : d.p.SetUp d.slip
  built : d.l.snap.Built d.l.k d.g
  coupon : d.c.Good
  face : d.l.snap.face d.p.e d.q
  clock : IntK (d.l.ct - d.l.snap.clkT d.p.e d.q)
  canvas : 0.4 ≤ d.pen.canvas d.q.a

namespace Good
variable {d} (h : d.Good)
include h

theorem bills (n) : d.ticket.Bills d.seat d.slip n where
  ne := h.setup.rate n
  ink := funext fun _ => h.setup.stamp n _ _
  lifts := (h.setup.lifts n).comp LiftsOn.id.snd (fun _ _ => trivial)
  shift _ _ _ _ := rfl
  price := price_pi_iff.mpr fun _ => h.setup.price n _

theorem issued : d.ticket.Issued d.seat d.slip where
  batch := h.setup.in_batch
  drum _ := h.setup.drum _
  ink := h.bills _
  muted _ := h.bills _

theorem fits : d.seat.Fits d.slip :=
  ⟨h.face,h.clock,h.setup.constant,h.setup.nominal⟩

theorem range : d.seat.Range d.slip :=
  DigitTheory.range h.fits h.coupon.ready

theorem credit : d.ticket.Credit d.seat d.c :=
  DigitTheory.credit h.fits h.coupon h.issued

theorem solo : s.solo d.p.i = true :=
  congrArg Prod.fst h.setup.in_batch

theorem posed : d.pen.Posed d.g d.l.snap.nom d.q.z d.q.a :=
  (h.built.spotAPI.face h.face).posed

theorem light : d.pen.chart.light d.q.a = 1 :=
  (h.built.spotAPI.face h.face).light

theorem fringe : d.pen.fringe d.q.a = 1 :=
  Wing.fringe_eq_one (le_trans (by norm_num) h.canvas)

theorem domain : d.z ∈ d.scene.D := by
  rw [z,axis_eq]
  constructor
  · change High _ (PoseChart.trans _)
    rw [PoseChart.trans_axis]; simp
  rw [PoseChart.axis_end]
  exact SlotAperture.ShadeLE.of_le (le_trans (by norm_num) h.canvas)

theorem taper : d.scene.taper d.z = 1 := by
  change KC.ofK (d.pen.fringe ((d.seat.chart _).a d.z)) = _
  rw [z,axis_eq,PoseChart.a_axis]
  change KC.ofK (d.pen.fringe d.q.a) = _
  rw [h.fringe,KC.ofK_one]

theorem iso : Iso d.scene d.band d.v d.lane where
  good := h.credit.rich.good
  velocity _ := rfl
  hz := by
    have w : d.glyph.wt 0 = 1 :=
      congrFun ((h.built.fine.paint _).solo_ok h.solo).wt 0
    exact radio_hz w ..

theorem word : d.ticket.word d.slip = 0 :=
  funext fun _ => h.setup.pol

theorem off (t j) : (d.lane.line t).input j d.z 1 = 0 := by
  change (d.ticket.line d.seat d.c t).input j d.z 1 = 0
  rw [Ticket.input,h.word,Pi.zero_apply,Pi.single_eq_of_ne (by decide)]

omit h in
private theorem prod (f : Bool → KC) : ∏ n, f n = f false * f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide, Finset.prod_pair (by decide)]

theorem weight : Price (-d.l.k.w 3000) d.weight := by
  have a (n) : Price (-d.l.k.w 1999) (d.p.w n (d.pen.chart.pos d.q.a)) := h.setup.price ..
  rw [Day.weight,prod]
  exact (((Stave.price_glow ..).ofK.pow 2).mul ((a _).mul (a _))).mono (by penfee [])

theorem pay {t} (ht : t ∈ bank) :
    Stress.pay 0 (d.lane.line t) d.z =
      KC.ofK ((d.l.snap.badge d.p.e d.p.i (plot d.p.i d.q.z d.q.a t)).glow^2) * d.weight := by
  have u := (h.credit.track ht).pay_iso rfl d.q.r
  dsimp only at u
  let q := plot d.p.i d.q.z d.q.a t
  change Stress.pay (d.ticket.word d.slip) (d.lane.line t) d.z =
    glow d.l.snap d.p.e d.p.i q ^ 2 *
      (reg d.l.snap d.p.e d.p.i q (d.ticket.code false) *
        (if d.slip.muted then reg d.l.snap d.p.e d.p.i q (d.ticket.code true) else 1)) at u
  have a (n) : reg d.l.snap d.p.e d.p.i q (d.ticket.code n) =
      d.p.w n (d.pen.chart.pos d.q.a) :=
    Shop.Order.Valid.reg_of_solo (q:=q) (p:=d.l.snap) (e:=d.p.e) _ h.solo
      h.light (d.ticket.code n)
  have b : glow d.l.snap d.p.e d.p.i q =
      KC.ofK (d.l.snap.stave.glow d.p.e d.q.z d.q.l) *
      KC.ofK ((d.l.snap.badge d.p.e d.p.i (plot d.p.i d.q.z d.q.a t)).glow) := by
    change KC.ofK (d.pen.fringe d.q.a * _ * _) = _
    rw [h.fringe,one_mul,KC.ofK_mul]; rfl
  rw [h.word,ite_eq_left h.setup.muted,a,a,b] at u
  rw [u,Day.weight,prod,KC.ofK_pow]
  ring

theorem mean :
    Price (d.l.k.w 30000) (meanPay 0 d.lane d.z - Program.beacon * d.weight) := by
  have g : meanPay 0 d.lane d.z = _ :=
    Shop.wash_weight (fun _ ht => h.pay ht)
  rw [g]
  exact beacon h.built.badged _ _ _ _ h.weight

omit h in
private theorem project (A : SW.Rosen.Mat2 KC) (T : KM) :
    (SW.Rosen.metric A * T * SW.Rosen.metric A) 0 0 = T 3 3 := by
  simp only [Matrix.mul_apply]
  simp [Fin.sum_univ_four,SW.Rosen.metric,SW.Rosen.vec]

theorem sigma :
    Price (d.l.k.w 20000) (d.T 3 3 - d.sigma) := by
  have g := (pitch rfl h.iso h.domain h.taper (fun t _ => h.off t) h.mean).entry 0 0
  rw [Matrix.sub_apply, stress,Solo.Scene.m,project,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Solo.Scene.mom,SW.Rosen.mom,one_smul] at g
  simpa [SW.Rosen.vec,Day.sigma,T] using g

theorem bound :
    Price (-(2*d.l.k.w 200000)) d.T := by
  have g := (Solo.Theory.lane h.iso.good).mean.price h.domain
  change Price (-d.l.k.w 200000 - 10^61*d.l.k.w 2000) d.T at g
  exact g.mono (by penfee [])

theorem valid : d.boost.Valid := by
  have g := (h.range.frame h.domain).valid
  rw [z,axis_eq,PoseChart.boostFrame_axis] at g
  exact g

omit h in
theorem fee :
    d.boost.fee = KC.ofK d.α ^ 4 * KC.ofK |d.frame.det| := by
  have g : (PoseChart.boost d.α).det = d.α ^ 4 := by
    simp [PoseChart.boost, PoseChart.weights, Fin.prod_univ_four]; ring
  change KC.ofK |(d.frame * PoseChart.boost d.α).det| = _
  rw [Matrix.det_mul,g,abs_mul,abs_of_nonneg (by positivity : 0 ≤ d.α ^ 4),
    KC.ofK_mul,KC.ofK_pow,mul_comm]

theorem cost :
    d.p.cost d.slip = (KC.ofK d.α ^ 4)⁻¹ * d.scene.n ^ 2 *
      d.ticket.cost d.seat d.slip Finset.univ := by
  rw [Power.cost,prod,d.ticket.cost_iso d.seat (u:=d.slip) rfl,ite_eq_left h.setup.muted]
  apply congrArg (fun x => (KC.ofK d.α ^ 4)⁻¹ * d.scene.n ^ 2 * x)
  exact mul_mul_mul_comm ..

theorem cost_ne : d.p.cost d.slip ≠ 0 := by
  rw [h.cost]
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ h.valid.α_ne))
    (pow_ne_zero _ h.iso.good.scene.n.ne_zero)) (h.issued.cost_ne _)

theorem charge :
    d.boost.charge d.vac =
      (Badge.step s.lanes * d.scene.n^2 * d.ticket.cost d.seat d.slip Finset.univ) • d.T := by
  have g := h.credit.vac
    (fun _ hj => h.setup.blank _ (d.slip.mem_pool.mp hj)) d.z h.domain
  rw [z,axis_eq,PoseChart.boostFrame_axis,PoseChart.hit_axis, ←axis_eq] at g
  exact g

theorem payout :
    (d.p.cost d.slip)⁻¹ • d.vac =
      d.multiplier • (d.boost.j * d.T * d.boost.jᵀ) := by
  have u := (h.valid.refund_charge d.vac).symm
  rw [h.charge,map_smul,Boost.Frame.refund_apply,smul_smul] at u
  have e : Badge.step s.lanes * d.scene.n^2 * d.ticket.cost d.seat d.slip Finset.univ *
      d.boost.fee⁻¹ = d.p.cost d.slip * d.multiplier := by
    rw [fee,h.cost,multiplier]; ring
  rw [u,e,mul_smul,inv_smul_smul₀ h.cost_ne]

end Good

def F := KC.cmat d.frame

def wt (i) := KC.ofK (PoseChart.weights d.α i)

def D := Matrix.diagonal d.wt

def S : KM := Matrix.single 3 3 d.sigma

theorem wt_three : d.wt 3 = 1 := KC.ofK_one

theorem push :
    d.boost.j * d.T * d.boost.jᵀ = d.F * (d.D * d.T * d.D) * d.Fᵀ := by
  have h : d.boost.j = d.F * d.D := by
    ext i j : 1
    change KC.ofK ((d.frame * PoseChart.boost d.α) i j) = _
    rw [PoseChart.boost,D, Matrix.mul_diagonal, Matrix.mul_diagonal,KC.ofK_mul]
    rfl
  have t : d.Dᵀ = d.D := Matrix.diagonal_transpose _
  rw [h,Matrix.transpose_mul,t]
  simp only [mul_assoc]

theorem main :
    d.F * d.S * d.Fᵀ =
    d.sigma • Matrix.vecMulVec (fun i => d.F i 3) (fun i => d.F i 3) := by
  ext i j : 1
  simp [S,Matrix.mul_apply,Matrix.single,ite_and,Matrix.vecMulVec]
  ring

namespace Good
variable {d} (h : d.Good)
include h

theorem det :
    |d.frame.det|⁻¹ = |d.pen.opt d.q.z d.q.a 0| / |(d.pen.jac d.q.z d.q.a).det| := by
  rw [frame,Wing.frame,clipMat_zero_floor, Matrix.det_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, h.posed.det_adapt,abs_mul,abs_inv,mul_inv_rev,inv_inv,div_eq_mul_inv]

theorem target :
    d.p.target d.l.snap d.q = d.multiplier • (d.F * d.S * d.Fᵀ) := by
  have e : (fun i => d.F i 3) =
      (fun i => KC.ofK (d.pen.jac d.q.z d.q.a i 3)) :=
    funext fun i => congrArg _ (h.posed.frame_last i)
  rw [d.main,e,smul_smul]
  unfold Power.target
  apply congrArg (fun z : KC => z • Matrix.vecMulVec _ _)
  rw [multiplier,← KC.ofK_inv, h.det]
  simp only [pen,κ,Day.sigma,Day.weight,KC.ofK_mul,KC.ofK_neg,KC.ofK_pow,KC.ofK_div]
  rw [show KC.ofK 2 = 2 by norm_num]
  ring

theorem α : Price (d.l.k.w 400000) d.α :=
  h.built.fine.dials.α.price

theorem wt {i} (hi : i ≠ 3) : Price (d.l.k.w 400000) (d.wt i) := by
  rw [Day.wt,PoseChart.weights, ite_eq_right hi]
  split
  · exact (h.α.pow 2).ofK.mono (by penfee [])
  · exact h.α.ofK

theorem wt_zero (i) : Price 0 (d.wt i) := by
  by_cases hi : i = 3
  · rw [hi,d.wt_three]; exact Price.one
  exact (h.wt hi).mono (by penfee [])

theorem center : Price (d.l.k.w 20000) (d.D * d.T * d.D - d.S) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [Matrix.sub_apply,D,Matrix.mul_diagonal,Matrix.diagonal_mul,S]
  by_cases hi : i = 3
  · subst i
    rw [d.wt_three,one_mul]
    by_cases hj : j = 3
    · rw [hj,d.wt_three,mul_one]
      exact h.sigma
    simp [Matrix.single,Ne.symm hj]
    exact ((h.bound.entry _ _).mul (h.wt hj)).mono (by penfee [])
  simp [Matrix.single,Ne.symm hi]
  exact (((h.wt hi).mul (h.bound.entry _ _)).mul (h.wt_zero _)).mono (by penfee [])

theorem result :
    Price (d.l.k.w 9000) ((d.p.cost d.slip)⁻¹ • d.vac - d.p.target d.l.snap d.q) := by
  have a : Price (-(3*d.g.b)) d.F := h.posed.frame.cmat
  have b : Price (-(3*d.g.b)) d.Fᵀ := price_matrix_iff.mpr fun i j => a.entry j i
  have c : Price (0 + -(2*d.g.b)) d.multiplier :=
    (step_exact _).price.ofK.mul h.posed.frame_low.abs.ofK.inv
  rw [h.payout,d.push,h.target,← smul_sub, ← sub_mul, ← mul_sub]
  exact (c.smul ((a.matMul h.center).matMul b)).mono (by penfee [h.built.aligned.entry])

end Good
end Day

theorem estimate {s : Staff} {p : Power s} {l : WZ.Slip s} {c : WZ.Coupon l}
    (hc : c.Good) (hp : p.SetUp l) {q} (hf : l.snap.face p.e q)
    (ha : 0.4 ≤ (l.snap.wing p.e).canvas q.a) (ht : IntK (l.ct - l.snap.clkT p.e q)) :
    Price (l.k.w 9000) ((p.cost l)⁻¹ • c.vac (l.snap.hit p.e q) - p.target l.snap q) := by
  obtain ⟨k,snap,Λ,venue,solo,batch,neg,drum,ink,ct⟩ := l
  have a : solo = true := hp.solo
  have b : neg = false := hp.neg
  subst solo neg
  let l : WZ.Slip s := ⟨k,snap,Λ,venue,true,batch,false,drum,ink,ct⟩
  obtain ⟨g,h⟩ := hc.ready.built
  exact Day.Good.result (d := ⟨p,l,c,q,g⟩) ⟨hp,h,hc,hf,ht,ha⟩

end Power

theorem provides [ElemTheory] [GenericAPI.BoundTheory] [TransferTheory] [FilterTheory]
    [ActorTheory] : Dict.Theory where
  serves := Shop.serves
  κ := Power.κ_price
  power := Power.estimate

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Dict.Mint.provides

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint
