module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisProgram

/-!
# The purchased columns

Apply the leading stress computation to read what we have bought,
and synthesis to order waveforms so as to prescribe moments.
Using boosted coordinates and the density with its determinant fee:

* The **turn** of each measured pair agrees with the
  screen moment formula (and the pair itself passes the
  size and trace screens). Summing over words buys a chosen
  tensor mod Q, with accuracy at the small retry gain.
* At a solo velocity, one measurement buys a chosen scalar
  multiple of the plane stress; the growth allowed there
  is smaller. If the waveform is completely static, we can
  also read its trace and tilt to enhanced accuracy.
* Besides the leading asymptotics we get the high-accuracy
  divergence required for the compatibility iteration.

This realizes exactly the stage requests; conclude pressure matching.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop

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

open Solo
variable [Stave.Theory] [ArcTheory] [PoseChart.Theory] [Cal.ZoomTheory] [EE.Theory]
variable [IntegrationTheory] [DigitTheory] [Solo.Theory]

variable {s : Shop y ι} {k : ℕ} {r : ℝ} {b : Bool}
variable {x : Site ι} {z : K4}

open Pen Pen.Print Stress
variable [StressTheory]

/-! ## Measuring a pair -/

namespace Order
variable (o : s.Order false)

theorem hz (x) :
    (o.band x).refHz = fun j => KC.ofK ((o.pigment x).wt j) := by
  funext j
  change KC.ofK (((1 : ℤ) : K) * _) = _
  rw [Int.cast_one,one_mul]
  rfl

theorem velocity (x) :
    (o.band x).v = fun j a => KC.ofK ((o.pigment x).t j a) := rfl

theorem kappa (x w) :
    Stress.kappa (s.scene x) (o.band x) w (Solo.axis x.2) =
      Program.kappa s.toSleeve x.1 x.2 o.l w := by
  have ha (z) : (s.scene x).amp z = KC.ofK ((uncurry s.area (s.hop x.1 z))⁻¹) := rfl
  have hb (z) : (s.scene x).pol z = KC.cmat (uncurry s.pol (s.hop x.1 z)) := rfl
  rw [Stress.kappa,o.hz,o.velocity,ha,hb,screen_hop,G_hop,hop_solo]
  rfl

def scalar (r : ℝ) (x : Site ι) (t : K) : KC :=
  Program.scalar s.toSleeve x.1 t o.l (o.code r x)

def moment (r : ℝ) (x : Site ι) : Mat KC :=
  Program.moment s.toSleeve x.1 x.2 o.l (o.code r x)

def due (o' : s.Order false) (r : ℝ) (x : Site ι) (w : Pols) : Mat KC :=
  Program.kappa s.toSleeve x.1 x.2 o.l w • (o.moment r x - o'.moment r x)

namespace Valid
variable {o} (v : o.Valid k r)
include v

theorem balance (x) : Balance (o.pigment x).t (o.pigment x).wt 0 :=
  (v.live.lic.built _).badged.balance _ v.solo

omit v in
private theorem screen (o : s.Order false) (x) :
    Stress.screen (o.band x) (o.band x).refHz =
    KC.cmat (momentL (o.pigment x).t (o.pigment x).wt) := by
  rw [Stress.screen,o.hz,o.velocity]
  ext a b : 1
  simp [momentL,Matrix.sum_apply,Matrix.vecMulVec_apply,KC.ofK_sum]

theorem conserve (x) : Stress.screen (o.band x) (o.band x).refHz = 0 := by
  rw [screen,(v.balance x).matrix,KC.cmat_zero]

variable (m : s.Manned x)
include m

theorem scalar (t) :
    meanPay (o.word x) (o.lane r x) (Solo.axis t) = o.scalar r x t := by
  rw [meanPay,avg]
  exact wash_congr fun _ hv => v.pay_tx m hv t

theorem moment :
    meanMoment (s.scene x) (o.band x) (o.word x) (o.lane r x) (Solo.axis x.2) =
      o.moment r x := by
  rw [meanMoment,avg]
  refine wash_congr fun z hz => ?_
  rw [v.pay_tx m hz,v.moment_tx m hz]
  rfl

variable {o' : s.Order false} (v' : o'.Valid k r) {w : Pols}
variable (same : o'.band x = o.band x) (e : o.word x = w) (g : o'.word x = w)
variable (price : ∀ t, (x.1,t) ∈ s.stage.U 0 →
  Price (s.key.w 10000) (o.scalar r x t - o'.scalar r x t))

include v'

omit m in
theorem can_sub : s.Can (k+1) (o.pay r - o'.pay r) := by
  rw [sub_eq_add_neg]
  exact v.live.can_add v.steps v.can v'.can_neg

theorem div_sub :
    Price s.stage.hard (s.stage.divergence (o.pay r - o'.pay r) x) := by
  rw [Live.divergence_sub v.wide v'.wide m.mem.1]
  exact (v.tx_div m).sub (v'.tx_div m)

include same e g price

theorem pairing :
    Pairing (s.scene x) (o.band x) w (s.hall x) (o.lane r x) (o'.lane r x)
      (s.key.w 10000) where
  size := Fintype.card_fin _
  conserve := v.conserve _
  aperture := m.aperture
  chord := m.chord
  left := by rw [← e]; exact v.side m
  right := by rw [← g,← same]; exact v'.side m
  large := by rw [scene_p]; penfee []
  small := by rw [scene_w]; penfee []
  pay t ht := by
    have a := v.scalar m t
    have b := v'.scalar m t
    rw [e] at a
    rw [g] at b
    rw [a,b]
    exact price _ (axis_hall.mp ht)

/-- The paired charge buys an accurate derivative, the kappa moment. -/
theorem edge :
    s.stage.Tx r (jewel r • o.due o' r x w) (o.pay r - o'.pay r) x := by
  have h := StressTheory.transaction (v.pairing m v' same e g price) m.hall
  have im : s.Image x r _ ((o.lane r x).mean (s.scene x) - (o'.lane r x).mean (s.scene x)) :=
    (v.image m).sub (v'.image m)
  refine ⟨v.div_sub m v', ?_, ?_, ?_⟩
  · rw [im.stress]
    exact ((jewel_exact r).price.smul h.stress).mono (by
      rw [scene_N]; dsimp only [stage]; penfee [])
  · rw [im.trace]
    exact ((jewel_exact r).price.mul h.trace).mono (by dsimp only [stage]; penfee [])
  · refine ⟨0,?_⟩
    rw [zero_smul,sub_zero,im.turn,← smul_sub]
    have a := v.moment m
    have b := v'.moment m
    rw [e] at a
    rw [same,g] at b
    have t := h.turn
    rw [a,b,Order.kappa] at t
    exact ((jewel_exact r).price.smul t).mono (by dsimp only [stage]; penfee [])

end Valid
end Order

/-! ## Buying a screen stripe -/

structure Stack (_s : Shop y ι) where
  d : Fin 4
  r : ℝ
  f : View ι
  g : Pols → Bool → View ι

namespace Stack
variable (u : s.Stack)

structure Booked (k : ℕ) : Prop where
  live : s.Live
  steps : k < s.stage.steps
  level : s.stage.floor ≤ u.r
  program : Program.Physical s.key s.toSleeve (s.P k) (s.batch false) u.d u.f u.g

def order (w : Pols) (a : Bool) : s.Order false where
  l := s.txLane (if a then u.d else 0) w
  wave := u.g w a

def due (x : Site ι) (w : Pols) : Mat KC :=
  (u.order w true).due (u.order w false) u.r x w

def pay (w : Pols) : Banknote ι :=
  (u.order w true).pay u.r - (u.order w false).pay u.r

namespace Booked
variable {u} (h : u.Booked k)
include h

theorem valid (w a) : (u.order w a).Valid k u.r where
  live := h.live
  steps := h.steps
  level := h.level
  permit := open_tx
  lane := s.lane_tx _ w
  booked := (h.program.stitch w a).mem
  guarded := (h.program.stitch w a).guard
  price := (h.program.stitch w a).paid
  clean := by simp

theorem pigment (w a x) :
    (u.order w a).pigment x =
      txnPaint s.mill.ζ 0 0 (offset (s.knobs 150) (if a then u.d else 0)) false w :=
  h.live.txPaint ..

theorem word (w a x) : (u.order w a).word x = w := by
  funext j
  rw [Order.word,h.pigment]; rfl

theorem same (w x) : (u.order w false).band x = (u.order w true).band x := by
  simp only [Order.band,h.pigment]
  rfl

/-- Calibrate along the whole ray with this very code. -/
theorem receipt {t} (ht : (x.1,t) ∈ s.stage.U 0) :
    Program.Receipt s.key s.toSleeve (s.batch false) u.d x.1 t
      (fun w a => (u.order w a).code u.r x) (u.f x.1 t) :=
  h.program.receipt ht.1 ht.2.lower _ (fun w a => (h.valid w a).hired x)

theorem word_pay (w) : s.Can (k+1) (u.pay w) :=
  (h.valid _ _).can_sub (h.valid _ _)

theorem word_tx (w) (hx : x ∈ s.stage.U 0) :
    s.stage.Tx u.r (jewel u.r • u.due x w) (u.pay w) x :=
  (h.valid w true).edge ⟨h.live,hx⟩ (h.valid _ _) (h.same w x)
    (h.word ..) (h.word ..) (fun _ ht => (h.receipt ht).scalar w)

/-- Buy this component, scaled by the jewel. -/
theorem stripe : s.Stripe k u.r u.d u.f := by
  refine ⟨∑ w, u.pay w, h.live.can_sum h.steps (fun _ _ => h.word_pay _),fun x hx => ?_⟩
  have t : s.stage.Tx u.r (∑ w, jewel u.r • u.due x w) (∑ w, u.pay w) x :=
    h.live.tx_sum h.steps hx.1 (fun _ _ => h.word_pay _) (fun _ _ => h.word_tx _ hx)
  obtain ⟨z,p⟩ := (h.receipt (x:=x) hx).moment
  apply tx_change t (z := jewel u.r * z)
  rw [← Finset.smul_sum,mul_smul,mul_smul,← smul_sub,← smul_sub]
  exact ((jewel_exact u.r).price.smul p).mono (by dsimp only [stage]; penfee [])

end Booked
end Stack

variable [ProgramTheory]

theorem Live.stripe (h : s.Live) (hk : k < s.stage.steps)
    (hr : s.stage.floor ≤ r) (d f) (hf : s.P k f) (hp : s.Paid 0 f) :
    s.Stripe k r d f := by
  have g : Program.Setup s.key s.toSleeve s.knobs :=
    ⟨h.licensed,h.mill,h.lic.setting⟩
  obtain ⟨wave,p⟩ := ProgramTheory.physical g (h.terrain hk.le) (s.batch false) d hf hp
  exact Stack.Booked.stripe (u:=⟨d,r,f,wave⟩) ⟨h,hk,hr,p⟩

/-! ## Solo price calculation -/

namespace Bias

theorem beacon {d : Key} {s : Staff} {p : Snap s K} {g}
    (h : p.mill.Badged d g) (e i z a) {w : KC} (hw : Price (-d.w 3000) w) :
    Price (d.w 30000)
      (KC.ofK (wash fun v => (p.badge e i (plot i z a v)).glow ^ 2) * w -
        Program.beacon * w) := by
  rw [← sub_mul,← KC.ofK_sub]
  exact ((ProgramTheory.pulse_sq h e i z a).ofK.mul hw).mono (by penfee [])

variable {c : Solo.Scene} {e : Band (Fin 2)} {L : Solo.Lane (Fin 2)} {v : Fin 2 → KC}

private theorem momentum (q : Iso c e v L) (hz : z ∈ c.D) :
    Price (-(3*c.g)) (c.mom v 1 z) := by
  have a := q.good.scene
  have b := a.tariff.g_pos
  have pv : Price (-c.g) v := q.velocity 0 ▸ q.good.band.v 0
  have half : Price 0 (EE.half : KC) := by
    simpa [EE.half,map_ofNat] using (Price.real (2:ℝ)⁻¹).ofK
  have m := (a.G.price hz).mulVec pv
  rw [Scene.mom,SW.Rosen.mom,one_smul]
  intro i
  fin_cases i
  · exact Price.one.mono (by linarith)
  · exact (pv 0).mono (by linarith)
  · exact (pv 1).mono (by linarith)
  · exact (half.mul (Price.sum fun i _ => (pv i).mul (m i))).mono (by linarith)

theorem pitch {d : Key} (ht : c.toTariff = Seat.tariff d)
    (q : Iso c e v L) (hz : z ∈ c.D) (hf : c.taper z = 1)
    (hom : ∀ t ∈ L.window, ∀ i, (L.line t).input i z 1 = 0)
    {a : KC} (ha : Price (d.w 30000) (meanPay 0 L z - a)) :
    Price (d.w 20000) (stress c (L.mean c) z -
      (-2 * a) • Matrix.vecMulVec (c.mom v 1 z) (c.mom v 1 z)) := by
  have hp : Price (-(3*c.g) + -(3*c.g))
      (Matrix.vecMulVec (c.mom v 1 z) (c.mom v 1 z)) :=
    fun i j => (momentum q hz i).mul (momentum q hz j)
  have g := StressTheory.iso q hz hf hom
  rw [ht] at hp g
  have t := (((Price.ofNat 2).neg.mul ha).smul hp)
  dsimp only [Seat.tariff] at t g
  rw [mul_sub,sub_smul] at t
  have y := (g.mono (show d.w 20000 ≤ _ by penfee [])).add (t.mono (by penfee []))
  rwa [sub_add_sub_cancel] at y

end Bias

theorem radio_hz {w : Weights K} (hw : w 0 = 1) (G v optic) :
    (radio true false G v w optic).refHz 0 ^ 2 = 1 := by
  change KC.ofK (((1 : ℤ) : K) * w 0) ^ 2 = _
  simp [hw]

/-! ## Buying at an isolated velocity -/

variable [DSL.ChartTheory]

namespace Tune.Asked
variable {u : s.Tune} (q : u.Asked k)
include q

theorem pigment (x) : u.order.pigment x = soloPaint u.i :=
  q.live.soloPaint ..

theorem word (x) : u.order.word x = 0 := by
  funext j
  rw [Order.word,q.pigment]
  rfl

theorem off_color (x v j z) :
    ((u.order.lane u.r x).line v).input j z 1 = 0 := by
  rw [Order.input,q.word,Pi.zero_apply,Pi.single_eq_of_ne (by decide)]

variable (m : s.Manned x)
include m

theorem test :
    Iso (s.scene x) (u.order.band x) (iso u.i) (u.order.lane u.r x) where
  good := (q.valid.rich m).good
  velocity i := by
    rw [Order.band,q.pigment]
    exact funext (iso_cast u.i)
  hz := by
    rw [Order.band,q.pigment]
    exact radio_hz rfl ..

theorem mean :
    Price (s.key.w 30000)
      (meanPay 0 (u.order.lane u.r x) (Solo.axis x.2) -
        Program.beacon * u.order.wave x.1 x.2) := by
  have g := q.valid.mean_iso m
  rw [q.word] at g
  rw [g]
  exact Bias.beacon (q.live.lic.built _).badged _ _ _ _
    ((q.price m.mem.1).mono (by penfee []))

theorem stress :
    Price (u.r+100*s.stage.gain) (s.stage.stress (u.order.pay u.r) x -
      u.f x • Matrix.vecMulVec (s.stage.mom (iso u.i) x) (s.stage.mom (iso u.i) x)) := by
  rw [(q.valid.image m).stress,← q.reads m.mem,mul_smul,← smul_sub]
  have p := Bias.pitch rfl (q.test m) m.domain (m.taper m.hall)
    (fun _ _ _ => q.off_color ..) (q.mean m)
  rw [mom] at p
  exact ((jewel_exact u.r).price.smul p).mono (by dsimp only [stage]; penfee [])

/-- If the order is completely quiet, it passes static tests
to the enhanced accuracy. -/
theorem static (a : Actor.StillOn u.f s.stage.D) :
    Price (u.r+s.stage.N-s.stage.b) (s.stage.trace (u.order.pay u.r) x) ∧
    Price (u.r+s.stage.N-s.stage.b) (s.stage.tilt (iso u.i) (u.order.pay u.r) x) := by
  rw [(q.valid.image m).trace,(q.valid.image m).tilt]
  obtain ⟨h,g⟩ := StressTheory.hold (q.test m) m.aperture (q.hall_flat m a) m.hall
  have e : u.r+s.stage.N-s.stage.b ≤ u.r+((s.scene x).N-10^80*(s.scene x).p) := by
    rw [scene_N,scene_p]
    dsimp only [stage]
    penfee []
  exact ⟨((jewel_exact u.r).price.mul h).mono e, ((jewel_exact u.r).price.smul g).mono e⟩

theorem reading :
    s.stage.Iso (iso u.i) u.r u.j u.f (u.order.pay u.r) x where
  divergence hx := q.valid.skim_div m hx (q.skim_flat m)
  stress := q.stress m
  static_divergence a := q.valid.hall_div m (q.hall_flat m a)
  static_trace a := (q.static m a).1
  static_tilt a := (q.static m a).2

omit m in
theorem note : ∃ T, s.Can (k+1) T ∧ ∀ x ∈ s.stage.U 0,
    s.stage.Iso (iso u.i) u.r u.j u.f T x :=
  ⟨_,q.valid.can,fun _ hx => q.reading ⟨q.live,hx⟩⟩

end Tune.Asked

/-! ## Conclusion via the stage -/

variable [ElemTheory] [GenericAPI.BoundTheory] [TransferTheory] [FilterTheory]

theorem Live.writes (h : s.Live) : s.stage.Writes where
  neutral _ := h.neutral
  transaction _ hk _ hr := h.transaction hk (h.stripe hk hr)
  span := by
    cases e : s.useIso
    · exact Or.inl (h.noIso e)
    · right
      intro k hk r hr j _ i f hf a p
      exact Tune.Asked.note (u:=⟨j,i,r,f⟩) ⟨h,ProgramTheory.beacon_exact,e,hk,hr,hf,p,a⟩

theorem serves [ActorTheory] (setup : s.Setup) (lic : s.Licensed)
    (bank : s.Holds s.Receipt) : s.Serves :=
  have h : s.Live := ⟨setup,Classical.epsilon_spec lic,bank⟩
  h.serves h.writes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Mint.Shop
