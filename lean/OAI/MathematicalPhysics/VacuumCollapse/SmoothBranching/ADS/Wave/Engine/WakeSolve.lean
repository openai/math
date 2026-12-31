module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBridgeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.ExteriorRHarborLighthouse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBoard
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Station solve and pilot interpolation

Reflecting proof; ADS, station synthesis with screening
(`isynth`).

We solve in parallel at regular and screened levels (for screening,
using one worthy pilot). Interpolate this coupled solution for any
other worthy pilot, then solve with the second room to correct much
smaller residuals. This way we have both:

* control in the physical packet variables too, despite square roots;
* regular solution independent of which pilot we'll actually implement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine.WakeSolve

set_option autoImplicit false

public section
noncomputable section

section
open scoped KArith
open ZoomCalc Screen

section
variable [Zoom]

/-- Root control with relative and additive errors. -/
theorem relative_root {p : ℝ} {a e x y : K}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (he : 0 ≤ e) (l : x ≤ y) (h : y ≤ x + a*x + e)
    (px : Price 0 x) (pa : Price p a) (pe : Price (2*p) e) :
    Price p (K.sqrt y - K.sqrt x) := by
  have b : Price p (a*K.sqrt x + K.sqrt e) :=
    (by simpa only [zero_div, add_zero] using pa.mul px.sqrt : Price p _).add
      (pe.sqrt.mono (by karith))
  have r := K.sqrt_nonneg x
  have s := mul_nonneg ha r
  have v := K.sqrt_nonneg e
  refine b.of_le ?_ ?_
  · apply sub_nonneg.mpr
    rwa [← sq_le_sq₀ r (K.sqrt_nonneg _), K.sq_sqrt hx, K.sq_sqrt (hx.trans l)]
  · rw [sub_le_iff_le_add, ← sq_le_sq₀ (K.sqrt_nonneg _) (add_nonneg (add_nonneg s v) r),
      K.sq_sqrt (hx.trans l)]
    apply h.trans
    karith [K.sq_sqrt hx, K.sq_sqrt hx * a, K.sq_sqrt he, s * r, s * s, v * s, v * r]

end

variable [Request] [Design] [Block]

theorem mass {q : Pilot} (h : q.Worthy) : 0 < q.mass ∧ ExactPrice 0 q.mass := by
  rw [← sub_add_cancel q.mass 1]
  exact ⟨by zprice +sign [h.mass], by zprice [h.mass]⟩

variable [Loom] [Loft]

/-! ## Two rooms -/

open Room (first second)

abbrev reach : ℝ := 0.001 * Jj
abbrev miss : ℝ := 0.002 * Jj
abbrev shadow : ℝ := life - c 132 * lumen
abbrev tide : ℝ := life - c 133 * lumen
abbrev patch : ℝ := 2 * life - c 135 * lumen
abbrev wash : ℝ := life - c 136 * lumen
abbrev foam : ℝ := life - c 137 * lumen

/-- First-room increment, allowed width up to the beginning of
the second room. -/
structure Eligible (u : Sh) : Prop where
  cone : u ∈ Sh.cone first
  wallet : Sh.wallet second.lo reach u

variable {u v x y : Sh}

theorem Eligible.add (h : Eligible u) (g : Eligible v) : Eligible (u+v) :=
  ⟨(Sh.cone_ok _).add h.cone g.cone, h.wallet.add g.wallet⟩

theorem Eligible.smul {a : K} (h : Eligible u) (ha : 0 ≤ a) (hp : Price 0 a) : Eligible (a • u) :=
  ⟨(Sh.cone_ok _).smul ha h.cone, h.wallet.smul0 hp⟩

theorem Eligible.ball (h : Eligible (x - Loft.o)) :
    x ∈ (Sh.wallet second.lo).ball hullSize Loft.o :=
  h.wallet.mono (by price [])

variable [HullLaw]

theorem ws (e : Room) : MonotoneOn Sh.wallet (Set.Icc e.lo e.hi) :=
  Sh.wallet_mono.mono e.aisle

theorem vs (e : Room) : MonotoneOn RResid.wallet (Set.Icc e.lo e.hi) :=
  RResid.wallet_mono.mono e.aisle

theorem through_room : Sh.wallet second.lo ≤ Sh.wallet second.hi :=
  Sh.wallet_mono second.lo_mem second.hi_mem second.space.2.1.le

theorem eligible (hu : u ∈ Sh.cone first) (hw : Sh.wallet first.hi (miss - c 70) u) :
    Eligible u :=
  ⟨hu, (hw.mono (by price [])).incl (Sh.wallet_mono first.hi_mem second.lo_mem
    (by simp only [Room.hi, Room.lo]; price []))⟩

omit [HullLaw] in
theorem Eligible.field [LoftLaws] (h : Eligible (x - Loft.o)) : x ∈ Sh.cone first := by
  simpa only [sub_add_cancel] using (Sh.cone_ok _).add h.cone (Sh.cone_of_lam _ LoftLaws.lam)

variable [Vapor] [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]
variable {p : Option Pilot} {q q' : Pilot} {r : ℝ}

/-- Regular zero coupled to one screened zero with controlled relative
occupation changes. -/
structure Coupled (p : Option Pilot) (x u : Sh) : Prop where
  center : Eligible (x - Loft.o)
  step : Eligible u
  le (i : Site) : u.lam i ≤ x.lam i
  regular : Sh.act none x = 0
  screened : Sh.act p (x + mon tide • u) = 0

/-! ## Finalizing -/

section

variable [LoftLaws] [CloseLaw]

/-- After correction in the second room the occupations remain legal.
With a zero correction this also applies to a first-room solution. -/
theorem Eligible.success (h : Eligible (x - Loft.o))
    (hc : y - x ∈ Sh.cone second)
    (hw : Sh.wallet second.hi reach (y - x))
    (hp : Credible p) (hy : Sh.act p y = 0) :
    y.Success p := by
  have lam i := h.field i
  have inc i := hc i
  simp only [Sh.sub_lam, Pi.sub_apply] at inc
  refine CloseLaw.success hp (hw.sub_trans (h.wallet.incl through_room))
    (fun i => (lam i).1.trans (sub_nonneg.mp (inc i).1)) ?_ hy
  intro i hi
  by_contra! h
  exact hi ((sub_eq_zero.mp ((inc i).2 h.2)).trans ((lam i).2 h.1))

theorem Coupled.success (h : Coupled p x u) : x.Success none :=
  h.center.success (by rw [sub_self]; exact (Sh.cone_ok _).zero)
    (by rw [sub_self]; exact .zero) .none h.regular

end

/-! ## Profile by reinflation -/

section

variable [LoftLaws] [RawAD]

theorem profile [HullBridge] [FitTheory] [Degree.DivisionTheory] [Degree.SensorTheory]
    (hp : Credible p) (h : x.Success p) :
    x.Profile p := by
  have hs := h.toSettled.coast.safe
  have hx := hs.near
  have hr := hs.ridge .one
  have hc := hx.cabin 1
  rw [Sh.sloop_one] at hr hc
  have hd := hx.day_deck
  have hv := HullBridge.divide hd hr hp
  have a := hx.amp
  have hz := a.price.mono (Nat.cast_nonneg _)
  have sq : x.z ^ 2 = x.lam := funext (fun i => K.sq_sqrt (h.lam i))
  have stays : Loft.tray.Stays second.hi x.z :=
    fun i hi => hx.stays i (by rw [← sq]; exact pow_ne_zero _ hi)
  exact {
    success := h
    divide := hv
    admit := fun _ hq ht => hv.admit a hq ht (stays.mono hq)
    ridge := hr.inflate hd hz
    cabin := hc.inflate hz
    G := (hv.inflate a).trans (by rw [sq, ← Sh.G, h.G, Bank.inflate_zero])
    sensor := (hd.sensor_eq a).trans (by rw [sq, ← Sh.sensor, h.sensor])
  }

omit [OptNorm] [SecNorm] [Tidy] [Portal] in
theorem wake [ArcTheory] (hx : x.Settled) (hy : y.Settled)
    (hw : Sh.wallet second.hi wash (x-y))
    (hz : Price foam (x.z - y.z)) :
    x.Wake y := by
  have f := hx.coast.near
  have g := hy.coast.near
  have a := f.amp.price.mono (Nat.cast_nonneg _)
  have b := g.amp.price.mono (Nat.cast_nonneg _)
  have d := (f.day_near g hw.price).inflate a
  have dif := Bank.price_inflate_sub a b hz g.day_deck.x_price
  have m : life - c 138 * lumen ≤ wash - c 113 := by price []
  exact ⟨hw, hz, d.q.mono m, d.u.mono m, d.speed.mono m,
    (d.x.mono m).sub_trans (dif.mono (by price []))⟩

end

/-! ## Moving off a coupling -/

omit [HullLaw] in
theorem Coupled.move {a : K} (h : Coupled p x u) (ha : 0 ≤ a) (pa : Price 0 a) :
    Eligible (x + a • u - Loft.o) := by
  rw [add_sub_right_comm]
  exact h.center.add (h.step.smul ha pa)

theorem Coupled.correct [CloseLaw] [LoftLaws] [RawAD] [ArcTheory]
    {a : K} (h : Coupled p x u) (ha : 0 ≤ a) (pa : Price tide a)
    (hc : y - (x + a • u) ∈ Sh.cone second)
    (hw : Sh.wallet second.hi (2*wash) (y - (x + a • u)))
    (hq : q.Worthy) (hy : Sh.act (some q) y = 0) :
    y.Success (some q) ∧ y.Wake x := by
  have hy := (h.move ha (pa.mono (by price []))).success hc (hw.mono (by price []))
    (.some hq) hy
  refine ⟨hy, wake hy.toSettled h.success.toSettled ?_ ?_⟩
  · apply (hw.mono (by price [])).sub_trans
    rw [add_sub_cancel_left]
    exact ((h.step.wallet.smul pa).mono (by price [])).incl through_room
  · intro i
    have inc := (hc i).1
    have e : y.lam i = x.lam i + a * u.lam i + (y - (x + a • u)).lam i := by
      rw [Sh.sub_lam, Sh.add_lam, Sh.smul_lam, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, add_sub_cancel]
    have pv := h.success.toSettled.coast.near.ledger.lam i
    exact relative_root (h.success.lam i) ha inc (by karith [e, inc, ha * (h.step.cone i).1])
      (e.trans_le (by gcongr; exact h.le i))
      (pv.mono (by price [])) (pa.mono (by price []))
      ((Sh.eye_lam.price hw.price i).mono (by price []))

/-! ## Perturbation of leading system -/

variable [LeadingAdvance] [HullBridge]

section
omit [HullLaw]

theorem error_ball (hp : Credible p) (hr : r ∈ acres) :
    OnBall (Sh.wallet r) (RResid.wallet r) hullSize miss
      (fun x => Sh.act p x - x.model) Loft.o :=
  .of_bound ((HullBridge.hol hr hp).gsub (LeadingAdvance.ball hr).hol)
    (fun _ => HullBridge.error hr hp)

theorem act_ball (hp : Credible p) (hr : r ∈ acres) :
    OnBall (Sh.wallet r) (RResid.wallet r) hullSize (-c 48) (Sh.act p) Loft.o := by
  simpa only [sub_add_cancel] using
    ((error_ball hp hr).weaken (by price [])).add (LeadingAdvance.ball hr)

theorem act_base (hp : Credible p) (hr : r ∈ acres) :
    RResid.wallet r miss (Sh.act p Loft.o) := by
  simpa only [sub_add_cancel] using
    (HullBridge.error hr hp (Wallet.mem_ball.mp Wallet.ball_self)).add (LeadingAdvance.base hr)

theorem act_advances [ArcTheory] (hp : Credible p) (e : Room) :
    Advances Sh.wallet RResid.wallet (Sh.cone e) e.lo e.hi (c 70) 10 (difZ (Sh.act p) Loft.o) :=
  (LeadingAdvance.advances e).perturb (fun _ hr => LeadingAdvance.ball (e.aisle hr))
    (fun _ hr => error_ball hp (e.aisle hr)) (by price [])

end

variable [ArcTheory]

theorem couple [LoftLaws] (hp : Credible p) : ∃ x u, Coupled p x u := by
  obtain ⟨u, cu, v, cv, wu, wv, hx, hy⟩ := (act_advances .none first).solve_pair (Sh.cone_ok _)
    (by norm_num) (ws _) (vs _) (fun _ hr => act_ball .none (first.aisle hr))
    (fun _ hr => HullBridge.hol (first.aisle hr) hp)
    (fun _ hr _ hz => (HullBridge.screen (first.aisle hr) hp hz).mono (by price []))
    (.mon tide) (by price []) (by price []) (by price []) (by price [])
    le_rfl first.space.2.1 le_rfl (act_base .none first.lo_mem)
  have hu := eligible cu wu
  refine ⟨_, _, ?_, hu, fun i => ?_, hx, hy⟩
  · rw [add_sub_cancel_left]; exact hu.add (eligible cv wv)
  · rw [Sh.add_lam, LoftLaws.lam, zero_add, Sh.add_lam, Pi.add_apply]
    exact le_add_of_nonneg_right (cv i).1

theorem mop (hp : Credible p) (hx : Eligible (x - Loft.o))
    (he : RResid.wallet second.lo patch (Sh.act p x)) :
    ∃ y, Sh.act p y = 0 ∧ y - x ∈ Sh.cone second ∧
      Sh.wallet second.hi (2*wash) (y - x) := by
  obtain ⟨y, hy, hc, hw⟩ := (act_advances hp second).solve (y := 0) (q := patch)
    (Sh.cone_ok _) (by norm_num) (ws _) (vs _) (fun _ hr => act_ball hp (second.aisle hr))
    (by price []) (by price []) (by price []) le_rfl second.space.2.1 le_rfl hx.wallet
    (by rwa [sub_zero])
  exact ⟨y, hy, hc, hw.mono (by price [])⟩

omit [HullLaw] in
theorem Coupled.interpolate (h : Coupled (some q) x u) (hq : q.Worthy) (hq' : q'.Worthy)
    (hc : Price 0 (q'.mass / q.mass)) :
    RResid.wallet second.lo patch
      (Sh.act (some q') (x + (q'.mass / q.mass * mon tide) • u)) := by
  have r := second.lo_mem
  have b : OnBall (Sh.wallet second.lo) (RResid.wallet second.lo) hullSize shadow
      (fun y => Sh.act (some q) y - Sh.act none y) Loft.o :=
    .of_bound ((HullBridge.hol r (.some hq)).gsub (HullBridge.hol r .none))
      (fun _ => HullBridge.screen r (.some hq))
  have t : Sh.wallet second.lo (tide + reach) (x + mon tide • u - x) := by
    rw [add_sub_cancel_left]; exact h.step.wallet.smul (.mon _)
  have hy := h.move (mon_pos tide).le ((Price.mon tide).mono (by price []))
  simpa only [add_sub_cancel_left, ← mul_smul] using
    (act_ball .none r).interp (q := patch) hc b
      (fun _ hw => (HullBridge.screen_sub r hq' hq hw).mono (by price []))
      h.center.ball hy.ball h.regular h.screened t (by price []) (by price [])

variable [CloseLaw] [LoftLaws] [RawAD] [FitTheory] [Degree.DivisionTheory] [Degree.SensorTheory]

theorem Coupled.pilot (h : Coupled (some q) x u) (hq : q.Worthy) (hq' : q'.Worthy) :
    ∃ y : Sh, y.Profile (some q') ∧ y.Wake x := by
  obtain ⟨p, e⟩ := mass hq
  obtain ⟨p', e'⟩ := mass hq'
  have ha := mul_nonneg (div_nonneg p'.le p.le) (mon_pos tide).le
  have pa : Price tide (q'.mass / q.mass * mon tide) := by zprice [e, e']
  obtain ⟨y, hy, hc, hw⟩ := mop (.some hq') (h.move ha (pa.mono (by price [])))
    (h.interpolate hq hq' (by zprice [e, e']))
  obtain ⟨s, w⟩ := h.correct ha pa hc hw hq' hy
  exact ⟨_, profile (.some hq') s, w⟩

/-! ## Regular solution -/

theorem exists_cleared : ∃ _ : Cleared, ClearedSuccess := by
  by_cases w : ∃ q : Pilot, q.Worthy
  · obtain ⟨q, hq⟩ := w
    obtain ⟨x, _, h⟩ := couple (.some hq)
    let : Cleared := ⟨x⟩
    exact ⟨⟨x⟩, profile .none h.success, fun _ => h.pilot hq⟩
  obtain ⟨x, _, h⟩ := couple .none
  let : Cleared := ⟨x⟩
  exact ⟨⟨x⟩, profile .none h.success, fun _ hq => (w ⟨_, hq⟩).elim⟩

@[instance_reducible, expose] def makeCleared : Cleared :=
  exists_cleared.choose

attribute [local instance] makeCleared

theorem makeClearedSuccess : ClearedSuccess :=
  exists_cleared.choose_spec

end

section
open Screen

/-! ## Screened solution after pilot choice -/

variable [Request] [Design] [Block] [Loom] [Loft] [Vapor]
  [OptNorm] [SecNorm] [Tidy] [Portal] [Through] [Turn] [Wish]
  [Cleared] [ClearedSuccess] [Beacon] [BeaconOK]

@[instance_reducible, expose] def makeLit : Lit :=
  ⟨(ClearedSuccess.carry _ BeaconOK.worthy).choose⟩

attribute [local instance] makeLit

theorem makeLitSuccess : LitSuccess :=
  let h := (ClearedSuccess.carry _ BeaconOK.worthy).choose_spec
  ⟨h.1, h.2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.Engine.WakeSolve.makeCleared
  SmoothBranching.ADS.Wave.Engine.WakeSolve.makeClearedSuccess
  SmoothBranching.ADS.Wave.Engine.WakeSolve.makeLit
  SmoothBranching.ADS.Wave.Engine.WakeSolve.makeLitSuccess

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Engine.WakeSolve
