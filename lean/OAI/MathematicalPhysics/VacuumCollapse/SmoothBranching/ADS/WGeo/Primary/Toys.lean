module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Socket

/-!
# Tangents from pose motions

Part of reflecting proof; ADS §H. Now add a finite family of tangent
vectors ("toys") in the compensated system. These are on track and
homogeneous for the cable/miss operator, inducing prescribed pose
velocity (there is no boundary restriction yet). Their columns
recover precisely the motion of the knobs; so if we measure the lock
map of `Socket` on the toy, it's minus the bordered differential
in our finite-dimensional crossing.

We make these tangents by differentiating solved configurations at
very small pose velocities, so the tube placements don't change. Then
we adjust phases. We need the output relative to the **fixed**
reference canopy (of the input equilibrium); a time shift term is
then observed in pinning. We also need to know the change in flat
velocity, with the cost coming from a much larger pose-movement
scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open scoped KArith
open ZoomCalc Wave Wave.Mem Pack

-- Shared assumptions throughout these internal lemmas.

set_option linter.unusedSectionVars false
variable [Request] [Design] [Book] [Block] [Loom] [Through]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [KmanTheory] [KBridgeTheory]
  [KIPTheory] [FitTheory] [PoseTheory]
  [UniformPair] [Preset] [PresetOK] [WeatherTheory]
variable [QuadTheory] [SobTheory] [CLogTheory]
  [AFTheory] [WeaveTheory] [Kinematics] [TubeTheory] [MomentTheory] [RibbonTheory]
  [SingleTheory] [WardLaw] [ThroughTheory]
open Wave.SingleTheory Pose
variable {p : Pose} {w : ℝ} {x y : Sheaf}

variable [CellarTheory] [HighCellarTheory] [FrontTheory] [BalanceTheory] [CrossingTheory]
variable [Prime] [Selection] [PrimeLaws] [PrimeOK] [PrimeKT]

open WGeo.Prime hiding delta
open Selection
variable {a b : Aux}

open Wave.Engine

/-! ## KT along curves -/

def Range.purse (hw : Range w) : Wallet Bud :=
  ⟨fun q b => BFit w b ∧ Price q b, hw.group.cash⟩

lemma Range.air (hw : Range w) {z} (hz : BFit w z) : z.Air :=
  ⟨_, _, _, _, hw.perfect.deck, le_top, hz⟩

variable {q : ℝ}

lemma Range.purse_zero (hw : Range w) {z} : z ∈ hw.purse.ball q 0 ↔ BFit w z ∧ Price q z := by
  rw [Wallet.mem_ball, sub_zero]; rfl

lemma Range.purse_around (hw : Range w) {z} :
    z ∈ hw.purse.ball q stem.toBud ↔ BFit w z ∧ Price q (z - stem.toBud) :=
  ⟨fun h => ⟨sub_add_cancel z stem.toBud ▸ h.1.add hw.perfect.fits, h.2⟩,
    fun h => ⟨h.1.sub hw.perfect.fits, h.2⟩⟩

lemma Range.G_ball (hw : Range w) (hq : q ≤ 0) :
    OnBall hw.purse (Wallet.cash Sheaf) q (10*q-c 25) Bud.G 0 :=
  .of_bound
    (fun _ ha hm => (hw.group.arc (fun _ ht => (hw.purse_zero.mp (hm ht)).1) ha
      (fun _ ht => (hw.purse_zero.mp (hm ht)).2)).1)
    (fun _ hz => let ⟨h, g⟩ := hw.purse_zero.mp hz
                 ((CellarTheory.solo (hw.air h)).price g hq).1)

lemma Range.G_path (hw : Range w) {f : K → Bud} {d}
    (ha : Arc f) (hz : f 0 = stem.toBud)
    (h : ∀ t ∈ delta, BFit w (f t)) (hp : ∀ t ∈ delta, Price q (f t))
    (hd : HasDifZ f 0 1 d) :
    HasDifZ (fun t => (f t).G) 0 1 (stem.dG d) := by
  rw [Stem.dG, ←hz, ←hd.difZ]
  exact (hw.G_ball (min_le_right q 0)).path ha fun _ ht =>
    hw.purse_zero.mpr ⟨h _ ht, (hp _ ht).mono (min_le_left ..)⟩

lemma Range.ear_ball (hw : Range w) :
    OnBall hw.purse (Wallet.cash Word) (c 26) (-(c 27 : ℝ)) (fun z => (stem.put z).ears) stem.toBud :=
  .of_bound
    (fun _ ha hm => (hw.ex.near_arc (fun _ ht => (hw.purse_around.mp (hm ht)).1) ha
      (fun _ ht => (hm ht).2)).fst)
    (fun _ hz => (hw.ex.near_price (hw.purse_around.mp hz).1 hz.2).1)

lemma Range.pin_ball (hw : Range w) :
    OnBall hw.purse (Wallet.cash GeoVec) (c 26) (-(c 27 : ℝ)) (fun z => (stem.put z).pins) stem.toBud :=
  .of_bound
    (fun _ ha hm => (hw.ex.near_arc (fun _ ht => (hw.purse_around.mp (hm ht)).1) ha
      (fun _ ht => (hm ht).2)).snd)
    (fun _ hz => (hw.ex.near_price (hw.purse_around.mp hz).1 hz.2).2)

/-! ## Reading the posed solution with fixed pins -/

lemma ears_fixed (hp : p.Valid) :
    (stem.put (cell p).toBud).ears = p.ears :=
  (posed hp).ears

private lemma pin_change (s : Stem) (hs : Seated p s) (i : Chamber) (k) :
    (stem.put s.toBud).pins (peg i) k =
    if k=0 then p.1 i - pose.1 i else 0 := by
  let j := peg i
  let s' := stem.put s.toBud
  have hp := hs.peg_pin i
  have hp' : s'.Pin j := prime_seated.peg_pin i
  have h := congrFun (congrFun hs.ready.pins j) k
  rw [Stem.pins, ite_eq_left hp, Pi.zero_apply, Pi.zero_apply] at h
  rw [Stem.pins, ite_eq_left hp']
  have b (l) : s'.body l = s.body l := by
    unfold Stem.body; rw [hs.can, show s'.can = _ from PrimeLaws.can];rfl
  have a : s'.can.impact j = s.can.impact j := by
    rw [hs.can, show s'.can = _ from PrimeLaws.can];rfl
  split
  · rename_i e; subst k
    let z := s.wave j
    let d := p.1 i - pose.1 i
    have g : s'.pinOp j z 0 = s.pinOp j z 0 + d • mADens 1 z := by
      simp only [Stem.pinOp, arr4_0]
      rw [show s'.can.τ j = _ from prime_seated.tau i, hs.tau i]
      dsimp only [d, T]
      rw [sub_smul]
      abel
    change (kip2 z (s'.pinOp j z 0)).re / waveMass z = d
    rw [g, kip2_add_right, kip2_real_right, KC.add_re, KC.smul_re, add_div, h,
      zero_add, show (kip2 z (mADens 1 z)).re = _ from (rfl : _ = waveMass z)]
    exact mul_div_cancel_right₀ d (hs.ready.mass_pos hp.1).ne'
  · rename_i hk
    have g : s'.pinOp j (s.wave j) k = s.pinOp j (s.wave j) k := by
      simp only [Stem.pinOp, a, b]
      fin_cases k
      · contradiction
      all_goals rfl
    change (kip2 (s.wave j) (s'.pinOp j (s.wave j) k)).re / waveMass (s.wave j) = _
    rwa [g]

/-! ## Very short movements -/

structure Small (v : Pose) : Prop where
  cost : Price (c 31) v

variable {v : Pose} {t : K}

namespace Trip

def run (v : Pose) (t : K) := pose + t • v

def journey (v : Pose) (t : K) := cell (run v t)
def config (v : Pose) (t : K) := (journey v t).toBud
def geo (v : Pose) (t : K) := knobs (run v t)

def raw (v : Pose) : Aux := ⟨difZ (config v) 0 1, difZ (geo v) 0 1, 0⟩

lemma run₀ (v) : run v 0 = pose := by simp [run]
lemma journey₀ (v) : journey v 0 = stem := by rw [journey, run₀, cell_eq]
lemma cfg₀ (v) : config v 0 = stem.toBud := by rw [config, journey₀]
lemma geo₀ (v) : geo v 0 = 0 := by rw [geo, run₀, knobs_zero]

lemma valid (hv : Price 300 v) (ht : t ∈ delta) : (run v t).Valid :=
  Inside.move tuned.inside (by norm_num) hv ht

lemma arc (hv : Price 300 v) : Arc (journey v) ∧ Arc (geo v) :=
  let g := motion tuned.inside (hv.mono (by norm_num))
  ⟨g.2.2.2 hv, g.2.2.1⟩

def recordV (v : Pose) (t : K) := ((journey v t).chart, geo v t)

lemma record_arc (hv : Price 300 v) :
    ArcBall (Wallet.cash _) (-(c 24 : ℝ)) (recordV v) :=
  ⟨⟨(arc hv).1, (arc hv).2⟩, fun _ ht => let h := posed (valid hv ht)
                                     ⟨h.ready.price, h.knobs.mono (by price [])⟩⟩

end Trip

open Trip
namespace Small

variable (h : Small v)
include h

lemma tiny : Price 300 v := h.cost.mono (by price [])

lemma ok (ht : t ∈ delta) : (run v t).Valid := Trip.valid h.tiny ht
lemma data (ht : t ∈ delta) :
    Posed (run v t) (sky (run v t)) (journey v t) (geo v t) := posed (h.ok ht)

lemma config_arc : Arc (config v) := (Trip.arc h.tiny).1.1

lemma diff (ht : t ∈ delta) :
    Price (c 30) (recordV v t - recordV v 0) := by
  have hv : Price 300 (mon (-(2*c 30 : ℝ)) • v) := ((Price.mon _).smul h.cost).mono (by price [])
  have hp : Price (2*c 30) (t * mon (2*c 30)) :=
    by simpa using (mem_delta.mp ht).price.mul (.mon (2*c 30))
  have g := ((record_arc hv).first (by price []) hp).price
  simp only [recordV, journey, geo, run, zero_smul, mul_smul, mon_neg, smul_inv_smul₀ (mon_pos _).ne'] at g ⊢
  exact g.mono (by price [])

lemma X_state (ht : t ∈ delta) : Nice pose base (config v t).X := by
  have n := nice (h.ok ht)
  have d : Price 10 (run v t - pose) :=
    run₀ v ▸ (move_price h.cost pose ht).mono (by price [])
  exact {n with toTest := n.transport tuned.valid d}

lemma close (ht : t ∈ delta) :
    config v t ∈ range_base.purse.ball (c 30) stem.toBud := by
  have d : Price (c 30) (config v t - config v 0) := (h.diff ht).1.1
  have f := (h.data ht).ready
  exact range_base.purse_around.mpr
    ⟨⟨show stem.can.Mobile base (journey v t).lam from f.lam ▸ Canopy.Mobile.zero,
      f.fits.W, (h.X_state ht).fit⟩, cfg₀ v ▸ d⟩

lemma geo_ball : ArcBall (Wallet.cash _) (c 30) (geo v) where
  arc := (Trip.arc h.tiny).2
  bound _ ht := by
    have d : Price (c 30) (geo v _ - geo v 0) := (h.diff ht).2
    rw [geo₀, sub_zero] at d
    exact d

lemma cell_d : HasDifZ (config v) 0 1 (raw v).y :=
  (arc_wallet_jet h.config_arc (fun _ => h.close)).1
lemma cell_wallet : range_base.purse (c 30) (raw v).y :=
  (arc_wallet_jet h.config_arc (fun _ => h.close)).2.1

lemma geo_d : HasDifZ (geo v) 0 1 (raw v).geo := h.geo_ball.hasDifZ zero_mem_delta

lemma raw_price : Price (c 30) (raw v) :=
  ⟨h.cell_wallet.price, (h.geo_ball.deriv.bound _ zero_mem_delta).price,
    show Price _ (0 : Word) from .zero⟩

lemma X_d : HasDifZ (fun t => (config v t).X) 0 1 (raw v).y.X :=
  Bud.eye_X.hasDifZ h.cell_d

lemma X_pure : Pure pose base (raw v).y.X :=
  let j : ArcBall range_base.here.solid_pure.wallet (-3) (fun t => (config v t).X) :=
    ⟨Bud.eye_X.arc h.config_arc, fun _ ht => ⟨(h.X_state ht).pure, (h.X_state ht).price⟩⟩
  h.X_d.difZ ▸ (j.deriv.bound _ zero_mem_delta).1

end Small

open Filter
lemma jet_eq {E : Type} [AddCommGroup E] [Module K E] [Prices E] [PriceGroup E]
    {f g : K → E} {d e} (hf : HasDifZ f 0 1 d) (hg : HasDifZ g 0 1 e) (h : Set.EqOn f g delta) :
    d = e :=
  (hf.congr ((mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)).mono h)).uniq hg

structure Thin (v : Sky) : Prop where
  even : EvenZ0 base v
  axial : KS2.Axial v

lemma thin : Solid Thin where
  zero := ⟨.zero, .const 0⟩
  add hx hy := ⟨hx.even.add hy.even, hx.axial.add hy.axial⟩
  smul hx _ := ⟨hx.even.smul _, hx.axial.smul _⟩
  priced hx := priced_sky hx.even.1.lifts
  closed := closed_of_limit (fun g h =>
    ⟨.limit h (.of_forall fun n => (g n).even),
      .limit h (.of_forall fun n => (g n).axial)⟩)

lemma thin_cell (hp : p.Valid) : Thin (cell p).W := by
  have e : (cell p).W = free (sky p) :=
    funext fun n => by rw [(posed hp).field, (posed hp).b, ←sub_eq_add_neg];rfl
  rw [e]
  have g := raw_cap (sky_raw hp)
  exact ⟨g.even_free, g.free.axial⟩

namespace Small
variable (h : Small v)
include h

lemma W_thin : Thin (raw v).y.W :=
  let j : ArcBall thin.wallet (-(c 24 : ℝ)) (fun t => (config v t).W) :=
    ⟨Bud.eye_W.arc h.config_arc, fun _ ht =>
      ⟨thin_cell (h.ok ht), Bud.eye_W.price (h.data ht).ready.price.1⟩⟩
  have d : HasDifZ (fun t => (config v t).W) 0 1 (raw v).y.W := Bud.eye_W.hasDifZ h.cell_d
  d.difZ ▸ (j.deriv.bound _ zero_mem_delta).1

lemma frame : Frame base (raw v) where
  range := range_base
  fits := h.cell_wallet.1
  lam := jet_eq (Bud.eye_lam.hasDifZ h.cell_d) (.const 0) (fun _ ht => (h.data ht).ready.lam)
  speed := jet_eq (Bud.eye_w.hasDifZ h.cell_d) (.const (primaryβ • axisZ)) (fun _ ht => (h.data ht).w)
  axial := h.X_pure.axial
  mean := h.W_thin.even.2
  axial_W := h.W_thin.axial
  tilt2 i := jet_eq ((h.geo_d.apply i).apply 2) (.const 0) (fun _ ht => ((h.data ht).tilt i).1)
  tilt3 i := jet_eq ((h.geo_d.apply i).apply 3) (.const 0) (fun _ ht => ((h.data ht).tilt i).2)

lemma flags (ht : t ∈ delta) : (journey v t).can.flag = stem.can.flag := by
  rw [(h.data ht).can, PrimeLaws.can];rfl

lemma tidy : Tidy (raw v) where
  geo i hi := jet_eq (h.geo_d.apply i) (.const 0) (fun _ ht =>
    (h.data ht).inactive (by rw [Stem.Pin, Stem.Active, h.flags ht]; exact hi))
  phase _ _ := rfl

/-! ## Reading velocities -/

lemma around (ht : t ∈ delta) :
    config v t ∈ range_base.purse.ball (c 26) stem.toBud :=
  Wallet.mem_ball.mpr ((Wallet.mem_ball.mp (h.close ht)).mono (by price []))

lemma ear_d : HasDifZ (fun t => (stem.put (config v t)).ears) 0 1 (stem.dEars (raw v).y) := by
  have e := range_base.ear_ball.path h.config_arc (fun _ => h.around)
  rw [cfg₀] at e; exact e

lemma pin_d : HasDifZ (fun t => (stem.put (config v t)).pins) 0 1 (stem.dPins (raw v).y) := by
  have e := range_base.pin_ball.path h.config_arc (fun _ => h.around)
  rw [cfg₀] at e; exact e

lemma ear_wire_d (e) :
    HasDifZ (fun t => (run v t).energy e) 0 1 ((wire (raw v)).y.nu (clr e)) := by
  rw [ear_wire]
  refine (h.ear_d.apply (clr e)).congr ((mem_nhdsZ.mpr
    (WideZ.delta.near zero_mem_delta)).mono (fun t ht =>
    (congrFun (ears_fixed (h.ok ht)) _).trans (PoseTheory.color_clr ..)))

lemma slack : Slack (wire (raw v)) where
  vacant i hi := by
    rw [(wire_slots ..).1, ite_eq_right hi]
    exact jet_eq ((Bud.eye_nu.hasDifZ h.cell_d).apply i) (.const 0) (fun _ ht =>
      (h.data ht).ready.nu (by rw [Stem.Active, h.flags ht]; exact hi))
  mass i := jet_eq ((h.ear_wire_d _).add (h.ear_wire_d _)) (.const (mass i))
    (fun _ _ => PoseTheory.energy_total ..)
  scale i k hk := by
    rw [(wire_slots ..).2.1]
    split
    · rename_i hi
      obtain ⟨j, rfl⟩ := (prime_seated.pin _).mp hi
      exact jet_eq ((h.pin_d.apply _).apply k) (.const 0) (fun _ ht =>
        (pin_change _ (seated (h.ok ht)) _ _).trans (ite_eq_right hk))
    · rename_i hi
      rw [h.tidy.geo i hi];rfl
  blank i hi := by rw [(wire_slots ..).2.1, ite_eq_right hi, h.tidy.geo i hi]

lemma read : heading (wire (raw v)) = v := by
  have d : HasDifZ (run v) 0 1 v :=
    (hasDifZ_line_iff (f:=id) (x:=pose) (v:=v)).mpr .id
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change (wire (raw v)).geo (peg i) 0 = v.1 i
    rw [(wire_slots ..).2.1, ite_eq_left (prime_seated.peg_pin _)]
    have dt : HasDifZ (fun t => (run v t).1 i - pose.1 i) 0 1 (v.1 i) := by
      simpa only [sub_zero] using (d.fst.apply i).sub (.const (pose.1 i))
    exact jet_eq ((h.pin_d.apply _).apply 0) dt (fun _ ht =>
      (pin_change _ (seated (h.ok ht)) _ _).trans (ite_eq_left rfl))
  · let l := logPlume / mass i
    have de : HasDifZ (fun t => (run v t).energy (minor i) * l) 0 1
        ((wire (raw v)).y.nu (clr (minor i))*l) := by
      simpa only [mul_zero, add_zero] using (h.ear_wire_d (minor i)).mul (.const l)
    exact jet_eq de (d.snd.apply i) (fun t _ => by
      change (mass i * ((run v t).2 i / logPlume))* (logPlume / mass i) = _
      field_simp [log_ne, (PoseTheory.mass_pos i).ne'])

/-! ## Cable and compensation -/

lemma travelers : Stem.Travels (journey v) true false base :=
  CellarTheory.travels le_top (fun _ ht => (h.data ht).ready) (Trip.arc h.tiny).1
    (fun _ ht => (h.diff ht).1)

lemma G_d : HasDifZ (fun t => (config v t).G) 0 1 (stem.dG (raw v).y) :=
  range_base.G_path h.config_arc (cfg₀ _) (fun _ ht => (range_base.purse_around.mp (h.close ht)).1)
    (fun _ ht => (h.data ht).ready.price.1) h.cell_d

lemma cable_zero : cable (raw v) = 0 := by
  rw [cable_eq, Stem.cols, show (raw v).phase = 0 from rfl]
  simp only [Pi.zero_apply, zero_smul, add_zero]
  funext u z
  have one (i k) : HasDifZ
      (fun t => geo v t i k • (journey v t).geoCol i k u z)
      0 1 ((raw v).geo i k • stem.geoCol i k u z) := by
    have a : Arc (fun t => (journey v t).geoCol i k u z) := h.travelers.cols.1 i k u z
    have g := ((h.geo_d.apply i).apply k).smul (a.hasDifZ zero_mem_delta 1)
    rw [geo₀, journey₀, Pi.zero_apply, Pi.zero_apply, zero_smul, add_zero] at g
    exact g
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  refine jet_eq (((h.G_d.apply u).apply z).add
    (.sum (fun i _ => .sum (fun k _ => one i k)))) (.const 0) (fun t ht => ?_)
  have e := congrFun (congrFun (h.data ht).eqn u) z
  simp only [Stem.cols, Aux.zero_phase, Pi.zero_apply, zero_smul, add_zero, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply] at e
  exact e

lemma miss_zero : targetMiss (raw v) = 0 := by
  have d := range_base.here.gamma.path (z:=fun t => (config v t).X)
    (fun _ ht => (h.X_state ht).toTest) (fun _ ht => (h.X_state ht).price)
    (Bud.eye_X.arc h.config_arc)
  rw [cfg₀, h.X_d.difZ] at d
  rw [h.frame.miss]
  refine sub_eq_zero.mpr (jet_eq (field.hasDifZ h.cell_d) d (fun t ht => ?_))
  ext n
  change (journey v t).W n - (journey v t).b = _
  rw [(h.data ht).field, add_sub_cancel_right, ←sky_eq (h.ok ht)]
  rfl

lemma breeze_d : HasDifZ breeze pose v (breeze' (raw v)) := by
  have d := range_base.here.velocity.path (z:=fun t => (config v t).X)
    (fun _ ht => (h.X_state ht).toTest) (fun _ ht => (h.X_state ht).price)
    (Bud.eye_X.arc h.config_arc)
  rw [cfg₀, h.X_d.difZ] at d
  exact hasDifZ_line_iff.mp d

lemma row_d : HasDifZ row pose v (-knob (raw v)) := by
  have d : HasDifZ (fun t => readKnobs (geo v t)) 0 1 (knob (raw v)) :=
    (hasDifZ_pi_iff.mpr (fun i => (h.geo_d.apply (peg i)).apply 0)).pair
      (hasDifZ_pi_iff.mpr (fun i => (h.geo_d.apply (peg i)).apply 1))
  exact hasDifZ_line_iff.mp d.neg

end Small

/-! ## Gauge

A pure change of phases affects none of the equations except the phase test.
Here we use small phase velocities; the arc calculation will show that
the change in flat velocity field vanishes too.
-/

def gauge (φ : Word) : Aux :=
  { (0 : Aux) with y.X := stem.X.rPhase φ }

namespace Gauge

variable (φ : Word)

lemma retention : stem.X.Retention (Fit base) :=
  PrimeLaws.fits.retain (range_base.perfect.deck.buffered le_top)

lemma pure : Pure pose base (gauge φ).y.X where
  toTest := range_base.test (retention.freq φ)
  axial θ := (range_base.nice.plain.rotation.freq _ _ φ).trans
    (congrArg (Sheaf.rPhase φ) (PrimeLaws.axial θ))
  carrier := carrier_iff.mpr fun v hv => by
    change stem.X.rPhase φ v = _
    rw [Sheaf.rPhase_eval, carrier_iff.mp PrimeLaws.carrier _ hv, smul_zero, smul_zero]

lemma frame : Frame base (gauge φ) :=
  ⟨range_base, ⟨.zero, .zero, (pure φ).fit⟩, rfl, rfl, (pure φ).axial,
    mean_const 0, .const 0, fun _ => rfl, fun _ => rfl⟩

lemma cable_zero : cable (gauge φ) = 0 := by
  have d : stem.dG (gauge φ).y = _ := range_base.variations.dG_phase φ
  rw [cable_eq, d, PrimeLaws.packet, Sheaf.rPhase_zero]
  simp [gauge, Stem.cols]

lemma geo_zero : (wire (gauge φ)).geo = 0 := by
  funext i k
  rw [(wire_slots ..).2.1]
  split
  · rw [←range_base.tests.dPins (frame φ).fits]
    exact budPair_rPhase_eq_zero (range_base.tests.geoCol_phase i k) φ
  · rfl

private lemma mix (x : Rad) (a : K) : mixed x (a • KC.I • x) = 0 := by
  have d : mADens 1 (KC.I • x) = KC.I • mADens 1 x := by
    funext z; simp [mADens, smul_comm _ KC.I]
  rw [mixed, dens_smul, d, kip2_real_right, kip2_real_left,
    kip2_smul_left, kip2_smul_right]
  simp

lemma nu_zero : (wire (gauge φ)).y.nu = 0 := by
  funext i
  rw [(wire_slots ..).1, pure_dears (pure φ).carrier]
  split
  · change mixed (stem.wave i) (stem.X.rPhase φ _) = _
    rw [Sheaf.rPhase_eval, Stem.wave, mix]
    rfl
  · rfl

lemma still : Slack (wire (gauge φ)) ∧ heading (wire (gauge φ)) = 0 :=
  slack_still_iff.mpr ⟨nu_zero _, geo_zero _⟩

lemma phase (he : ∀ i, ¬stem.Active i → φ i = 0) : (wire (gauge φ)).phase = φ := by
  funext i
  rw [(wire_slots ..).2.2]
  split
  · rename_i hi;exact (range_base.tests.phaseTest φ _).trans (ite_eq_left hi)
  · rename_i hi;exact (he i hi).symm

private def traceG (φ : Word) (t : K) := stem.X.act 1 (t • φ)

private lemma zero : traceG φ 0 = stem.X := by rw [traceG, zero_smul, Sheaf.act_id]

private lemma spec (t) : Test pose base (traceG φ t) :=
  range_base.test (retention.near (by simp) _)

private lemma dif : HasDifZ (traceG φ) 0 1 (gauge φ).y.X := by
  have d (α) := range_base.nice.plain.rotation.hasDifZ_exp 0 α
  simp only [smul_zero, KS3.exp_zero] at d
  have z : stem.X.rPhase 0 = 0 := by funext u; simp [Sheaf.rPhase_eval]
  have k := d 0
  simp only [z, add_zero, smul_zero, Sheaf.act_id] at k
  have p := d φ
  rw [k.uniq (.const _), zero_add] at p
  exact p

lemma gauge_price (h : Price 4 φ) : Price 0 (gauge φ) :=
  ⟨⟨.zero, .zero, .zero, .zero, .zero,
    ((range_base.nice.plain.actions range_base.nice.price).freq h).mono (by norm_num)⟩, .zero, .zero⟩

private lemma bound (t) : Price (-3) (traceG φ t) := by
  rw [traceG, Sheaf.act_one]
  intro w
  exact (Price.smul (by zprice [] : Price 0 _) (range_base.nice.price w)).mono (by norm_num)

variable (h : Price 4 φ)
include h

private lemma arc : Arc (traceG φ) :=
  (Sheaf.arc_actions (.const stem.X) (fun _ _ => range_base.nice.plain)).motion
    (r := fun _ => 1) (.const _) (.gsmul .id (.const _)) (by simp)
    (fun _ ht => by
      rw [zero_smul, sub_zero]
      exact ((mem_delta.mp ht).price.smul h).high (by norm_num))

lemma miss_zero : targetMiss (gauge φ) = 0 := by
  have p := range_base.here.gamma.path (fun _ _ => spec φ _) (fun _ _ => bound φ _) (arc φ h)
  rw [zero, (dif φ).difZ] at p
  have e := jet_eq p (.const _) (fun _ _ => range_base.nice.phase_comp _)
  rw [(frame φ).miss, backlight, feedback, e, sub_zero]
  funext _
  exact sub_self 0

lemma breeze_zero : breeze' (gauge φ) = 0 := by
  have p := range_base.here.velocity.path (fun _ _ => spec φ _) (fun _ _ => bound φ _) (arc φ h)
  rw [zero, (dif φ).difZ] at p
  exact jet_eq p (.const _) (fun _ _ => (WeatherTheory.phase range_base.nice.toTest _).2)

end Gauge

/-! ## Toys -/

/-- Pose tangent. Read the effect on columns by `Toy.lock_eq`. -/
structure Toy (v : Pose) (a : Aux) : Prop extends Rail base v a where
  cable_zero : cable a = 0
  miss_zero : targetMiss a = 0
  phase : a.phase = 0
  row : HasDifZ Primary.row pose v (-knob a)
  breeze : HasDifZ Primary.breeze pose v (breeze' a)

lemma Small.toy (h : Small v) : ∃ a, Toy v a ∧ Price 0 a := by
  let φ := -(wire (raw v)).phase
  have pφ : Price 4 φ :=
    ((wire_price h.frame.range h.frame.fits h.raw_price).mono (by price [])).2.2.neg
  have ph := Gauge.phase φ (fun i hi => by
    dsimp only [φ]
    rw [Pi.neg_apply, (wire_slots ..).2.2, ite_eq_right hi, h.tidy.phase i hi, neg_zero])
  have g := Gauge.frame φ
  have e := wire_add range_base h.frame.fits g.fits
  refine ⟨raw v + gauge φ, {
    toFrame := h.frame.add g
    track := by
      rw [e]
      exact ⟨h.slack.add (Gauge.still φ).1, by rw [Aux.add_phase, ph];exact add_neg_cancel _⟩
    read := by rw [e, map_add, (Gauge.still φ).2, h.read, add_zero]
    cable_zero := by rw [h.frame.cable_add g, h.cable_zero, Gauge.cable_zero, zero_add]
    miss_zero := by rw [h.frame.targetMiss_add g, h.miss_zero, Gauge.miss_zero φ pφ, zero_add]
    phase := add_zero 0
    row := by
      have z : knob (gauge φ) = 0 := rfl
      rw [map_add, z, add_zero]
      exact h.row_d
    breeze := by
      rw [h.frame.breeze'_add g, Gauge.breeze_zero φ pφ, add_zero]
      exact h.breeze_d
  }, (h.raw_price.mono (by price [])).add (Gauge.gauge_price _ pφ)⟩

lemma Toy.smul (ha : Toy v a) (t : K) : Toy (t • v) (t • a) where
  toRail := ha.toRail.smul _
  cable_zero := by rw [ha.cable_smul, ha.cable_zero, smul_zero]
  miss_zero := by rw [ha.targetMiss_smul, ha.miss_zero, smul_zero]
  phase := by rw [Aux.smul_phase, ha.phase, smul_zero]
  row := by rw [map_smul, ←smul_neg]; exact ha.row.dir_smul t
  breeze := by rw [ha.breeze'_smul]; exact ha.breeze.dir_smul t

lemma toy_cost (hv : Price q v) : ∃ a, Toy v a ∧ Price (q-c 31) a := by
  let u := q - c 31
  obtain ⟨a, h, g⟩ := Small.toy (v:=mon (-u) • v) ⟨((Price.mon _).smul hv).mono (by unfold u; karith)⟩
  have f := h.smul (mon u)
  rw [mon_neg, smul_inv_smul₀ (mon_pos _).ne'] at f
  exact ⟨_, f, by simpa using (Price.mon u).smul g⟩

lemma toy (v) : ∃ a, Toy v a := by
  obtain ⟨q, h⟩ := exists_price v
  obtain ⟨a, g, _⟩ := toy_cost h
  exact ⟨a, g⟩

lemma Toy.lock_eq (ha : Toy v a) :
    lock v a = -bordered Primary.row pose v := by
  rw [bordered, ha.row.difZ]
  apply Prod.ext
  · funext i
    rcases eq_or_ne i 0 with rfl|hi
    · simp [lock_first]
    simp [lock_other hi, hi]
  · exact (neg_neg _).symm

lemma Toy.flux_bound (ha : Toy v a) (hv : Price q v) :
    flux (q-0.01) (breeze' a) :=
  ha.breeze.difZ ▸ (breeze_dif tuned.inside hv).2

/-! ## Inverse with locks

Start with a socket solution on the safe sector, and add the
appropriate toy. Conversely, decompose on the rail by subtracting
a toy of the same velocity.
-/

lemma Toy.wide (ha : Toy v a) (hw : Range w) : Rail w v a :=
  ha.widen hw hw.1

lemma attach (ha : Safe w a) (hb : Toy v b) (he : bordered row pose v = lock 0 a) :
    Allowed w (a+b) :=
  (ha.add (hb.wide ha.range)).allowed (by rw [lock_add, hb.lock_eq, he, add_neg_cancel])

lemma solve (hw : Range w) {g m} (hg : Fit w g) (hx : Axial g) (hm : Cap w m) :
    ∃ a, Allowed w a ∧ cable a = g ∧ targetMiss a = m :=
  let ⟨a, h, c, f⟩ := socket hw hg hx hm
  let ⟨v, e⟩ := tuned.rank.surj (lock 0 a)
  let ⟨_, k⟩ := toy v
  ⟨_, attach h k e,
   by rw [h.cable_add (k.wide hw).toFrame, k.cable_zero, c, add_zero],
   by rw [h.targetMiss_add (k.wide hw).toFrame, k.miss_zero, f, add_zero]⟩

lemma cost (hw : Range w) (ha : Allowed w a)
    (hc : Price q (cable a)) (hm : Price q (targetMiss a)) : Price (q-c 32) a := by
  obtain ⟨v, h, e⟩ := to_rail hw ha
  have gap {b} (k : Toy v b) : Price (q-c 31) (a-b) :=
    socket_cost (safe_sub h (k.wide hw))
      (by rwa [h.cable_sub (k.wide hw).toFrame, k.cable_zero, sub_zero])
      (by rwa [h.targetMiss_sub (k.wide hw).toFrame, k.miss_zero, sub_zero])
  have pv : Price (q-c 31) v := by
    obtain ⟨b, k⟩ := toy v
    have l := lock_add 0 v (a-b) b
    rw [zero_add, sub_add_cancel, e, k.lock_eq, ←sub_eq_add_neg] at l
    exact tuned.rank.cost _ _ (sub_eq_zero.mp l.symm ▸ lock_price (knob_price (gap k)))
  obtain ⟨b, k, p⟩ := toy_cost pv
  exact sub_add_cancel a b ▸ ((gap k).mono (by price [])).add (p.mono (by price []))

lemma unique (hw : Range w) (ha : Allowed w a) (hb : Allowed w b)
    (hc : cable a = cable b) (hm : targetMiss a = targetMiss b) : a = b :=
  let f := to_frame hw ha
  let g := to_frame hw hb
  eq_of_price fun q => by
    rw [←add_sub_cancel_right q (c 32)]
    exact cost hw (allowed_sub hw ha hb)
      (by rw [f.cable_sub g, hc, sub_self];exact .zero)
      (by rw [f.targetMiss_sub g, hm, sub_self];exact .zero)

theorem lace : LaceTheory where
  slice_zero := slice_zero
  slice_add := fun hw _ _ _ _ hx hy => slice_add hw hx hy
  slice_smul := fun hw _ _ hx => slice_smul hw hx
  slice_limit := fun hw _ _ _ _ hx hy => slice_limit hw hx hy
  solve := fun hw _ _ fg ax em am => solve hw fg ax ⟨em, am⟩
  cost := fun hw _ ha _ hg hm => (cost hw ha hg hm).mono (by price [])
  mass := fun hw => slice_mass hw
  air_cost := fun hw _ hx _ hq => (WeatherTheory.cost (Range.test hw hx) hq).1
  air_even := fun hw _ hx => WeatherTheory.air_even (Range.test hw hx)
  air_axial := fun hw _ hx => WeatherTheory.air_axial (Range.test hw hx)
  air_arc := fun hw _ hx ha _ hq => (WeatherTheory.arc (fun t ht => Range.test hw (hx t ht)) hq ha).1

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Primary.lace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary
