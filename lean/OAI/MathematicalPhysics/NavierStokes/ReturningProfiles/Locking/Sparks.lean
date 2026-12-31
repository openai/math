module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse.Sessions
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Engine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Drums
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.HorizonStage
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Relay.Output
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.KindlingOutput
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.ReheatTheory
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse.Braze
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Pencil


open OAI.Analysis.AsymptoticField
open SeparatedParameters OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sparks

open VorticityPreparation.LocalizedVorticity Set Metric HarmonicTransfer.Asymptotic
open scoped Analysis.VectorCalculus.FastVector Analysis.NormEstimates.FastNormed

open StableCascade.MemoryGeometry StableCascade.CapsuleExposure
  StableCascade.PhysicalCascade StableCascade.Mesh StableCascade.Fuse Playback

variable [Scale] [p : Params] [Width]
variable [Rental] [Roster] [MemoryGeometry.Fleet] {i : ℕ}

section
wvariable Command Departure.Fuel Drums.Authority AmbientField.Climate.Forecast

/-- All sessions have pencil licenses (at literal representatives). -/
theorem licensed :
    Ev i, ∀ s : SlotSession.Session i, Drums.Sparks (req s).b ((arrive i).symm (req s).x) := by
  refine holds_all_dep.mpr fun s => ?_
  obtain ⟨_, _, hb, hx, _⟩ := Departure.Fuel.heats s
  have e (i) : inlet (req (s i)).b ((arrive i).symm (req (s i)).x) =
      (ClimateLine.fog (s i), Arrival.cargo (s i)) := by
    rw [inlet, ← AmbientField.Climate.Forecast.visibility (s i), LinearIsometryEquiv.apply_symm_apply]
    rfl
  obtain ⟨_, _, _, h⟩ := Drums.Authority.minus hb ((funext e).symm ▸ hx)
  exact h.mono fun _ r => r.license

end

/-! ## Takes as views of the two-take solver -/

variable [Halves]

def music (i : ℕ) : Take → MotionSchedule
  | .pre => prelude i
  | .post => coda i

def launch (r : Braze i) : Take → VF
  | .pre => r.fuel
  | .post => r.charge

abbrev traj (r : Braze i) (k : Take) :=
  Duty.traj (cap i) (music i k) r.e (launch r k)

abbrev cup (r : Request i) (k : Take) : Fuse.Cup i :=
  ⟨music i k, r.b, launch r.braze k⟩

open SDK

-- Uniform setup for charged estimates.
attribute [local instance] Stock.fees

variable [Separated p] [Tropical.Funded i] [Stock i] [Overture] [Wound i]

omit [Stock i] in
theorem setup (k : Take) : Setup i (music i k) :=
  match k with
  | .pre => setup_prelude
  | .post => setup_coda

omit [Separated p] [Tropical.Funded i] [Stock i] in
theorem range (k : Take) : (music i k).I = k.minus := by
  have w := Wound.fixed (i := i)
  cases k <;> norm_num [music, MotionSchedule.I, prelude, w.begin, w.split,
    coda, w.edit, w.finish, Take.minus, Take.minusStart, Take.minusStop]

/-! ## Licensed through both takes -/

variable [KernelTheory]

structure Heated (h l : ℕ) (r : Braze i) : Prop where
  ingress : (stage i).ingress.Has r.ingress
  restart : (pads i).Has r.restart
  fit (k) : Duty.Fit (cap i) (music i k) r.e (launch r k)
  through (k) : Pace (music i k).I h (high 929.94 i) (traj r k)
  reset (j) : Jets l (high 929.2 i) (r.outLoad j)

theorem heated {h l : ℕ} (hh : m ≤ h) (hl : h ≤ l) (hd : l ≤ 1000011)
    {r : Braze i} {y J K}
    (active : Active (stage i) (Halves.pair i) r.e r.ingress y J K)
    (weather : Hot (stage i) l r.e)
    (has : (stage i).ingress.Has r.ingress)
    (cargo : ∀ j, Jets h (high 929.91 i) (r.ingress j))
    (grant : (pads i).Has r.grant)
    (small : ∀ j, Jets l (cap i).Q⁻¹ (r.grant j)) :
    Heated h l r := by
  obtain ⟨_, H⟩ := Braze.warm active has grant (fun j => (small j).order (hh.trans hl))
  have fit k : Duty.Fit (cap i) (music i k) r.e (launch r k) :=
    match k with
    | .pre => H.fuel_fit
    | .post => H.charge_fit
  refine ⟨has, H.restart_has, fit, fun k => ?_,
    H.reset ⟨le_trans (by decide) (hh.trans hl), hd⟩ weather⟩
  have w := weather.order hl
  have d := hl.trans hd
  have ic : Jets h (high 929.92 i) (launch r k) := by
    cases k
    · exact (H.fuel_fee d (by bank []) cargo).weaken (by bank [])
    · exact (H.charge_fee d (by bank []) cargo (w.weaken (by bank []))
        (fun j => (small j).order hl)).weaken (by bank [])
  exact ((fit k).pace Stock.library.toHeater (d.trans Stock.depth) (by bank [])
    ((w.mono (subset_univ _)).weaken (by bank [])) ic).weaken
    (by bank [tax_bound (cap i) (by bank []) d])

variable [Chamber.ViscousTheory]

/-- Propagate holomorphy through licensed calls. -/
theorem test {h l : ℕ} (r : ℂ → Braze i) (warm : ∀ z ∈ disk, Heated h l (r z))
    (weather : TestEnv .hol univ (fun z => (r z).e))
    (cargo : ∀ j, TestVF .hol (fun z => (r z).ingress j))
    (grant : ∀ j, TestVF .hol (fun z => (r z).grant j)) :
    (∀ k, TestTape .hol (music i k).I (fun z => traj (r z) k)) ∧
      ∀ j, TestVF .hol (fun z => (r z).outLoad j) := by
  have cont k t ht z hz := ((warm z hz).through k t ht).contDiff.continuous
  have bound k t (ht : t ∈ (music i k).I) z (hz : z ∈ disk) :
      SupLe (traj (r z) k t) (high 929.94 i) :=
    fun y => ((warm z hz).through k t ht _ trivial).norm_le
  have run k (ic : TestVF .hol (fun z => launch (r z) k)) :
      TestTape .hol (music i k).I (fun z => traj (r z) k) :=
    (Scene.test (fun z hz => ((warm z hz).fit k).scene)
      (fun _ hz _ ht => bound k _ ht _ hz) (weather.mono (subset_univ _)) ic).1
  have pre := run .pre (ingress_loose.test_load
    (fun z hz => (warm z hz).ingress) (fun _ => Test.one) cargo)
  have offered (j) : TestVF .hol (fun z => (r z).offered j) :=
    Braze.Heat.pad_loose.test_extract (by norm_num) (cont .pre _ (setup _).right)
      (bound .pre _ (setup _).right) (pre _ (setup _).right) j
  have post := run .post (pads_loose.test_load
    (fun z hz => (warm z hz).restart) (fun _ => Test.one) (fun j => (offered j).add (grant j)))
  refine ⟨?_, Wound.fixed.clear.1.loose.test_extract (by norm_num)
    (cont .post _ (setup _).right) (bound .post _ (setup _).right) (post _ (setup _).right)⟩
  exact fun
    | .pre => pre
    | .post => post

/-! ## From pencil licenses to bills -/

abbrev Inputs (i : ℕ) :=
  RawBell i × Inbox i × ((stage i).Pad → VF)

abbrev run (a : Inputs i) : Braze i :=
  ⟨weather a.1, showWire a.2.1, a.2.2⟩

abbrev line (a d : Inputs i) (z : ℂ) : Braze i :=
  ⟨Hangar.minusLine (cap i) a.1 d.1 z, showWire a.2.1 + z • showWire d.2.1, a.2.2 + z • d.2.2⟩

omit [Halves] [Separated p] [Tropical.Funded i] [Stock i] [Overture] [Wound i] [KernelTheory]
  [Chamber.ViscousTheory] in
theorem line_real (a d : Inputs i) (s : ℝ) : line a d s = Sparks.run (a + s • d) := by
  dsimp only [line, Sparks.run, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  rw [Hangar.minusLine_real, Complex.coe_smul, Complex.coe_smul,
    showWire_linear.map_add, showWire_linear.map_smul]
  rfl

theorem fields {a d : Inputs i} {h l} (warm : ∀ z ∈ disk, Heated h l (line a d z)) :
    (∀ k t, t ∈ (music i k).I →
      Pencil.Field h (high 929.94 i)
        (fun s => reVF (traj (Sparks.run (a + s • d)) k t))) ∧
    ∀ j, Pencil.Field l (high 929.2 i)
      (fun s => reVF ((Sparks.run (a + s • d)).outLoad j)) := by
  have affine (f g : VF) : TestVF .hol (fun z => f + z • g) :=
    TestVF.hol_iff.mpr fun y =>
      show DifferentiableOn ℂ (fun z => f y + z • g y) disk by fun_prop
  obtain ⟨through, out⟩ := test _ warm (Hangar.minus_hol ..)
    (fun _ => affine _ _) (fun _ => affine _ _)
  refine ⟨fun k t ht =>
    ⟨_, TestVF.hol_iff.mp (through k t ht), fun z hz => (warm z hz).through k t ht,
      fun _ _ _ => by dsimp only [reVF]; rw [line_real]⟩, fun j =>
    ⟨_, TestVF.hol_iff.mp (out j), fun z hz => (warm z hz).reset j,
      fun _ _ _ => by dsimp only [reVF]; rw [line_real]⟩⟩

/-! ## License inputs -/

variable [SlotSession] [Swept] [Intake] [Command]
  [Calendar] [Almanac] [Markers] [Entered]
  [ClimateLine] [Arrival]

abbrev fog (c : Challenge i) (b) := (req (c.s b)).b
abbrev cargo (c : Challenge i) (b) := (arrive i).symm (req (c.s b)).x
abbrev grants (c : Challenge i) (b) := (req (c.s b)).grant
abbrev inputs (c : Challenge i) : Fork → Inputs i :=
  fun b => (fog c b, cargo c b, grants c b)

abbrev level (c : Challenge i) (g : Locking.Grade) := g.pick c.kb c.kd m
abbrev peak (g : Locking.Grade) := g.pick (m+2) (m+1) m

omit [Rental] [Roster] [Fleet] [Halves] [Separated p] [Tropical.Funded i] [Stock i] [Overture]
  [Wound i] [KernelTheory] [Chamber.ViscousTheory] [Entered] [ClimateLine] [Arrival] in
theorem order (c : Challenge i) : c.kd ≤ c.kb ∧ m ≤ c.kd ∧ c.kb ≤ m+2 := by
  unfold Challenge.kb Challenge.kd
  cases c.full <;> decide

omit [Rental] [Roster] [Fleet] [Halves] [Separated p] [Tropical.Funded i] [Stock i] [Overture]
  [Wound i] [KernelTheory] [Chamber.ViscousTheory] [Entered] [ClimateLine] [Arrival] in
theorem levels (c : Challenge i) (g : Locking.Grade) :
    m ≤ level c g ∧ level c g ≤ peak g ∧ peak g ≤ 1000011 := by
  unfold level Challenge.kb Challenge.kd
  cases c.full <;> cases g <;> simp only [peak, Grade.pick] <;> decide

omit [Scale] [Width] [Rental] [Roster] [Fleet] [Halves] [Separated p] [Overture] [KernelTheory]
  [Chamber.ViscousTheory] [SlotSession] [Swept] [Intake] [Command] [Calendar] [Almanac] [Markers]
  [Entered] [ClimateLine] [Arrival] p in
theorem combine {k} {A B} {x y : VF}
    (p : Jets k A x) (q : Jets k B y) {z} (hz : z ∈ disk) :
    Jets k (A+B) (x + z • y) :=
  (p.add (q.const_smul z)).weaken (add_le_add le_rfl <|
    mul_le_of_le_one_left (q.nonneg univ_nonempty) (mem_ball_zero_iff.mp hz).le)

section

omit [Scale] [Width] [Rental] [Roster] [Fleet] [Halves] [Separated p] [Overture] [KernelTheory]
  [Chamber.ViscousTheory] [SlotSession] [Swept] [Intake] [Command] [Calendar] [Almanac] [Markers]
  [Entered] [ClimateLine] [Arrival] p in
theorem packet_dir {r : ℝ} {p : Fork → VF} (h : ∀ b, IsPacket r (p b))
    (P : Sec) (g : Locking.Grade) : IsPacket r (g.dir P p) := by
  have d l : IsPacket r (chg l p) := (h _).sub (h _)
  cases g with
  | base => exact IsPacket.zero _
  | diff l => exact (d l).rsmul _
  | defect => exact ((d _).sub ((d _).rsmul _)).rsmul _

variable (c : Challenge i) (g : Locking.Grade)

omit [Tropical.Funded i] [KernelTheory] [Chamber.ViscousTheory] [Entered] in
theorem grant_has (z : ℂ) :
    (pads i).Has (grants c g.center + z • (g.dir c.flint (grants c))) := by
  have ok b : (pads i).Has (grants c b) := Fuse.grant_has (fun _ => admits_edit ..)
  intro j
  rw [Pi.add_apply, Pi.smul_apply, g.dir_apply]
  exact (ok _ j).add ((packet_dir (fun b => ok b j) _ _).smul _)

def give : (Mark → Flow) →ₗ[ℝ] (stage i).Pad → VF where
  toFun := allot
  map_add' _ _ := by
    funext j x
    simp [allot, drop, Chamber.complexify, smul_add]
  map_smul' r _ := by
    funext j x
    simp [allot, drop, Chamber.complexify, smul_comm r]

omit [KernelTheory] [Chamber.ViscousTheory] in
theorem grant_fee {z} (hz : z ∈ disk) (j) :
    Jets (peak g) (cap i).Q⁻¹
      ((grants c g.center + z • (g.dir c.flint (grants c))) j) := by
  let mkr := (stage i).mark j
  let f b := donate (c.s b)
  have marker : mkr ∈ Markers.donors i := by
    rw [Entered.receipt, Studio.member]
    exact ⟨j, rfl⟩
  have cheap : c.flint.Jets (m+2) (m+1) m (editTolerance i / 2) (editTolerance i / 2)
      (fun b => f b mkr) univ := by
    refine ((c.ctrl 0 (Nat.zero_le _) _).edits mkr ⟨rfl, .inl ⟨rfl, marker⟩⟩).relax ?_ (.into ?_ ?_)
    all_goals rw [cash_rpow]; bank []
  rw [show g.dir c.flint (grants c) = allot (g.dir c.flint f) from
    g.dir_map _ give f]
  refine (combine (allot_fee j ?_) (allot_fee j ?_) hz).weaken (by rw [add_halves])
  · exact (cheap.center (by decide) (by decide) c.small_flint g).weaken (by rw [add_halves])
  · rw [g.dir_apply]
    exact (cheap.dir g).weaken (half_le_self (Real.exp_pos _).le)

end

variable [Valve] [AmbientField.Climate] [TripFeed] [Grimoire] [Server]

structure Stage (c : Challenge i) : Prop where
  dock : Relay.DockBill c
  front : Horizon.Front c
  license (b) : Drums.Sparks (fog c b) (cargo c b)
  setlist : Drums.Setlist i
  concrete : Concrete i
  lit (b) : ∃ a, (req (c.s b)).Lit a

namespace Stage

variable {c : Challenge i} (h : Stage c)
include h

open scoped StableCascade.RegularStages.Arrow.RawVS

omit [Tropical.Funded i] [Stock i] [Wound i] [KernelTheory] [Chamber.ViscousTheory] [Entered] in
theorem small (g : Locking.Grade) :
    ‖g.dir c.flint (cargo c)‖ ≤ Drums.wick i := by
  let L := (arrive i).symm
  rw [show g.dir c.flint (cargo c) =
    L (g.dir c.flint (fun b => Arrival.cargo (c.s b))) from
    g.dir_map _ L.toLinearEquiv.toLinearMap _, L.norm_map]
  exact (h.dock.flint.bill (order c).2.1).dir g

omit [Stock i] [Wound i] [KernelTheory] [Chamber.ViscousTheory] [Entered] in
theorem weather_hot (g : Locking.Grade) {z} (hz : z ∈ disk) :
    Hot (stage i) (peak g)
      (Hangar.minusLine (cap i) (fog c g.center) (g.dir c.flint (fog c)) z) := by
  intro t _
  have f := h.front.flint_jets t
  have d : JetBoundOn (peak g) 1 1 (g.dir c.flint (fog c) t) univ (high 941 i)⁻¹ := by
    cases g <;> exact f.dir _
  exact (combine (jet_complexify (f.center (by decide) (by decide) c.small_flint g))
    (jet_complexify d) hz).weaken (by bank [])

omit [Stock i] [Wound i] [KernelTheory] [Chamber.ViscousTheory] [Entered] in
theorem cargo_hot (g : Locking.Grade) {z} (hz : z ∈ disk) (j) :
    Jets (level c g) (high 929.91 i)
      ((showWire (cargo c g.center) + z • showWire (g.dir c.flint (cargo c))) j) := by
  have f := h.dock.flint j
  have d : JetBoundOn (level c g) 1 1 (g.dir c.flint (cargo c) j) univ (high 941 i)⁻¹ := by
    cases g <;> exact f.dir _
  exact (combine (jet_complexify (f.center (order c).1 (order c).2.1 c.small_flint g))
    (jet_complexify d) hz).weaken (by bank [])

omit [Chamber.ViscousTheory] in
theorem warm (g : Locking.Grade) (z) (hz : z ∈ disk) :
    Heated (level c g) (peak g) (line (inputs c g.center) (g.dir c.flint (inputs c)) z) := by
  simp only [inputs, Grade.dir_pair]
  obtain ⟨_, _, explosion⟩ := h.license g.center _ _ (h.front.flint.dir g) (h.small g) z hz
  obtain ⟨_, _, active, _⟩ := h.setlist.play explosion
  obtain ⟨hh, hl, hd⟩ := levels c g
  refine heated hh hl hd active (h.weather_hot g hz) ?_ (h.cargo_hot g hz)
    (Sparks.grant_has c g z) (grant_fee c g hz)
  rintro (j | j) <;> exact explosion.packet _

/-! ## Trajectories and packet output -/

abbrev take (c : Challenge i) (k) (b) := cup (req (c.s b)) k
abbrev view (c : Challenge i) (k) (b) := (take c k b).span

local notation "baseFee" => high 929.95 i
local notation "fee" => high 944.9 i

theorem through (k t) (ht : t ∈ (music i k).I) :
    c.flint.Jets c.kb c.kd m baseFee baseFee (fun b => (view c k b).w t) univ := by
  have n : (c.kb : ℝ) ≤ 1000002 := by exact_mod_cast (order c).2.2
  have low : Pencil.charge c.kb (high 929.94 i) ≤ baseFee := by
    unfold Pencil.charge; bank [n, Nat.cast_nonneg (α := ℝ) c.kb]
  exact (Pencil.jets c.small_flint (inputs c)
    (fun a => reVF (traj (Sparks.run a) k t)) (order c).1 (order c).2.1
    (fun g => (fields (h.warm g)).1 k t ht)).weaken low low

theorem reset (j) :
    c.P.Jets (m+2) (m+1) m (high 929.45 i) fee
      (fun b => (receipt (c.s b)).y j) univ := by
  have e b : ⇑((receipt (c.s b)).y j) =
      reVF ((Sparks.run (inputs c b)).outLoad j) := by
    obtain ⟨_, l⟩ := h.lit b
    rw [receipt, h.concrete.runs, ← wire_re, (h.concrete.fees l).2.2]
  rw [funext e]
  refine (Pencil.jets c.small_flint (inputs c)
    (fun a => reVF ((Sparks.run a).outLoad j)) (by decide) (by decide)
    (fun g => (fields (h.warm g)).2 j)).relax ?_ (.out ?_ ?_)
  all_goals norm_num only [Pencil.charge, m, Nat.cast_add, Nat.cast_ofNat]; bank []

/-! ## Through proximity and parabolic upgrade -/

abbrev cost (i : ℕ) := Duty.cost (root i) (high 946.5 i)

omit [Separated p] [Tropical.Funded i] [Stock i] [Wound i] [KernelTheory] [Chamber.ViscousTheory]
  [Entered] in
theorem fee_through (k b) :
    (view c k b).Fee i (music i k).a (music i k).b (cost i) (cap i).proxyRad
      (take c k b).report := by
  obtain ⟨_, l⟩ := h.lit b
  cases k
  · exact (h.concrete.fees l).1
  · exact (h.concrete.fees l).2.1

theorem offer (k) (full : c.full = true) :
    Reheat.Offered i c.flint baseFee (music i k).a (music i k).b (view c k) where
  room := by bank []
  small := Sec.small_of_quarter c.small_flint
  lit b := (h.fee_through k b).toLit
  up t ht x := (h.through k t ht).eval (mem_univ x)
  visc _ _ := (Sec.Bill.const _).weaken (by bank [])
  speed _ _ := (Sec.Bill.const _).weaken (by bank [])
  ambient t ht :=
    ((Sec.Jets.same (score Stock.fees (le_trans (by decide) Stock.depth)
      (setup k).performs ht)).add (h.front.flint_jets t)).weaken (by bank []) (by bank [])
  ic := by
    have right := (setup (i := i) k).right
    simpa only [Challenge.kb, Challenge.kd, full] using!
      h.through k _ (left_mem_Icc.mpr right.1)

variable [Departure] [Tanks] [Scheduled] [MinusFeed] [Fuse.Shown]

omit [MinusFeed] [Shown] in
theorem proxy (v : CavityDisplay.Vantage i) :
    c.P.Bill fee (fun b => Departure.proxy (c.s b)) := by
  have hr : CavityDisplay.Usable i (cap i).proxyRad := ⟨by bank [], by bank []⟩
  have bill k := Sec.proxy_bill v hr (h.fee_through k) (scalePower_pos ..).le
    (fun t ht x => (h.through k t ht).eval (mem_univ x))
  have e b : Departure.proxy (c.s b) =
      (take c .pre b).report + (take c .post b).report := by
    rw [Scheduled.proxy, receipt, h.concrete.runs]
    rfl
  rw [funext e]
  exact ((bill .pre).add (bill .post)).relax (.out (by bank []) (by bank []))

omit [Separated p] [Tropical.Funded i] [Stock i] [Wound i] [KernelTheory] [Chamber.ViscousTheory]
  [Entered] in
theorem q (k t b) : MinusFeed.minusQ (c.s b) k t = (view c k b).q i t := by
  rw [Fuse.Shown.apply, Scheduled.tank, receipt, h.concrete.runs]
  cases k <;> rfl

theorem finish (v : CavityDisplay.Vantage i)
    (warmed : ∀ k, c.full = true →
      Reheat.Warmed i c.flint baseFee (music i k).a (music i k).b (view c k)) :
    Sparked c := by
  have lo : Reheat.fee baseFee ≤ high 929.99 i := by bank []
  have hi : c.flint.Relax (Reheat.fee baseFee) c.P fee := .out (by bank []) (by bank [])
  refine ⟨fun _ => ?_, fun _ => ?_, h.proxy v, ?_, ?_⟩
  · simp only [Scheduled.side, depart_apply, LinearIsometryEquiv.symm_apply_apply]
    exact h.reset _
  · simp only [Scheduled.direct, depart_apply, LinearIsometryEquiv.symm_apply_apply]
    exact h.reset _
  · intro full k t ht
    rw [funext (h.q k t)]
    rw [← range (i := i)] at ht
    exact ((warmed k full).q _ ht).relax lo hi
  · intro full d hd
    rw [funext (h.q _ _), ← (Wound.fixed (i := i)).split]
    refine (((warmed .pre full).bonus _ (setup .pre).right
      (le_trans (by bank []) (setup .pre).length.1)).relax lo hi).subset ?_
    exact (donor_band hd).trans (closedBall_subset_closedBall region_cabin)

end Stage
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Sparks

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open HarmonicTransfer.Asymptotic StableCascade.PhysicalCascade StableCascade.Mesh
  StableCascade.MemoryGeometry StableCascade.Fuse Playback StableCascade.CapsuleExposure.Drums

public theorem spark [KernelTheory] [Chamber.ViscousTheory] : WStep
    (Horizon.FrontReady Relay.Docked Reheat.Upgrade
     Embodied Scheduled Fuse.Shown Entered Repertory Authority Departure.Fuel AmbientField.Climate.Forecast)
    (: SparkReady) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  filter_upwards [Tropical.eventually_funded, Horizon.FrontReady.good, Relay.Docked.good,
    Reheat.Upgrade.good, Embodied.good, Scheduled.lit, Repertory.good,
    Sparks.licensed, CavityDisplay.vantage]
    with i _ f d up concrete lit rep license v c
  have := concrete.stock
  have := concrete.layout
  have h : Sparks.Stage c :=
    ⟨d c, f c, fun _ => license _, rep, concrete, fun _ => lit _⟩
  exact h.finish v fun k full => up (h.offer k full)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking
