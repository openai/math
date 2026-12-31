module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeBeamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Diagonal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemCellar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryWeather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeEven
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Primary response to the transmitted command

Reflecting proof, ADS (`isynth`). At the regular station the primary cell
satisfies an effective equation through high precision when its angular
potential is read **from that cell alone**, by the compensated formula.
This is thanks to cancellation of the scalar distant field between
sensor and packet equations.

Its change in shape from design is then, to high precision, the one
prescribed by the infinitesimal steering solution scaled by command
amplitude. In more detail:

* `dip`: the other cells' linear-in-y field (truncation).
* `heart`, `surge`: packet residuals after compensation; `ward`:
  effective time balance.
* We carry out the local comparison conditional on `Stroke` (that
  dip has the right command template and an infinitesimal response
  is available). Control the constant discrepancy by time balance;
  close an estimate of actual packet shape using Taylor remainders in
  the tier space and the linear inverse in the axial slice.
* `split`: the actual dip has this template, by the solved global
  field identities.
* `velocity`: conclusion for radial momentum velocity, if the measured
  velocity is indeed read through dipole order (`Arrives`, later
  obtained).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Now

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

section

variable [Zoom]

theorem price_dot {ι : Type} [Fintype ι] {u v : ι → K} {p q}
    (hu : Price p u) (hv : Price q v) : Price (p+q) (u ⬝ᵥ v) :=
  Price.sum fun i _ => (hu i).mul (hv i)

theorem cross_self (u : Fin 3 → K) : cross3 u u = 0 := by
  funext i
  obtain ⟨_, _, h⟩ := GradCalc.cross_form i
  rw [h, mul_comm, sub_self]
  rfl

theorem price_project [KGeom] {n : KS2} {p} {d r t : Fin 3 → K}
    (h : Price p (d - (r+t))) (tv : t ⬝ᵥ n.val = 0) (tm : t 2 = 0)
    (rm : r 2 = (r ⬝ᵥ n.val) * n.val 2) :
    Price p (d ⬝ᵥ n.val - r ⬝ᵥ n.val) ∧ Price p (d 2 - (d ⬝ᵥ n.val) * n.val 2) := by
  have pn := (exactPrice_ksph_val n).price
  have a := price_dot h pn
  rw [sub_dotProduct, add_dotProduct, tv, add_zero, add_zero] at a
  refine ⟨a, ?_⟩
  have b := a.sub_symm.mul (pn 2)
  rw [sub_mul, add_zero, ← rm] at b
  have c := h 2
  rw [Pi.sub_apply, Pi.add_apply, tm, add_zero] at c
  exact c.sub_trans b

end

variable [Request] [Design] [Block] [Loom]

-- Common ambient context for internal station lemmas.

set_option linter.unusedSectionVars false

variable [Loft] [Vapor] [Cleared] [Through]
variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal] [Turn] [Wish]
variable [ClearedSuccess] [RawAD] [LoftLaws] [HullLaw] [FitTheory]

abbrev X : Sheaf := x.X 0
abbrev ν := x.nu 0
abbrev R := x.u 0
abbrev β := primaryβ • axisZ

/-- First moments contributed by the other cells, at primary cell scale. -/
def dip : Trio :=
  let F := x.day.sumField true x.lam 0
  Trio.mk 0 F.second F.third

theorem width : w ∈ Prime.widths :=
  ⟨(show 1 - a₀ ≤ baseTier by zprice []).trans Room.second.hi_mem.1,
   Room.second.hi_mem.2⟩

theorem spin_rate : R • x.speed.Ω = β := by
  change x.u 0 • x.rate • axisZ = _
  have h : x.Δ * mon Vv ≠ 0 := mul_ne_zero ledger.Δ_pos.ne' (mon_pos _).ne'
  rw [smul_smul, Sh.u, Sh.rate, mul_comm _ (Loft.beta _), mul_assoc,
    mul_inv_cancel₀ h, mul_one, LoftLaws.beta_zero]

theorem color_rate : R • (x.speed.ν 0) = ν := by
  change R • (x.phases.val 0) = _
  rw [Sh.phases_of_lifts _ ledger.frequencies]
  exact smul_inv_smul₀ (ledger.u_pos 0).ne' _

theorem PX : X.Plain :=
  deck.plain.site 0

theorem fitsX : X.Fits (Loft.tray 0) false w :=
  deck.fits.site 0

theorem house : (Loft.tray 0).Housed false w :=
  ⟨deck.tier, (deck.valid 0 deck.primary).firm
    ⟨deck.tier.1.trans deck.tier.2, le_rfl⟩ (Bool.false_le _), deck.drop 0⟩

theorem tX : X.Tight (Loft.tray 0) false 1.1 :=
  deck.matchGrid.tight.site 0

theorem cX : X.Cased :=
  fitsX.cased house

/-! ## The effective equation -/

def window : Trio :=
  Trio.scalar (-air X)

def error : Trio :=
  Trio.scalar ((x.day.optField x.lam 0).first + air X)

def heart : Sheaf :=
  afG 0 X + window.bend X - X.detune β ν

/-- Residual including command dipoles. -/
def surge : Sheaf :=
  heart + dip.bend X

variable [Book] [Prime] [Mem.Palette] [Script] [Lock.Foundry] [LoftLinks]
variable [SingleTheory] [TruncTheory] [MicroTheory]
variable [LaceTheory]

open Wave.SingleTheory

theorem fitsX' : X.Fits Prime.stem.can false w := by
  rw [← LoftLinks.tray_zero]
  exact fitsX

theorem air_even : EvenZ 1.1 (air X) :=
  (LaceTheory.air_even width fitsX').weaken deck.tier.2

theorem good_window : window.Good 1.1 :=
  Trio.good_scalar air_even.neg

theorem truncated : x.day.Truncated x.lam :=
  deck.truncated day_cabin lam_mem

theorem good_dip : dip.Good 1.1 :=
  have r := (TruncTheory.point truncated).sum_good true 0
  ⟨EvenZ.zero, r.second, r.odd, r.third⟩

theorem good_error : error.Good 100 :=
  Trio.good_scalar (((TruncTheory.point truncated).opt_good 0).first.add
    (air_even.weaken (by norm_num)))

theorem tight_surge : surge.Tight (Loft.tray 0) false 1.1 :=
  have m := house.firm
  (((afG.tight m _ tX).add (bends.tight m good_window tX)).sub
    ((tunes.maneuver _ _).tight m tX)).add (bends.tight m good_dip tX)

theorem opt : x.day.optField x.lam 0 = window + dip + error := by
  simp only [dip, window, error]
  apply Trio.ext
  · simp only [Trio.add_first, Trio.scalar_first, Trio.mk_first]
    abel
  · simp
  · simp

theorem surge_eq : surge + error.bend X = x.day.Gopt x.lam 0 := by
  have g := (trios.solid (by norm_num : (0:ℝ) < 1.1)).add good_window good_dip
  change heart + _ + _ = afG (x.lam 0) X + (x.day.optField x.lam 0).bend X -
    R • X.detune x.speed.Ω (x.speed.ν 0)
  rw [heart, opt, lam_primary, ← tunes.smul _ _ _ PX, spin_rate, color_rate,
    bends.add_left (g.weaken (by norm_num : (1.1:ℝ) ≤ 100)) good_error PX,
    bends.add_left good_window good_dip PX]
  abel

abbrev peak : ℝ := Bb + Jj + 0.1 * Vv

theorem price_error : Price peak error := by
  have a := MicroTheory.deck deck day_cabin lam_mem primary.exactPrice.price
  have e : x.day.divSensor x.lam = 0 := ClearedSuccess.profile.success.sensor
  change Price peak (_ - air X - _) at a
  rw [e, sub_sub, add_comm, zero_sub] at a
  have d := a.neg
  rw [neg_neg] at d
  exact Trio.price_iff.mpr ⟨d, Price.zero, Price.zero⟩

theorem price_gopt : Price peak (x.day.Gopt x.lam 0) := by
  have g := TruncTheory.divided ClearedSuccess.profile.divide day_cabin lam_mem
  have a := (g.opt 0 primary.exactPrice.price).sub_symm
  change Price peak (_ - x.G none 0) at a
  have e : x.G none = 0 := ClearedSuccess.profile.success.G
  rwa [e, Pi.zero_apply, sub_zero] at a

theorem price_surge : Price (Bb + 0.09 * Vv) surge := by
  rw [← add_sub_cancel_right surge (error.bend X), surge_eq]
  exact (price_gopt.mono (by zprice [])).sub
    ((bends.price good_error PX price_error (X_price 0)).mono (by zprice []))

variable [Degree.PairTheory]

theorem ward :
    Price (Bb + 0.085 * Vv) (∫ᶻ n, dip.second n * budρ 0 X n ∂kProb2) := by
  have heartWard : budPair 0 heart (X.rTime 0) = 0 := by
    rw [heart, budPair_bilinear.sub_left, budPair_bilinear.add_left,
      wards.af_time 0 cX, wards.tune_time 0 _ _ cX, wards.bend_time 0 good_window cX]
    simp [window]
  have e : budPair 0 surge (X.rTime 0) = _ := calc
    _ = budPair 0 (dip.bend X) (X.rTime 0) := by
      rw [surge, budPair_bilinear.add_left, heartWard, zero_add]
    _ = _ := wards.bend_time 0 good_dip cX
  rw [← e]
  exact (price_budPair (tight_surge.plain house.firm.ready) (PX.retain.time 0)
    price_surge ((PX.actions (X_price 0)).time .zero) .zero).mono (by zprice [])

/-! ## Fixing the constant mode

Dipoles contain a scalar term in the second component. We compare
against an infinitesimal steering solution that fixes its own scalar
by time balance already.
-/

open WGeo.Prime (stem)

abbrev T := Stencil.amp

theorem price_T : Price Bb T := by
  rw [T, Stencil.amp]
  zprice [Loom.N_price]

def constant (k : K) : Trio := Trio.mk 0 (fun _ => k) 0

theorem good_constant (k : K) : (constant k).Good 1.1 :=
  ⟨EvenZ.zero, EvenZ.const _, fun _ => (neg_zero (G := Fin 3 → K)).symm, .const _⟩

/-- Compatible infinitesimal steering. -/
structure Stroke (j : Trio) (y : Bud) : Prop where
  split : ∃ k, dip = T • j + constant k
  good : j.Good 1.1
  price : Price (-(c 34 : ℝ)) j
  ward : (∫ᶻ n, j.second n * stem.ρ n ∂kProb2) = 0
  allowed : Prime.Allowed (1-a₀) { (0 : Mem.Aux) with y := y }
  price_y : Price (-(c 34 : ℝ)) y
  packet : stem.dG y = -j.bend stem.X
  cut : difZ miss stem.toBud y = 0

/-- Target of the self-improvement. -/
abbrev highMark : ℝ := Bb + 0.06 * Vv

theorem k_mass : ExactPrice 0 (integralZ kProb2 (budρ 0 X)) := by
  rw [← lam_primary, ← moments.mass_eq _ PX]
  exact (ledger.mass 0).2

variable [PrimeLaws]

namespace Stroke

variable {j : Trio} {y : Bud} (h : Stroke j y)
variable {p : ℝ} (lo : c 71 ≤ p) (hi : p ≤ highMark)
variable (dx : Price (0.8 * p) (X - stem.X))
include h

include lo dx in
theorem against :
    Price (0.7 * p) (∫ᶻ n, j.second n * budρ 0 X n ∂kProb2) := by
  let m := budTrio 0 X
  let n := budTrio stem.lam stem.X
  let a := Trio.scalar j.second
  have pa : Price (-(c 34 : ℝ)) a :=
    Trio.price_iff.mpr ⟨(Trio.price_iff.mp h.price).2.1, Price.zero, Price.zero⟩
  have pm : Price (0.75 * p) (m - n) := by
    dsimp only [m, n]
    rw [PrimeLaws.lam]
    exact (moments.price_sub PX ref_plain (by zprice []) .zero .zero
      (X_price 0) ref_price (by rw [sub_zero]; exact .zero) dx).mono (by zprice [lo])
  have e : a.pair n = 0 := (Trio.scalar_pair ..).trans h.ward
  have lm : Lifts m := (moments.reg _ PX).liftsOn
  have ln : Lifts n := (moments.reg _ ref_plain).liftsOn
  have s := trios.pair_price (Trio.good_scalar h.good.second).lifts (lm.sub ln) pa pm
  change Price _ (a.pair (m - n)) at s
  rw [Trio.pair_sub, e, sub_zero, show a = Trio.scalar j.second from rfl,
    Trio.scalar_pair] at s
  exact s.mono (by zprice [lo])

include lo hi dx

theorem constant_gain {k} (e : dip = T • j + constant k) :
    Price (p + c 55) k := by
  have r := Now.ward
  rw [e, Trio.add_second, Trio.smul_second] at r
  simp only [constant, Trio.mk_second, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, integralZ_add, integralZ_const_mul] at r
  have d := ((r.mono (show p + c 55 ≤ _ by zprice [hi])).sub
    ((price_T.mul (h.against lo dx)).mono (by zprice [hi])))
  rw [add_sub_cancel_left] at d
  zprice [d, k_mass]

theorem dip_gain :
    Price (p + c 55) (dip - T • j) := by
  obtain ⟨k, e⟩ := h.split
  rw [e, add_sub_cancel_left]
  exact Trio.price_iff.mpr ⟨Price.zero, fun _ => h.constant_gain lo hi dx e, Price.zero⟩

theorem packet_gain :
    Price (p + c 54) (heart - T • stem.dG y) := by
  obtain ⟨k, e⟩ := h.split
  have pk : Price (p + c 55) (constant k) := by
    have d := h.dip_gain lo hi dx
    rwa [e, add_sub_cancel_left] at d
  have shift : Price (0.75 * p) (j.bend X - j.bend stem.X) := by
    have g := bends.add_right h.good (PX.sub ref_plain) ref_plain
    rw [sub_add_cancel, ← sub_eq_iff_eq_add] at g
    rw [g]
    exact (bends.price h.good (PX.sub ref_plain) h.price dx).mono (by zprice [lo])
  have add := bends.add_left ((trios.solid (by norm_num)).smul h.good T)
    (good_constant k) PX
  have a := price_surge
  rw [surge, e, add, bends.smul_left T h.good PX] at a
  have b : Price (p + c 54) ((constant k).bend X) :=
    (bends.price (good_constant k) PX pk (X_price 0)).mono (by zprice [])
  have d := (a.mono (by zprice [hi])).sub b
  rw [← add_assoc, add_sub_cancel_right] at d
  have f := d.sub ((price_T.smul shift).mono (by zprice [hi]))
  rw [smul_sub] at f
  rw [h.packet, smul_neg]
  convert f using 1
  abel

end Stroke

/-! ## Taylor estimates in a tier -/

open Wave.Mem Wave.Engine

theorem can : DeckOK stem.can true w := by
  have a := deck.valid 0 deck.primary
  rw [← LoftLinks.tray_zero]
  exact ⟨deck.tier, by simpa using a, deck.drop 0, fun _ => deck.nosat⟩

abbrev fit := Bud.Fits stem.can false w

abbrev seed : Bud := stem.toBud

theorem seed_fit : fit seed :=
  ⟨fun h => (h PrimeLaws.lam).elim, (PrimeLaws.even.toEvenZ.weaken width.1),
    PrimeLaws.fits.mono width.1⟩

/-- Column-free axial variations. -/
def Clean (z : Bud) :=
  Prime.Allowed w { (0 : Aux) with y := z }

namespace Clean

variable {z y : Bud} (hz : Clean z) (hy : Clean y)
include hz

theorem eligible : fit z := ⟨fun h => (h hz.lam).elim, hz.even.toEvenZ, hz.fits⟩

include hy in
theorem add : Clean (z+y) :=
  ⟨add_eq_zero_iff_eq_neg.mpr (by rw [hz.lam, hy.lam, neg_zero]),
   add_eq_zero_iff_eq_neg.mpr (by rw [hz.w, hy.w, neg_zero]),
   hz.fits.add hy.fits,
   fun θ => (Sheaf.act_add ..).trans (congrArg₂ _ (hz.axial θ) (hy.axial θ)),
   hz.even.add hy.even,
   hz.axial_W.add hy.axial_W,
   LaceTheory.slice_add width hz.fits hy.fits hz.slice hy.slice,
   fun _ _ _ => rfl,
   fun _ _ => rfl⟩

theorem smul (a : K) : Clean (a • z) :=
  ⟨show a • z.lam = 0 from (congrArg _ hz.lam).trans (smul_zero a),
   show a • z.w = 0 from (congrArg _ hz.w).trans (smul_zero a),
   hz.fits.smul _,
   fun θ => (Sheaf.act_smul ..).trans (congrArg _ (hz.axial θ)),
   hz.even.smul _,
   hz.axial_W.smul _,
   LaceTheory.slice_smul width hz.fits _ hz.slice,
   fun _ _ _ => rfl,
   fun _ _ => rfl⟩

include hy in
theorem sub : Clean (z-y) := by
  rw [sub_eq_add_neg, ← neg_one_smul K y]
  exact hz.add (hy.smul _)

theorem cost {p} (hg : Price p (stem.dG z)) (hm : Price p (difZ miss seed z)) :
    Price (p - c 34) z := by
  refine (LaceTheory.cost width hz ?_ hm).1
  simpa [Stem.cols] using hg

end Clean

variable [CellarTheory]

theorem sky : Bud.Sky stem.can false w :=
  CellarTheory.sky can (Bool.false_le _)

def repo : Wallet Bud :=
  ⟨_, sky.cash⟩

abbrev Start := repo.ball 0 seed

theorem tabs {z : Bud} (hz : z ∈ Start) :
    repo (-(c 29 : ℝ)) z := by
  rw [← sub_add_cancel z seed]
  exact ((Wallet.mem_ball.mp hz).mono (by zprice [])).add ⟨seed_fit, PrimeLaws.price⟩

abbrev forecast (z : Bud) := afWind z.X

abbrev fee : ℝ := -(c 42 : ℝ)

abbrev Map {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
    (f : Bud → E) : Prop :=
  OnBall repo (Wallet.cash E) 0 fee f seed

variable [Preset] [WeatherTheory]

theorem test {z} (hz : z ∈ Start) : Primary.Test Prime.pose w z.X :=
  ⟨PrimeLaws.valid, width, PrimeLaws.can ▸ (tabs hz).1.X⟩

theorem tabsX {z} (hz : z ∈ Start) : Price (-(c 29 : ℝ)) z.X :=
  Bud.eye_X.price (tabs hz).2

theorem route {z : K → Bud} (hz : Arc z) (hm : Set.MapsTo z delta Start) :
    Arc (fun t => (z t).G) ∧ Arc (fun t => miss (z t)) ∧ Arc (fun t => forecast (z t)) := by
  obtain ⟨a, b, -⟩ := sky.arc (fun _ h => (tabs (hm h)).1) hz (fun _ h => (tabs (hm h)).2)
  obtain ⟨c, d⟩ := WeatherTheory.arc (fun _ h => test (hm h)) (fun _ h => tabsX (hm h))
    (Bud.eye_X.arc hz)
  exact ⟨a, c.gadd b, d⟩

theorem bounds {z} (hz : z ∈ Start) :
    Price fee (z.G, miss z, forecast z) := by
  have ha : z.Air := ⟨_, _, _, _, can, Bool.false_le _, (tabs hz).1⟩
  obtain ⟨a, b, -⟩ := (CellarTheory.solo ha).price (tabs hz).2 (by zprice [])
  obtain ⟨c, d⟩ := WeatherTheory.cost (test hz) (tabsX hz)
  exact ⟨a.mono (by zprice []), (c.mono (by zprice [])).add (b.mono (by zprice [])),
    d.mono (by zprice [])⟩

theorem packet_map : Map Bud.G :=
  OnBall.of_bound (fun _ h m => (route h m).1) (fun _ h => (bounds h).1)

theorem cut_map : Map miss :=
  OnBall.of_bound (fun _ h m => (route h m).2.1) (fun _ h => (bounds h).2.1)

theorem forecast_dif (y : Bud) : difZ forecast seed y = difZ afWind stem.X y.X := by
  rw [← difZ_line (f := forecast), ← difZ_line (f := afWind)]
  rfl

theorem forecast_map : Map forecast :=
  OnBall.of_bound (fun _ h m => (route h m).2.2) (fun _ h => (bounds h).2.2)

/-! ## Compensate the measured packet -/

/-- Bud with station shape and frequencies. -/
def bare : Bud :=
  { seed with X := X, nu := ν }

theorem bare_fit : fit bare :=
  { seed_fit with X := fitsX' }

theorem bare_close : repo (0.001 * Jj) (bare - seed) := by
  refine ⟨⟨?_, seed_fit.W.sub seed_fit.W, fitsX'.sub seed_fit.X⟩, ?_⟩
  · exact fun h => (h (sub_self _)).elim
  · simpa only [Bud.price_iff, bare, Bud.sub_lam, Bud.sub_w, Bud.sub_b, Bud.sub_W,
      Bud.sub_nu, Bud.sub_X, sub_self, Price.zero, true_and] using And.intro nu_close X_close

/-- Miss on the cut to compensate. -/
def bill := miss bare

theorem bill_even : EvenZ w bill :=
  (LaceTheory.air_even width fitsX').add (sky.pot bare_fit)

variable [ArcTheory]

theorem price_bill : Price (c 72) bill := by
  have d := (cut_map.lip (bare_close.mono (by zprice [])) Wallet.ball_self bare_close).price
  simp only [seed, PrimeLaws.miss, sub_zero] at d
  exact d.mono (by zprice [])

theorem ax : X.Axial Pose.wind := by
  have g := coast.self_regular.tip 0
  rwa [LoftLinks.tilt_zero, LoftLinks.wind_zero, Sheaf.tilt_zero_iff] at g

theorem ax_density : KS2.Axial bare.ρ := by
  intro a n
  let m := KS2.rotate (KS3.az a) n
  have h := moments.act (KS3.az a) (a • Pose.wind) bare.lam PX
  rw [← Sheaf.turn, ax a] at h
  have e := congrArg (fun j => j.first m) h
  change bare.ρ m = bare.ρ (KS2.rotate (KS3.az a)⁻¹ m) at e
  simpa only [m, KS2.inv_rotate] using e

variable [ThroughTheory] [GenericTheory] [KAreaRender]

theorem ax_bill : KS2.Axial bill :=
  have g : EvenZ 1.1 bare.ρ := (moments.tight house.firm bare.lam tX).first
  have h := (ThroughTheory.smooth_val.good 0).axial g.reg.smoothZ ax_density
  (LaceTheory.air_axial width fitsX' ax).add
    ((PrimeLaws.axial_W.sub h).sub (.const bare.b))

def rebate := integralZ kProb2 bill
def relief := (fun _ => rebate) - bill

theorem price_rebate : Price (c 72) rebate := by
  have m : Price 0 kProb2.mass := by rw [kProb_mass]; exact Price.one
  simpa only [rebate, zero_add] using price_integralZ_finite m bill_even.lifts
    (fun n _ => price_bill n)

theorem price_relief : Price (c 72) relief :=
  fun n => price_rebate.sub (price_bill n)

theorem even_relief : EvenZ0 w relief := by
  refine ⟨(EvenZ.const _).sub bill_even, ?_⟩
  change (∫ᶻ n, rebate - bill n ∂kProb2) = _
  rw [integralZ_sub, integralZ_const, kProb_mass, one_smul, rebate, sub_self]

/-- Bud with compensated cut. -/
def Y : Bud :=
  { bare with W := seed.W + relief, b := seed.b + rebate }

theorem Y_pot : Y.pot = -air X := by
  funext n
  let k := Through.val 0 bare.ρ n
  change seed.W n + (rebate - (air X n + (seed.W n - k - seed.b))) -
    k - (seed.b + rebate) = -air X n
  abel

theorem Y_cut : miss Y = 0 := by
  change air X + Y.pot = 0
  rw [Y_pot, add_neg_cancel]

theorem Y_packet : Y.G = heart := by
  have l : Y.lam = 0 := PrimeLaws.lam
  have b : Y.w = β := PrimeLaws.w
  funext u
  rw [Bud.G, l, b, Y_pot, heart, Pi.sub_apply, Pi.add_apply, window, bends.scalar, Sheaf.detune,
    sub_sub]
  rfl

theorem Y_clean : Clean (Y - seed) := by
  have d : (Y-seed).W = relief := add_sub_cancel_left _ _
  refine ⟨sub_self _, sub_self _, fitsX'.sub seed_fit.X, ?_, d.symm ▸ even_relief,
    d.symm ▸ (KS2.Axial.const rebate).sub ax_bill, ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩
  · have a := coast.regular.tip 0
    rw [LoftLinks.tilt_zero, LoftLinks.wind_zero, Sheaf.tilt_zero_iff] at a
    change Sheaf.Axial Pose.wind (X - stem.X)
    rw [← LoftLinks.X_zero]
    exact a
  · change Prime.slice (X - stem.X) (ν - stem.nu)
    rw [← LoftLinks.X_zero, ← LoftLinks.nu_zero]
    exact (LoftLinks.slice_iff ..).mp settled.slice

theorem Y_close : repo (c 72) (Y - seed) := by
  refine ⟨Y_clean.eligible, ?_⟩
  rw [Bud.price_iff, Y, bare]
  simp only [Bud.sub_lam, Bud.sub_w, Bud.sub_b, Bud.sub_W, Bud.sub_nu, Bud.sub_X, sub_self,
    add_sub_cancel_left]
  exact ⟨Price.zero, price_rebate, Price.zero, price_relief,
    nu_close.mono (by zprice []), X_close.mono (by zprice [])⟩

theorem Y_start : Y ∈ Start := Y_close.mono (by zprice [])

/-! ## Closing the shape estimate -/

namespace Stroke

variable {j : Trio} {y : Bud} (h : Stroke j y)
include h

theorem clean : Clean y :=
  { h.allowed with fits := h.allowed.fits.mono width.1, even := h.allowed.even.weaken width.1 }

theorem size : repo (-(c 34 : ℝ)) y :=
  ⟨h.clean.eligible, h.price_y⟩

variable {p : ℝ} (lo : c 71 ≤ p) (hi : p ≤ highMark)
variable (hyp : repo (0.8 * p) (Y - seed))

include lo hyp

theorem tangent {E : Type} [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Gauze E]
    {f : Bud → E} (hf : Map f) :
    Price (p + c 54)
      (difZ f seed (Y - seed - T • y) - (f Y - f seed - T • difZ f seed y)) := by
  rw [hf.difZ_sub Wallet.ball_self hyp.has (h.size.has.smul T),
    hf.difZ_smul Wallet.ball_self h.size.has, sub_sub_sub_cancel_right]
  exact (hf.remainder Y_start Wallet.ball_self hyp).price.sub_symm.mono (by zprice [lo])

include hi

/-- One step of improvement of the shape estimate. -/
theorem gain :
    repo (p + c 53) (Y - seed - T • y) := by
  have g : Price (p + c 54) (Bud.G Y - Bud.G seed - T • difZ Bud.G seed y) := by
    rw [Y_packet, seed, PrimeLaws.packet, sub_zero]
    exact h.packet_gain lo hi (Bud.eye_X.price hyp.price)
  have d : Price (p + c 54) (stem.dG (Y - seed - T • y)) := by
    have a := (h.tangent lo hyp packet_map).add g
    rw [sub_add_cancel] at a
    exact a
  have m := h.tangent lo hyp cut_map
  rw [Y_cut, seed, PrimeLaws.miss, h.cut, smul_zero] at m
  simp only [sub_zero] at m
  have c' := Y_clean.sub (h.clean.smul T)
  exact ⟨c'.eligible, (c'.cost d m).mono (by zprice [])⟩

omit lo hi hyp

theorem across :
    repo (0.8 * highMark) (Y - seed) := by
  refine ⟨Y_clean.eligible, ?_⟩
  by_contra bad
  have low : Low (0.8 * highMark) (Y - seed) := fun h => bad h.price
  have d := Y_close.price
  obtain ⟨q, exactQ⟩ := ZoomCalc.between d low
  have lo : c 71 ≤ q := by zprice [d, exactQ]
  have hi : q ≤ 0.8 * highMark := exactQ.low_iff.mp low
  have gain := h.gain lo (by zprice [hi]) ⟨Y_clean.eligible, exactQ.price.mono (by zprice [lo])⟩
  have g := gain.price.add ((price_T.smul h.price_y).mono (by zprice [hi]))
  rw [sub_add_cancel] at g
  zprice [g, exactQ]

theorem dip_estimate : Price highMark (dip - T • j) :=
  (h.dip_gain (by zprice []) le_rfl (Bud.eye_X.price h.across.price)).mono (by zprice [])

theorem forecast_estimate :
    Price highMark (afWind X - afWind stem.X - T • difZ afWind stem.X y.X) := by
  have g := forecast_map.derivative Wallet.ball_self (h.gain (by zprice []) le_rfl h.across)
  have t := h.tangent (by zprice []) h.across forecast_map
  have e := (t.mono (show highMark ≤ _ by zprice [])).sub_symm.add
    (g.price.mono (by zprice []))
  rw [sub_add_cancel] at e
  rw [forecast_dif] at e
  exact e

end Stroke

/-! ## Delivery of the commanded moments -/

theorem T_ne : T ≠ 0 :=
  div_ne_zero (mon_pos _).ne' Loom.N_price.ne_zero

theorem power : R * x.scale = T := by
  rw [R, Sh.u, LoftLaws.beta_zero, primaryβ, mul_assoc x.Δ, ← mon_add, add_sub_cancel,
    Sh.scale, T, Stencil.amp, mon_add]
  -- x.Δ cancels
  field_simp [ledger.Δ.ne_zero, Loom.N_price.ne_zero]

def lag (i : Site) : K := 0 - x.q i
def cot (i : Site) : K := K.cos (lag i) / K.sin (lag i)
def toll (i : Site) : K := -cot i * integralZ kProb2 (x.ρ i)
def impulse (i : Site) := Through.impact (lag i) (x.ρ i)

theorem start : x.q 0 = 0 := deck.start

theorem lag_zero : lag 0 = 0 := by rw [lag, start, sub_zero]

theorem cot_zero : cot 0 = 0 := by rw [cot, lag_zero, K.sin_zero, div_zero]

theorem lag_lifts : Lifts lag := (LiftsOn.const 0).sub ledger.grid.lifts_q

theorem cot_lifts : Lifts cot := by
  have hn := Degree.lifts_update lag_lifts.cos 0 0
  have hd := Degree.lifts_update lag_lifts.sin 0 1
  refine (hn.div hd ?_).congr ?_
  · intro i _
    obtain rfl|h := eq_or_ne i 0
    · rw [Function.update_self]; exact one_ne_zero
    rw [Function.update_of_ne h]
    change K.sin (0 - x.q i) ≠ 0
    nth_rw 1 [← start]
    exact (ledger.grid.apart (ledger.u_pos 0).ne' (ledger.u_pos i).ne' (Ne.symm h)).1
  · intro i _
    dsimp only
    obtain rfl|h := eq_or_ne i 0
    · simp [cot_zero]
    rw [Function.update_of_ne h, Function.update_of_ne h]; rfl

variable [KmanTheory]

theorem time_zero : Through.time (lag 0) (x.ρ 0) = 0 := by
  have e := ThroughTheory.time_neg 0 (ledger.ρ 0).reg.smoothZ
  rw [neg_zero] at e
  rw [lag_zero]
  exact neg_eq_self.mp e.symm

theorem impulse_zero : impulse 0 = 0 := by
  have e := ThroughTheory.reg_neg 0 (ledger.ρ 0).reg.smoothZ
  rw [neg_zero] at e
  rw [impulse, Through.impact, lag_zero, K.sin_zero, div_zero, mul_zero, zero_smul, zero_add]
  exact neg_eq_self.mp e.symm

abbrev share := x.day.share true x.lam 0

theorem share_pair (i : Site) (n) :
    (share i).second n = R * (toll i + Through.time (lag i) (x.ρ i) n) ∧
    (share i).third n = R • KS2.grad (impulse i) n := by
  rw [share, Boat.share]
  obtain rfl|h := eq_or_ne i 0
  · have e : KS2.grad 0 = 0 := by
      simpa only [zero_smul] using KS2.grad_smul (SmoothZ.const (0 : K)) 0
    simp [toll, cot_zero, time_zero, impulse_zero, e]
  rw [ite_eq_left ⟨Ne.symm h, (ledger.u_pos _).ne', (ledger.u_pos _).ne'⟩, deck.start]
  exact ⟨rfl, rfl⟩

theorem field_time : x.fieldTime 0 = (2:K) • x.g := by
  have e := congrFun settled.U' 0
  rw [Sh.U', mul_zero, K.cos_zero, mul_one, Pi.zero_apply, sub_eq_zero] at e
  exact e.symm

theorem dip_second (n) :
    dip.second n = T * (2 * Turn.cmd n) + R * integralZ siteZ toll := by
  change (x.day.sumField true x.lam 0).second n = _
  rw [Boat.sumField, Boat.selfField, Trio.add_second, Trio.scalar_second, zero_add,
    Trio.integral_second]
  change (∫ᶻ i, (share i).second n ∂siteZ) = _
  simp only [(share_pair _ _).1, integralZ_const_mul, integralZ_add]
  change R * (integralZ siteZ toll + x.fieldTime 0 n) = _
  rw [field_time, Sh.g, smul_comm, Pi.smul_apply, Pi.smul_apply]
  simp only [smul_eq_mul]
  rw [mul_add, ← mul_assoc R x.scale, power, add_comm]

theorem width_nonneg : 0 ≤ w :=
  (show 0 ≤ 1 - a₀ by zprice []).trans width.1

theorem impulse_reg (i) : RegularZ w (impulse i) Set.univ :=
  (ThroughTheory.good_impact _).reg width_nonneg (ledger.ρ i).reg

theorem impulse_lifts (n) : Lifts (fun i => impulse i n) := by
  have ops {M} (h : Through.SmoothOp M) : Lifts (fun i => M (lag i) (x.ρ i) n) :=
    (h.lifts lag_lifts (fun i _ => (ledger.ρ i).reg)
      (ledger.lifts.mono (Set.subset_univ _))).comp (.pair .id (.const n))
      (fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩)
  exact (((LiftsOn.const (-2 : K)).mul cot_lifts).mul (ops ThroughTheory.smooth_poisson)).add
    (ops ThroughTheory.smooth_reg)

theorem impulse_sum (n) :
    x.h n = ∫ᶻ i, impulse i n ∂siteZ := by
  rw [← settled.imp, Sh.fieldImpact]
  exact integralZ_congr' (fun i _ => by
    obtain rfl|h := eq_or_ne i 0
    · simp [impulse_zero]
    · simp [impulse, lag, h])

variable [SiteTheory] [IntegrationTheory] [TurnLaw]

theorem h_smooth : SmoothZ x.h Set.univ :=
  (SmoothZ.const _).smul TurnLaw.imp.reg.smoothZ

theorem impulse_grad (n) :
    KS2.grad x.h n = ∫ᶻ i, KS2.grad (impulse i) n ∂siteZ := by
  funext j
  let v : Fin 3 → K := Pi.single j 1
  rw [integralZ_apply, ← dotProduct_single_one (KS2.grad x.h n) j,
    ← (KS2.grad_dif h_smooth n v).difZ]
  simp only [impulse_sum]
  rw [(hasDifZ_integralZ_finite_hol
    (f := fun a i => impulse i (KSph.toSph a))
    (fun i _ => ((impulse_reg i).hol n (Set.mem_univ _)).pull_ksph width_nonneg)
    (fun _ _ => impulse_lifts _)
    (NearZ.disc ..) v).difZ]
  refine integralZ_congr' (fun i _ => ?_)
  exact (KS2.grad_dif (impulse_reg i).smoothZ n v).difZ.trans (dotProduct_single_one ..)

theorem dip_third (n) :
    dip.third n = T • KS2.grad Turn.imp n := by
  change (x.day.sumField true x.lam 0).third n = _
  rw [Boat.sumField, Boat.selfField, Trio.add_third, Trio.scalar_third, zero_add,
    Trio.integral_third]
  change (∫ᶻ i, (share i).third n ∂siteZ) = _
  simp only [(share_pair _ _).2, integralZ_smul, ← impulse_grad]
  rw [Sh.h, KS2.grad_smul TurnLaw.imp.reg.smoothZ, Pi.smul_apply, smul_smul, power]

theorem split (a : K) :
    ∃ k, dip = T • Oar.oar a + constant k := by
  refine ⟨R * integralZ siteZ toll - T*a, Trio.ext ?_ ?_ ?_⟩
  · simp [dip, Oar.oar, constant]
  · funext n
    rw [dip_second]
    simp [Oar.oar, constant, mul_add]
  · funext n
    rw [dip_third]
    simp [Oar.oar, constant]

theorem oar_good (a) : (Oar.oar a).Good 1.1 := by
  obtain ⟨k, e⟩ := split a
  have s := trios.solid (show (0 : ℝ) < 1.1 by norm_num)
  have h := s.smul (s.sub good_dip (good_constant k)) T⁻¹
  rwa [e, add_sub_cancel_right, inv_smul_smul₀ T_ne] at h

/-! ## Transfer to the measured velocity -/

abbrev fineMark : ℝ := Bb + 0.03 * Vv

def swirl (n : KS2) := cross3 β n.val

/-- Dipole prediction at station shape. -/
def bearing (n : KS2) :=
  afWind X n - dip.second n • n.val - dip.third n + swirl n

/-- Condition on the measured velocity, independent of steering. -/
def Arrives : Prop :=
  Price fineMark (breeze x.boat - bearing)

def changeAt (n : KS2) :=
  breeze x.boat n - afWind stem.X n

open Oar

theorem swirl_size (n) : Price (Bb - Vv) (swirl n) := by
  have a : Price 0 axisZ := by
    intro i
    rw [axisZ, Pi.single_apply]
    split
    · exact Price.one
    · exact Price.zero
  have d := GradCalc.price_cross ((Price.mon (Bb-Vv)).smul a) (exactPrice_ksph_val n).price
  simpa only [swirl, β, primaryβ, add_zero] using d

theorem swirl_v (n) : swirl n ⬝ᵥ n.val = 0 := by
  rw [swirl, GradCalc.cross_dot, cross_self, dotProduct_zero]

theorem swirl_m (n) : swirl n 2 = 0 := by
  change β 0 * _ - β 1 * _ = 0
  simp [β, axisZ]

namespace Stroke

variable {j : Trio} {y : Bud} (h : Stroke j y)
include h

theorem response_size (n) :
    Price (-(c 44 : ℝ)) (response j y n) := by
  have d := (forecast_map.derivative Wallet.ball_self h.size).price
  rw [forecast_dif] at d
  have a := Trio.price_iff.mp h.price
  exact (((d n).mono (by zprice [])).sub (((a.2.1 n).smul
    (exactPrice_ksph_val n).price).mono (by zprice []))).sub ((a.2.2 n).mono (by zprice []))

theorem trajectory (arrival : Arrives) (n) :
    Price fineMark (changeAt n - (T • response j y n + swirl n)) := by
  have u := h.forecast_estimate n
  have a := Trio.price_iff.mp h.dip_estimate
  have v := (a.2.1 n).smul (exactPrice_ksph_val n).price
  rw [add_zero] at v
  have e := (u.sub v).sub (a.2.2 n)
  simp only [Pi.sub_apply, Pi.smul_apply, Trio.sub_second, Trio.sub_third,
    Trio.smul_second, Trio.smul_third, sub_smul, smul_assoc] at e
  have d := (arrival n).add (e.mono (by zprice []))
  rw [Pi.sub_apply, bearing] at d
  rw [changeAt, response, smul_sub, smul_sub]
  convert d using 1
  abel

end Stroke

variable [Stencil] [OarTheory]

theorem velocity (arrival : Arrives) :
    Price (Bb - 2 * Vv) changeAt ∧
    ∃ k : K, Price (-(c 85 : ℝ)) k ∧ ∀ n,
      Price fineMark (changeAt n ⬝ᵥ n.val - T * (Stencil.poly (n.val 2) + k)) ∧
      Price fineMark (changeAt n 2 - (changeAt n ⬝ᵥ n.val) * n.val 2) := by
  obtain ⟨y, a, k, allowed, ⟨py, -, pk, pj⟩, balance, packet, cut, result⟩ := OarTheory.hit
  have h : Stroke (oar a) y :=
    ⟨split _, oar_good _, pj, balance, allowed, py, packet, cut⟩
  refine ⟨fun n => ?_, k, pk.mono (by zprice []), fun n => ?_⟩
  · rw [← sub_add_cancel (changeAt n) (T • response (oar a) y n + swirl n)]
    exact ((h.trajectory arrival n).mono (by zprice [])).add
      (((price_T.smul (h.response_size n)).mono (by zprice [])).add
        ((swirl_size n).mono (by zprice [])))
  · rw [← (result n).1, ← smul_eq_mul T, ← smul_dotProduct]
    refine price_project (h.trajectory arrival n) (swirl_v n) (swirl_m n) ?_
    rw [smul_dotProduct, Pi.smul_apply, sub_eq_zero.mp (result n).2, smul_mul_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Micro.Now
