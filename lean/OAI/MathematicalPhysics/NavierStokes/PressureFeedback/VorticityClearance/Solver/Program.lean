module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Wage
public import OAI.Analysis.AsymptoticField.AnalyticBall.ImplicitFunction
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account.Clearing

/-!
# The clearance implicit program

We have two targets: plain and full. Here we collect the conditions
to check on them (including a unit linearized lift). `Program.solve`
and `Program.lift` give solution and tangent results for the full
problem. This separates proving estimates, identities and
plain liftability in our native film/clearance vocabulary
from lowering to an abstract `Press` in purse calculus.
-/

open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped Repinning.Fast FastCol Matrix Matrix.Norms.Elementwise

open Repinning

/-!
## Clearance solver purses

We work with unrestricted films. The salary purse on them
will be pulled back from a firm purse, payroll, on films
restricted to the workspace.
-/

section Wage

variable [Scale] [Params] [HarmonicTransfer.Material.Farm]
  [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall] [RP.BannerID]

/-- Film restricted to the workspace. -/
abbrev Strip := Pitch → lodge.S → AsymptoticVector3

def trim (f : Film) : Strip := fun σ p => f σ p

omit [RP.BannerID] in
theorem trim_onto : Function.Surjective trim := by
  classical
  intro x
  refine ⟨fun σ p => if hp : p ∈ lodge.S then x σ ⟨p, hp⟩ else 0, ?_⟩
  funext σ p
  exact dite_eq_left p.property

def payroll (l : Stock) : AnalyticGauge Strip :=
  (AnalyticGauge.pi fun _ => AnalyticGauge.pi fun _ => AnalyticGauge.std AsymptoticVector3).restrict
    fun x r => ∃ f, Wage l f r ∧ trim f = x

wvariable Booking
variable {l : Stock} {f : Film} {r : ℝ}

theorem wage (h : (payroll l).B (trim f) r) : Wage l f r :=
  let ⟨_, w, e⟩ := h
  w.congr fun σ p hp => congrFun (congrFun e.symm σ) ⟨p, hp⟩

theorem payroll_firm (l : Stock) : (payroll l).Firm := by
  apply (AnalyticGauge.firm_pi fun _ => AnalyticGauge.firm_pi
    fun _ => AnalyticGauge.firm_std AsymptoticVector3).seal
  · exact ⟨0, .zero, rfl⟩
  · exact fun ⟨_, w, e⟩ le => ⟨_, w.mono le, e⟩
  · rintro _ _ _ ⟨_, w, rfl⟩ ⟨_, v, rfl⟩
    exact ⟨_, w.add v, rfl⟩
  · rintro _ _ ⟨_, w, rfl⟩ a
    exact ⟨_, w.smul a, rfl⟩
  · rintro _ _ ⟨_, w, rfl⟩ σ p
    exact w.bound σ p.property
  · intro u x a A w lim cap
    obtain ⟨f, rfl⟩ := trim_onto x
    obtain ⟨b, upper⟩ := cap.bddAbove_range
    choose g v eq using w
    rw [← funext eq] at lim
    exact ⟨f, {
      nonneg := ge_of_tendsto' cap fun n => (v n).nonneg
      fresh := Fresh.of_approx (A := b) l.record.turn fun ε he =>
        let ⟨n, close⟩ := (lim ε he).exists
        let w := (v n).mono (upper (mem_range_self n))
        ⟨_, w.fresh, (fun σ _ hp =>
          (ofDay (a := fun _ => b) fun h => (w.day h σ).full) _ hp.1 _ hp.2),
          fun σ p hp => (norm_sub_rev ..).trans_le (close σ ⟨p, hp⟩)⟩
      day := fun h σ => .close (fun n => (v n).day h σ)
        (AnalyticGauge.uniform_of_lim fun _ he =>
          (lim _ he).mono fun _ close p hp => close σ ⟨p, hp.1⟩)
        cap
    }, rfl⟩

end Wage

section Coin

variable [Scale] [Params] [HarmonicTransfer.Material.Farm] [RP.BannerID]

/-- Launch purse, before rhythmic cut. -/
def foil : AnalyticGauge Mint :=
  (AnalyticGauge.pi fun _ => AnalyticGauge.pi fun _ => AnalyticGauge.std 𝓡).restrict Note

wvariable Booking

theorem foil_firm : foil.Firm := by
  have base : AnalyticGauge.Firm (X := Mint)
    (AnalyticGauge.pi fun _ => AnalyticGauge.pi fun _ => AnalyticGauge.std 𝓡) :=
    AnalyticGauge.firm_pi fun _ => AnalyticGauge.firm_pi fun _ => AnalyticGauge.firm_std 𝓡
  refine base.enhance (.pred ?_ ?_ ?_ ?_) (fun _ _ => Iff.rfl)
  · exact ⟨.const 0, fun _ => .zero⟩
  · exact fun _ _ h k => ⟨h.1.add k.1, fun σ => (h.2 σ).add (k.2 σ)⟩
  · exact fun _ h c => ⟨h.1.const_smul c, fun σ => (h.2 σ).smul (fun _ => c)⟩
  · intro u p _ _ hl h
    constructor
    · refine (Booking.width le_rfl).book.approx fun _ e => ?_
      obtain ⟨n, hn⟩ := (hl _ e).exists
      exact ⟨_, (h n).1, fun _ _ _ => (norm_sub_rev ..).trans_le (hn ..)⟩
    · exact fun σ => MovingDomain.inside_iff.mpr fun x _ hx => tendsto_nhds_unique_of_eventuallyEq
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (base.tends hl) σ) x)
        tendsto_const_nhds (.of_forall fun n => ((h n).2 σ).eq_zero trivial hx)

end Coin

section Station

variable [Scale] [Params] [HarmonicTransfer.Return.Baseline]

/-- Pack transactions with pin constraint built in. -/
def bookPack (d : Ports.Dial) (s p c : ℝ) : AnalyticGauge Pack :=
  let w := packPurse d s p c
  w.restrict fun x r => w.B x r ∧ Pin d x

variable [Purses] {d : Ports.Dial} {s p c : ℝ}

theorem bookPack_firm (hd : d.OK) (hs : 0 ≤ s) (hp : 0 ≤ p) (hc : 0 ≤ c) :
    (bookPack d s p c).Firm := by
  have f := Purses.totalPack hd hs hp hc
  refine f.enhance (.pred (P := Pin d) .zero (fun _ _ => Pin.add) (fun _ => Pin.smul) ?_)
    (fun _ _ => Iff.rfl)
  intro _ _ _ _ hl hu t hpin
  have ht := f.tends hl
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp ht.snd_nhds.fst_nhds t)
    (tendsto_pi_nhds.mp ht.fst_nhds t) (.of_forall fun n => hu n hpin)

end Station

/-! ## Targets and purses -/

variable [Scale] [Params]

section

/-- Clearance solver pose: two displacement data (rate and entry),
a launch correction, a station adjustment. -/
abbrev Pose := Film × Film × Mint × Pack

abbrev Pose.w (x : Pose) := x.1
abbrev Pose.k (x : Pose) := x.2.1
abbrev Pose.π (x : Pose) := x.2.2.1
abbrev Pose.pack (x : Pose) := x.2.2.2

def path (x e : Pose) (z : 𝓡) : Pose := x + z • e

theorem path_zero (x e) : path x e 0 = x := by simp [path]

theorem path_mul (x e : Pose) (z a : 𝓡) : path x e (z * a) = path x (a • e) z :=
  congrArg (x + ·) (mul_smul z a e)

/-- Displacement targets (rate and entry), emissions. -/
structure Bid where
  drift : Pose → Film
  entry : Pose → Film
  earn : Pose → Bill

variable [HarmonicTransfer.Material.Farm] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall]

/-- RHS space: rate, entry and station targets. -/
abbrev Task := Strip × Strip × Pack

/-- The part of Pose controlled by the budget. -/
abbrev Stub := Strip × Strip × Mint × Pack

def localize : Pose →ₗ[𝓡] Stub where
  toFun x := (trim x.w, trim x.k, x.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev radius := carat (-0.02)
abbrev lab := (rate 505)⁻¹
abbrev normal := rate 510
abbrev gain := carat (-0.04)
abbrev hitchWeight := Tier.P.repin
abbrev clipWeight := Tier.P.diagnose
abbrev raiseWeight := rate 490
abbrev payWeight := rate 497
abbrev askWeight := (rate 489)⁻¹

variable [RP.BannerID] [HarmonicTransfer.Return.Baseline]

/-- Solver budget on the localized pose space. In particular
displacements get a larger weight than the launch correction. -/
def wallet (l : Stock) : AnalyticGauge Stub :=
  let p := (payroll l).discount payWeight
  p.prod (p.prod ((foil.discount raiseWeight).prod
    (bookPack RP.D hitchWeight raiseWeight clipWeight)))

/-- Pulled back budget on the unrestricted workspace variables.
No need to fix extensions (it is enough to have a seminorm here). -/
def portfolio (l : Stock) : AnalyticGauge Pose := (wallet l).pull localize

/-- RHS budget; displacement errors must satisfy a finer price. -/
def agenda (l : Stock) : AnalyticGauge Task :=
  let p := (payroll l).discount askWeight
  p.prod (p.prod (packPurse RP.D hitchWeight 1 1))

def Holds (l : Stock) (x : Pose) (r : ℝ) : Prop :=
  (portfolio l).B x r

/-- Within our pose budget for geometric and analytic work. -/
abbrev Playing (l : Stock) (x : Pose) := Holds l x lab

namespace Bid

def value (f : Bid) (x : Pose) : Task :=
  (trim (f.drift x), trim (f.entry x), 0, f.earn x)

structure Lines (f : Bid) (x h : Pose) : Prop where
  drift (σ) : ∀ p ∈ lodge.S, Disc (fun t => f.drift (path x h t) σ p)
  entry (σ) : ∀ p ∈ lodge.S, Disc (fun t => f.entry (path x h t) σ p)
  earn : Bill.Plot (fun t => f.earn (path x h t))

/-- Consistency at zero: displacement targets vanish. -/
structure Zero (f : Bid) : Prop where
  drift (σ) : EqOn (f.drift 0 σ) 0 lodge.S
  entry (σ) : EqOn (f.entry 0 σ) 0 lodge.S

structure Tangent (f : Bid) (x h : Pose) (w k : Film) (b : Bill) : Prop where
  drift (σ) : ∀ p ∈ lodge.S, HasDerivAt (fun t => f.drift (path x h t) σ p) (w σ p) 0
  entry (σ) : ∀ p ∈ lodge.S, HasDerivAt (fun t => f.entry (path x h t) σ p) (k σ p) 0
  earn : AnalyticBall.HasSlope (fun t => f.earn (path x h t)) b

end Bid

/-- Plain prices and modulation gain. -/
structure Comparison (l : Stock) (f g : Bid) (x : Pose) : Prop where
  drift : Wage l (f.drift x) normal
  entry : Wage l (f.entry x) normal
  earn : Cash RP.D (f.earn x) normal
  driftGain : Wage l (g.drift x - f.drift x) gain
  entryGain : Wage l (g.entry x - f.entry x) gain
  earnGain : Cash RP.D (g.earn x - f.earn x) gain

/-- Hypotheses on targets; `sell` is lifting unit demands through
the plain linearization. Tangent identity is requested only along
small multiples of the pose direction because of possibly small
radius of analyticity. -/
structure Program (l : Stock) (f g : Bid) : Prop where
  zero : f.Zero
  analytic : ∀ x h, Playing l x → Playing l h → f.Lines x h ∧ g.Lines x h
  compare : ∀ x, Playing l x → Comparison l f g x
  sell : ∀ w k p, Wage l w askWeight → Wage l k askWeight →
    Fee RP.D p hitchWeight 1 1 →
    ∃ h : Pose, Holds l h 1 ∧ h.pack.r = p.r ∧
      ∀ a : 𝓡, ‖a‖ ≤ radius → f.Tangent 0 (a • h) (a • (h.w - w)) (a • (h.k - k))
        (a • (request h.pack - p.bill))

variable [Playbill.FinalID] [CoupledStages.StageGeometry] [Base]

/-- Absolute Pack for the pose. -/
abbrev total (x : Pose) := incumbent.x + x.pack

/-- Solved pose. Earnings of the plain at zero still to
be identified against incumbent. -/
structure Solved (l : Stock) (f g : Bid) (x : Pose) : Prop where
  small : Holds l x radius
  drift (σ) : EqOn (g.drift x σ) (x.w σ) lodge.S
  entry (σ) : EqOn (g.entry x σ) (x.k σ) lodge.S
  earn : request x.pack = g.earn x - f.earn 0
  pinned : (total x).Pinned

/-- Lifted tangent at x. Demands: rate w and supplement b. -/
structure Lifted (l : Stock) (g : Bid) (x : Pose) (w : Film) (b : Bill) (r : ℝ)
    (h : Pose) : Prop where
  small : Holds l h r
  tangent : g.Tangent x h (h.w - w) h.k (request h.pack - b)
  pinned : (total x + h.pack).Pinned

end

-- Common hypotheses for this part of the solve.

wvariable Booking HarmonicTransfer.Return.Baseline
variable [HarmonicTransfer.FarApart]

variable {l : Stock} {x y h : Pose} {f g : Bid} {r s : ℝ}

namespace Holds
variable (hx : Holds l x r)
include hx

omit [HarmonicTransfer.FarApart] in
theorem w : Wage l x.w (payWeight * r) := wage hx.1
omit [HarmonicTransfer.FarApart] in
theorem k : Wage l x.k (payWeight * r) := wage hx.2.1
section

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart]

theorem π : Note x.π (raiseWeight * r) := hx.2.2.1
theorem pack : Fee RP.D x.pack (hitchWeight * r) (raiseWeight * r) (clipWeight * r) := hx.2.2.2.1
theorem pin : Pin RP.D x.pack := hx.2.2.2.2

end

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
theorem cheap (hr : r ≤ lab) : Cheap RP.D x.pack :=
  hx.pack.mono
    ((mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans (by tfast))
    ((mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans (by tfast))
    ((mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le).trans (by tfast))

end Holds

wvariable Hotel

omit [Booking] [HarmonicTransfer.FarApart] in
theorem dial : RP.D.OK := (Hotel.ready low.tall).dial

variable [Purses]

section

omit [HarmonicTransfer.FarApart]

theorem wallet_firm (l : Stock) : (wallet l).Firm :=
  let w := (payroll_firm l).discount (C := payWeight) (by positivity)
  w.prod (w.prod ((foil_firm.discount (by positivity)).prod
    (bookPack_firm dial (by positivity) (by positivity) (by positivity))))

theorem agenda_firm (l : Stock) : (agenda l).Firm :=
  let w := (payroll_firm l).discount (C := askWeight) (by positivity)
  w.prod (w.prod (Purses.totalPack dial (by positivity) (by positivity) (by positivity)))

theorem portfolio_good (l : Stock) : (portfolio l).Good :=
  (wallet_firm l).toGood.pull localize fun ⟨w, k, a⟩ => by
    obtain ⟨w, rfl⟩ := trim_onto w
    obtain ⟨k, rfl⟩ := trim_onto k
    exact ⟨(w, k, a), rfl⟩

theorem Holds.mono (h : Holds l x r) (le : r ≤ s) : Holds l x s :=
  (portfolio_good l).mono h le

end

theorem Holds.raise (h : Holds l x radius) : Playing l x :=
  h.mono (by tfast)

/-! ## Packaging the program -/

omit [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [Booking] [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Purses] in
private theorem slope_trim {F : 𝓡 → Film} {w : Film} :
    AnalyticBall.HasSlope (fun z => trim (F z)) (trim w) ↔
      ∀ σ, ∀ p ∈ lodge.S, HasDerivAt (fun z => F z σ p) (w σ p) 0 :=
  AnalyticBall.hasSlope_pi.trans (forall_congr' fun _ => AnalyticBall.hasSlope_pi.trans
    ((forall_congr' fun _ => AnalyticBall.hasSlope_hasDerivAt).trans Subtype.forall))

omit [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry]
  [Booking] [HarmonicTransfer.Return.Baseline] [HarmonicTransfer.FarApart]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Purses] in
private theorem direction (f : Bid) (x h : Pose) (w k : Film) (t : Ports.Line) (b : Bill) :
    AnalyticGauge.Threads f.value x h (trim w, trim k, t, b) ↔ t = 0 ∧ f.Tangent x h w k b := by
  have z : AnalyticBall.HasSlope (fun _ => 0) t ↔ t = 0 :=
    ⟨fun d => d.unique (hasSlope_const _), fun e => e.symm ▸ hasSlope_const _⟩
  change AnalyticBall.HasSlope (fun z => f.value (path x h z)) _ ↔ _
  unfold Bid.value
  rw [AnalyticBall.hasSlope_prod, AnalyticBall.hasSlope_prod, AnalyticBall.hasSlope_prod,
    slope_trim, slope_trim, z]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨c, a, b, d⟩, fun ⟨c, a, b, d⟩ => ⟨a, b, c, d⟩⟩

variable [HarmCol]

/-- The linear left hand side. Request may be expensive. -/
def seek : Pose →ₗ[𝓡] Task where
  toFun x := (trim x.w, trim x.k, x.pack.r, request x.pack)
  map_add' x y :=
    let z := x + y
    congrArg (fun b => (trim z.w, trim z.k, z.pack.r, b)) (request_add x.pack y.pack)
  map_smul' a x :=
    let z := a • x
    congrArg (fun b => (trim z.w, trim z.k, z.pack.r, b)) (request_smul a x.pack)

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Purses] [HarmCol] in
private theorem onLines (hf : ∀ x h, Holds l x r → Holds l h r → f.Lines x h) :
    AnalyticGauge.OnLines (portfolio l) (agenda l) r f.value := fun x h hx hh =>
  have lines := hf x h hx hh
  ⟨fun σ p => lines.drift σ p.1 p.2,
   fun σ p => lines.entry σ p.1 p.2, fun _ => Disc.const 0, lines.earn⟩

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Purses] [HarmCol] in
/-- Pack an agenda ball. -/
theorem ask {w k : Film} {b : Bill} (hr : 0 ≤ r)
    (hw : Wage l w (askWeight * r)) (hk : Wage l k (askWeight * r)) (hb : Cash RP.D b r) :
    (agenda l).B (trim w, trim k, 0, b) r :=
  ⟨⟨w, hw, rfl⟩, ⟨k, hk, rfl⟩, PinFee.zero (mul_nonneg (by positivity) hr),
    Cash.mono hb (one_mul _).symm.le⟩

theorem Program.press [Sales] (p : Program l f g) :
    AnalyticGauge.Press (portfolio l) (agenda l) lab (rate 511) radius seek f.value g.value where
  left := portfolio_good l
  right := agenda_firm l
  pos := by positivity
  lt := by tfast
  nonneg := by positivity
  small := Motor.le_half (by positivity) (by tfast)
  graph_limit u x h :=
    have c : Continuous (fun z : Stub => (z.1, z.2.1, z.2.2.2.r, request z.2.2.2)) :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_snd.snd.snd.fst.prodMk
          (Sales.request_continuous.comp continuous_snd.snd.snd)))
    have lim : (wallet l).Lim (fun n => localize (u n)) (localize x) := h
    (c.tendsto _).comp ((wallet_firm l).tends lim)
  lines := onLines fun _ _ hx hh => (p.analytic _ _ hx hh).1
  perturbed := onLines fun _ _ hx hh => (p.analytic _ _ hx.raise hh.raise).2
  cost _ hx :=
    let c := p.compare _ hx
    ask (by positivity) (c.drift.mono (by tfast)) (c.entry.mono (by tfast))
      (Cash.mono c.earn (by tfast))
  close x hx := by
    have c := p.compare _ (Holds.raise hx)
    have hc : gain ≤ askWeight * (radius / 2) := by
      rw [← mul_div_assoc]
      exact Motor.le_half (by positivity) (by tfast)
    change (agenda l).B (trim (g.drift x) - trim (f.drift x),
      trim (g.entry x) - trim (f.entry x), (0 : _) - 0, _) _
    rw [sub_self]
    exact ask (by positivity) (c.driftGain.mono hc) (c.entryGain.mono hc)
      (Cash.mono c.earnGain (Motor.le_half (by positivity) (by tfast)))

  sell := by
    rintro ⟨w, k, q⟩ hw
    change (payroll l).B w (askWeight * 1) ∧ (payroll l).B k (askWeight * 1) ∧
      Fee RP.D q (hitchWeight * 1) (1 * 1) (1 * 1) at hw
    simp only [mul_one] at hw
    obtain ⟨⟨w, hw, rfl⟩, ⟨k, hk, rfl⟩, hq⟩ := hw
    obtain ⟨h, hh, ht, tan⟩ := p.sell w k q hw hk hq
    refine ⟨h, hh, fun a ha => ?_⟩
    rw [map_smul, ← smul_sub]
    have z : a • (h.pack.r - q.r) = 0 := by rw [ht, sub_self, smul_zero]
    exact (direction ..).mpr ⟨z, tan a ha⟩

/-! ## Repinning and conclusions -/

wvariable Accepted

omit [Purses] [HarmCol] [Booking] in
theorem Holds.total_cheap (hx : Playing l x) : Cheap RP.D (total x) :=
  Cheap.add Accepted.owner.resident.cheap (hx.cheap le_rfl) dial

variable [Profile]

omit [HarmCol] [LaunchLabels.Address] [ReferenceMotion.Plate] [Accepted] in
/-- Repin about q with a small Lipschitz constant; the same task
can also carry constant demands. -/
private theorem button (l : Stock) {q : Pack} (hq : Cheap RP.D q)
    (pin : q.Pinned) (v : Strip) (b : Bill) :
    ∃ t : Pose → Ports.Line, t 0 = 0 ∧
      (∀ x, x.pack.r = t x → (q + x.pack).Pinned) ∧
      (portfolio l).Halves (agenda l) radius (fun x => (v, 0, t x, b)) := by
  refine ⟨fun x => Base.repin (q + x.pack).clip - q.r, ?_, ?_, ?_⟩
  · change Base.repin (q + 0).clip - q.r = _
    rw [add_zero, pin, sub_self]
  · intro x hx
    change q.r + x.pack.r = _
    rw [hx, add_sub_cancel]

  have ok {x} (hx : Holds l x radius) : Cheap RP.D (q + x.pack) :=
    Cheap.add hq (hx.raise.cheap le_rfl) dial
  intro x y hx hy s hs h
  change (agenda l).B (v - v, (0 : Strip) - 0, (_ - q.r) - (_ - q.r), b - b) _
  rw [sub_sub_sub_cancel_right, sub_self, sub_self, sub_self]
  have z := (agenda_firm l).zero' (show 0 ≤ s / 2 by positivity)
  have price := Motor.Account.repin_price dial (ok hx) (ok hy) hs (Holds.pack h).bill.small
  exact ⟨z.1, z.2.1, price, z.2.2.bill⟩

/-- Perturb from plain to full targets. The solution includes
the station and feedback. -/
theorem Program.solve [Sales] (p : Program l f g) : ∃ x, Solved l f g x := by
  obtain ⟨t, t0, pin, lip⟩ :=
    button l Accepted.owner.resident.cheap Accepted.owner.resident.pinned 0 0
  obtain ⟨x, hx, e⟩ := (p.press.lift lip).1
    (by rw [t0]; exact (agenda_firm l).zero' (by positivity))
  refine ⟨x, hx, ?_, ?_, ?_, pin x ?_⟩
  · intro σ y hy
    have h : x.w σ y = (g.drift x σ y - f.drift 0 σ y) + 0 :=
      congrArg (·.1 σ ⟨y, hy⟩) e
    rw [h, p.zero.drift σ hy, Pi.zero_apply, sub_zero, add_zero]
  · intro σ y hy
    have h : x.k σ y = (g.entry x σ y - f.entry 0 σ y) + 0 :=
      congrArg (·.2.1 σ ⟨y, hy⟩) e
    rw [h, p.zero.entry σ hy, Pi.zero_apply, sub_zero, add_zero]
  · rw [← add_zero (g.earn x - _)]
    exact congrArg (·.2.2.2) e
  · have h : x.pack.r = 0 - 0 + t x := congrArg (·.2.2.1) e
    rwa [sub_self, zero_add] at h

/-- Lift through the tangent at a small pinned point;
the step taken in this direction remains pinned. -/
theorem Program.lift [Sales] (p : Program l f g) {w : Film} {b : Bill}
    (hx : Holds l x radius) (hp : (total x).Pinned)
    (hs : 0 ≤ s) (hle : s ≤ radius)
    (hw : Wage l w (askWeight * s)) (hb : Cash RP.D b s) :
    ∃ h, Lifted l g x w b s h := by
  obtain ⟨t, t0, pin, lip⟩ := button l hx.raise.total_cheap hp (trim w) b
  obtain ⟨h, hh, e⟩ := (p.press.lift lip).2 hx hs hle
    (by rw [t0]; exact ask hs hw (Wage.zero.mono (by positivity)) hb)
  change AnalyticGauge.Threads _ _ _ (trim (h.w - w), trim h.k - 0, h.pack.r - t h,
    request h.pack - b) at e
  rw [sub_zero] at e
  obtain ⟨ep, tan⟩ := (direction ..).mp e
  exact ⟨h, hh, tan, pin h (sub_eq_zero.mp ep)⟩

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
