module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Program
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Folio
import OAI.Analysis.AsymptoticField.BoundsOnDiscs


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SmoothRepresentative
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

section
variable [Scale]

def vert : AsymptoticMatrix3 := Matrix.diagonal (asymptoticUnitVec 2)

lemma vert_mulVec (u : AsymptoticVector3) : vert *ᵥ u = u 2 • asymptoticUnitVec 2 := by
  ext i
  fin_cases i <;> simp [vert, Matrix.mulVec_diagonal, asymptoticUnitVec]

lemma vert_norm : ‖vert‖ = 1 := by rw [vert, Matrix.norm_diagonal, norm_asymptoticUnitVec]

lemma dirDerivWithin_left {f : Vec} {p} (hf : RegularAt f p) (A : AsymptoticMatrix3) (v : ST) :
    dirDerivWithin univ v (fun q => A *ᵥ f q) p = A *ᵥ dirDerivWithin univ v f p := by
  rw [(RegularAt.const _).cdr.dirDerivWithin_mulVec hf.cdr,
    dirDerivWithin_const, Matrix.zero_mulVec, zero_add]

end

section
wvariable Booking HarmonicTransfer.Return.Baseline

abbrev old := incumbent.Y
abbrev start := t1.launch
abbrev F₀ (σ : Pitch) := MovingDomain.frame (old σ)

/-- Displacement from rate and entry. -/
def accrue (w k : Film) : Film :=
  fun σ p => k σ (start, p.2) + intervalIntegral start p.1 (fun t => w σ (t, p.2))

namespace Pose
variable (x : Pose)

def r := accrue x.w x.k
def b : Film := fun σ p => vert *ᵥ x.r σ p
def m : Film := x.b - x.r
abbrev M (σ) := turn (x.m σ)
abbrev B (σ) := turn (x.b σ)
abbrev N (σ) := turn (undo (x.m σ))
def material (σ : Pitch) : Vec := fun p => (x.M σ p).2
def G : Film := fun σ => old σ ∘ x.B σ
def oval : Film := fun σ => MovingDomain.dot (old σ) ∘ x.B σ
def Y : Film := fun σ => x.G σ ∘ x.N σ

/-- Placement variation at fixed material label. -/
def η (e : Pose) : Film :=
  fun σ p => deriv (fun z => (path x e z).Y σ p) 0

end Pose

abbrev initialPose : Pose := 0

abbrev sparse := (rate 504)⁻¹
abbrev sparse' := carat (-0.019)

abbrev velocity (Y : Film) : Film := fun σ => MovingDomain.dot (Y σ)
abbrev jac (Y : Film) (σ) := MovingDomain.frame (Y σ)
abbrev jacdet (Y : Film) (σ p) := (jac Y σ p).det

/-- Charges for a pose on stage. -/
structure Tariff (l : Stock) (x : Pose) (C : ℝ) : Prop where
  r : Wage l x.r C
  w : Wage l x.w C
  m : Wage l x.m C
  b : Wage l x.b C
  dotM : Wage l (velocity x.m) C
  dotB : Wage l (velocity x.b) C

/-- Entry upgrades needed later for return geometry. -/
def Wet (x : Pose) : Prop :=
  ∀ σ y, y ∈ lodge.W →
    ‖x.m σ (start, y)‖ ≤ rate 494 / depthProfile start ∧
    ‖x.b σ (start, y)‖ ≤ rate 494 / depthProfile start ^ 4 ∧
    ‖zed (x.m σ) (start, y)‖ ≤ carat 0.737

/-- A plot (line of poses). -/
structure Row (l : Stock) (x e : Pose) : Prop where
  base : Playing l x
  direction : Playing l e

end

/-! ## Zero pose -/

section

variable [Scale] [Params] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall]

theorem initial_r : initialPose.r = 0 := by
  funext σ p
  change 0 + intervalIntegral start p.1 (fun _ => 0) = (0 : AsymptoticVector3)
  rw [intervalIntegral_const, smul_zero, add_zero]

theorem initial_B (σ) : initialPose.B σ = id := by
  funext p
  simp [Pose.B, turn, Pose.b, initial_r]

theorem initial_m : initialPose.m = 0 := by
  funext σ p
  simp [Pose.m, initial_r, Pose.b]

theorem initial_M (σ) : initialPose.M σ = id := by
  funext p
  simp [Pose.M, turn, initial_m]

variable [Playbill.FinalID] [CoupledStages.StageGeometry]

theorem initial_G : initialPose.G = old := by
  funext σ
  simp [Pose.G, initial_B]

theorem initial_Y : initialPose.Y = old := by
  have h : (0 : AsymptoticVector3) ∈ shell := ⟨by rw [norm_zero]; positivity, rfl⟩
  have g (p) : undo 0 p = 0 :=
    neg_zero (G := AsymptoticVector3) ▸
    (Classical.epsilon_spec
      (p := fun x : AsymptoticVector3 => x ∈ shell ∧ -(0 : AsymptoticVector3) = x)
      ⟨0, h, neg_zero⟩).2.symm
  funext σ p
  simp [Pose.Y, initial_G, Pose.N, initial_m, turn, g]

wvariable Booking

theorem ground : OpenRep lodge.S :=
  ((Booking.studio le_rfl).travel 0).op

theorem space_open : IsOpen lodge.S := ground.isOpen

end

/-!
## Accruing the displacement

The displacement prices propagate by integrating the rate;
the depth always charges at least as much for height on the way.
Freshness propagates too since we are on a fixed vertical rate
(we'll re-run this calculation at larger rates at the end).
-/

-- Common hypotheses.

wvariable Booking Accepted Hotel
variable [HarmonicTransfer.FarApart]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {l : Stock} {h : Hour} {A B : ℝ}

omit [Booking] [Hotel] [HarmonicTransfer.FarApart] in
theorem first_mem : start ∈ J := (Accepted.owner.run 0).start

def opening : Hour := ⟨start, first_mem⟩

omit [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Repinning.Base] [Accepted] [HarmonicTransfer.FarApart] in
theorem ord : J.OrdConnected := (Hotel.ready le_rfl).ord

omit [Booking] [HarmonicTransfer.FarApart] in
theorem star : MovingDomain.TimeStar lodge.S start := .prod ord first_mem _

/-- Displacement generated by a rate and an entry value.
A convenient bundle for pricing; used also for components/derivatives. -/
structure Draw (l : Stock) (f w k : ST → E) : Prop where
  filed : MovingDomain.HasLineExtensionBound l.lines f
  rate : EqOn (MovingDomain.dot f) w lodge.S
  entry : ∀ x ∈ lodge.W, f (start, x) = k (start, x)

namespace Draw
section
variable {f w k : ST → E} (u : Draw l f w k)
include u

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem reg : RegularOn f lodge.S := u.filed.reg l.ok.sheet

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem atPoint {p} (hp : p ∈ lodge.S) : RegularAt f p :=
  u.reg.regAt (space_open.mem_nhds hp)

/-- The day bound: use the derivative bound plus a value bound
(by integrating the derivative on the whole time interval). -/
private theorem price [IsUltrametricDist E] (cost : ℝ → ℝ)
    (hc : AntitoneOn cost (Ioi 0))
    (hw : ∀ h : Hour, MovingDomain.LineExtensionBound (l.day h) w (cost (depthProfile h.t)))
    (hk : MovingDomain.LineExtensionBound (l.day opening) k (cost (depthProfile start))) (h : Hour) :
    MovingDomain.LineExtensionBound (l.day h) f (cost (depthProfile h.t)) := by
  refine (u.filed.day _).day_of_dot l.ok h.time
    ((hw h).congr fun _ hp => u.rate hp.1) (fun p hp => ?_)
    (mul_le_of_le_one_left (hw h).nonneg
      (((Hotel.ready le_rfl).dial.span_small h.time.1).le.trans Ports.sharpMargin_lt_one.le))
  have inc (t) (ht : t ∈ uIcc start p.1) : cost (depthProfile t) ≤ cost (depthProfile h.t) := by
    refine hc (depth_pos _) (depth_pos _) ?_
    rw [← Booking.same h.time hp.2]
    rcases mem_uIcc.mp ht with ht' | ht'
    · exact Booking.anti ht'.2
    · exact (Booking.top _).trans (Booking.mount.ge.trans (Booking.anti ht'.2))
  rw [← sub_add_cancel (f p) (f (start, p.2))]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← MovingDomain.timeFTC space_open u.reg (star hp.1)]
    refine (norm_intervalIntegral_le ?_ (A := cost (depthProfile h.t)) ?_).trans
      (mul_le_of_le_one_left (hw h).nonneg ((Hotel.ready le_rfl).duration _ _ hp.1.1 first_mem))
    · exact (u.filed.cd l.ok.sheet _).ni.comp (by fun_prop) (fun _ ht => star hp.1 _ ht)
    · intro t ht
      rw [u.rate (star hp.1 t ht)]
      exact ((hw ⟨t, (star hp.1 t ht).1⟩).bound (l.ok.day_mem (star hp.1 t ht))).trans (inc t ht)
  · rw [u.entry _ hp.1.2]
    exact (hk.bound (l.ok.day_mem (star.base hp.1))).trans (inc _ left_mem_uIcc)

theorem fixed [IsUltrametricDist E] (hw : ∀ h, MovingDomain.LineExtensionBound (l.day h) w A)
    (hk : MovingDomain.LineExtensionBound (l.day opening) k A) (h : Hour) :
    MovingDomain.LineExtensionBound (l.day h) f A :=
  u.price (fun _ => A) (fun _ _ _ _ _ => le_rfl) hw hk h

end

variable {f w k : Vec} (u : Draw l f w k)
include u

omit [HarmonicTransfer.FarApart] in
theorem shift (hk : RegularOn k lodge.S) : Draw l (zed f) (zed w) (zed k) where
  filed := u.filed.cd l.ok.sheet _
  rate _ hp := ((u.atPoint hp).dirDerivWithin_comm _ _).trans
    (dirDerivWithin_congr_open space_open hp u.rate _)
  entry x hx := by
    have hm : (start, x) ∈ lodge.S := ⟨first_mem, hx⟩
    rw [zed, zed, ← (u.atPoint hm).dirDerivWithin_right,
      ← (hk.regAt (space_open.mem_nhds hm)).dirDerivWithin_right]
    exact dirDerivWithin_congr_open (Hotel.ready le_rfl).open_W.isOpen hx (fun y hy => u.entry y hy) _

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem height : Draw l (fun p => f p 2) (fun p => w p 2) (fun p => k p 2) where
  filed := (u.filed.loan.apply _).filed
  rate _ hp := ((u.atPoint hp).cdr.dirDerivWithin_apply _ _).trans (congrFun (u.rate hp) _)
  entry x hx := congrFun (u.entry x hx) _

theorem pocket (hw : ∀ h, Pocket (l.day h) (depthProfile h.t) w A)
    (hk : Pocket (l.day opening) (depthProfile start) k A) (h : Hour) :
    Pocket (l.day h) (depthProfile h.t) f A :=
  ⟨u.fixed (fun g => (hw g).full) hk.full h,
    u.height.price (fun e => A / e ^ 3) (fun a ha _ _ le => by
      have hp := hk.full.nonneg
      change 0 < a at ha
      dsimp only
      gcongr) (fun g => (hw g).height) hk.height h⟩

end Draw

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem Wage.reg {w : Film} (b : Wage l w A) (σ) : RegularOn (w σ) lodge.S :=
  (l.folio.rules b.fresh).reg σ

variable {w k : Film}

omit [HarmonicTransfer.FarApart] in
theorem accruing (hw : l.folio.Fresh w) (hk : l.folio.Fresh k) :
    l.folio.Fresh (accrue w k) :=
  (l.book.still (g := still k start) (fun _ _ => (l.folio.rules hk).good _ first_mem)).add
    (l.book.prim hw (fun _ _ => rfl) ord _ first_mem)

omit [HarmonicTransfer.FarApart] in
theorem draw (hw : l.folio.Fresh w) (hk : l.folio.Fresh k) (σ) :
    Draw l (accrue w k σ) (w σ) (k σ) where
  filed := (l.folio.rules (accruing hw hk)).filed σ
  rate p hp := by
    refine ((l.folio.rules (accruing hw hk)).reg σ |>.regAt
      (space_open.mem_nhds hp)).hasDerivAt_dot.unique ?_
    exact (MovingDomain.hasDerivAt_primitive space_open star
      ((l.folio.rules hw).reg σ).ni hp).const_add
      (k σ (start, p.2))
  entry _ _ := by simp [accrue]

theorem Wage.accrue (hw : Wage l w A) (hk : Wage l k A) :
    Wage l (accrue w k) A where
  nonneg := hw.nonneg
  fresh := accruing hw.fresh hk.fresh
  day h σ :=
    let b := draw (l := l) hw.fresh hk.fresh σ
    let p := b.pocket (fun g => (hw.day g σ).toPocket) (hk.day opening σ).toPocket h
    let z := b.shift (hk.reg σ)
    ⟨p, z.fixed (fun g => (hw.day g σ).shift) (hk.day opening σ).shift h,
      z.height.fixed (fun g => (hw.day g σ).vertical) (hk.day opening σ).vertical h⟩

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem Wage.sub (hw : Wage l w A) (hk : Wage l k A) : Wage l (w - k) A := by
  rw [sub_eq_add_neg]
  exact hw.add (by simpa using hk.smul (-1))

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
private theorem Wage.tip_fee (hw : Wage l w A) : Wage l (fun σ p => vert *ᵥ w σ p) A where
  nonneg := hw.nonneg
  fresh := by spool [hw.fresh]
  day h σ := by
    have b := hw.day h σ
    have e := LineExtensionBound.const (l.day h).sheet vert
    refine Allowance.of_shift ((e.mulVec b.full).mono ?_) ?_
      (fun _ hp => dirDerivWithin_left (dayAt b.full hp) vert _)
      ((e.mulVec b.shift).mono ?_) ?_
    · simp [vert_norm]
    · exact b.height.congr fun _ _ => by simp [vert_mulVec, asymptoticUnitVec]
    · simp [vert_norm]
    · exact b.vertical.congr fun _ _ => by simp [vert_mulVec, zed, asymptoticUnitVec]

variable {x e : Pose}

omit [HarmonicTransfer.FarApart] in
theorem Holds.draw (hx : Holds l x A) (σ) : Draw l (x.r σ) (x.w σ) (x.k σ) :=
  Solver.draw hx.w.fresh hx.k.fresh σ

omit [HarmonicTransfer.FarApart] in
theorem Holds.dotB_eq (hx : Holds l x A) (σ) {p} (hp : p ∈ lodge.S) :
    velocity x.b σ p = vert *ᵥ x.w σ p := by
  unfold velocity Pose.b MovingDomain.dot
  rw [dirDerivWithin_left ((hx.draw σ).atPoint hp), ← (hx.draw σ).rate hp]

theorem Holds.tariff (hx : Holds l x A) (le : payWeight * A ≤ B) :
    Tariff l x B := by
  have w := hx.w.mono le
  have r : Wage l x.r B := w.accrue (hx.k.mono le)
  have b : Wage l x.b B := r.tip_fee
  have cb : Wage l (velocity x.b) B := w.tip_fee.congr fun σ _ hp => hx.dotB_eq σ hp
  refine ⟨r, w, b.sub r, b, ?_, cb⟩
  exact (cb.sub (w.congr fun σ => (hx.draw σ).rate)).congr fun σ _ hp =>
    ((b.reg σ).regAt (space_open.mem_nhds hp)).cdr.dirDerivWithin_sub ((hx.draw σ).atPoint hp).cdr _

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Repinning.Base] [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] in
theorem album_grows (l : Stock) : albumLeaf.grows l.folio := by
  intro h
  change waxX * depthProfile h.t ^ 3 ≤ l.Z
  trop

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
theorem Folio.issue (m : Folio) {f : Reel PolarPhase.KP E} (hf : m.Fresh f)
    (σ) (cost : ℝ → ℝ) (ht : Hourly (f σ) (fun t => cost (depthProfile t)))
    (ha : 0 ≤ cost (depthProfile h.t)) :
    MovingDomain.LineExtensionBound (m.day h) (f σ) (cost (depthProfile h.t)) :=
  m.improve hf σ ha fun p hp => by
    rw [← Booking.same h.time hp.2]
    exact ht p.1 hp.1.1 p.2 hp.1.2

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
private theorem album_frame {Y : Film} (hy : albumLeaf.Fresh Y) (σ)
    (ht : ∀ i, Hourly (fun p => (jac Y σ p).col i) (fun t => rate 364 * lengthOf i t)) :
    MovingDomain.LineExtensionBound (albumLeaf.day h)
      (fun p => Geo.bar (depthProfile h.t) (jac Y σ p)) (rate 364) := by
  have dp := depth_pos h.t
  have col (i) : MovingDomain.LineExtensionBound (albumLeaf.day h) (fun p => (jac Y σ p).col i)
      (rate 364 * lengthOf i h.t) := by
    have r := albumLeaf.rules hy
    refine albumLeaf.issue (f := fun τ p => (jac Y τ p).col i) ?_ σ
      (fun a => rate 364 * (if i = 2 then a ^ 2 else a⁻¹)) (ht i) ?_
    · exact (r.cd (0, asymptoticUnitVec i)).congr fun τ _ hp =>
        MovingDomain.frame_col ((r.reg τ).regAt (space_open.mem_nhds hp)) i
    · split <;> positivity
  exact (bar_fee dp).mpr col

/-! ### Price list through the incumbent -/

namespace album_quotes

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
lemma fresh : albumLeaf.Fresh old := Booking.position

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [HarmonicTransfer.FarApart] in
lemma vel : albumLeaf.Fresh (velocity old) := (albumLeaf.rules fresh).cd _

section

omit [Hotel] [HarmonicTransfer.FarApart]

lemma pos (h σ) : MovingDomain.LineExtensionBound (albumLeaf.day h) (old σ) (rate 351) :=
  albumLeaf.issue fresh σ (fun _ => rate 351) (Accepted.legacy.each σ).pos (by positivity)

lemma speed (h σ) : MovingDomain.LineExtensionBound (albumLeaf.day h) (velocity old σ) (rate 351) :=
  albumLeaf.issue vel σ (fun _ => rate 351) (Accepted.legacy.each σ).vel (by positivity)

lemma bar (h σ) :
    MovingDomain.LineExtensionBound (albumLeaf.day h)
      (fun p => Geo.bar (depthProfile h.t) (jac old σ p)) (rate 364) :=
  album_frame fresh σ (Accepted.legacy.each σ).adj

lemma rate (h σ) :
    MovingDomain.LineExtensionBound (albumLeaf.day h)
      (fun p => Geo.bar (depthProfile h.t) (jac (velocity old) σ p)) (rate 364) :=
  album_frame vel σ (Accepted.legacy.each σ).adjVel

end

end album_quotes

theorem Holds.small (hx : Holds l x radius) : Tariff l x sparse' :=
  hx.tariff (by tfast)

namespace Playing

variable (hx : Playing l x)
include hx

lemma fee : Tariff l x sparse := hx.tariff (by tfast)

lemma across : Glide l x.m :=
  ⟨hx.fee.m.fresh, fun t σ => (hx.fee.m.day t σ).full.mono (by tfast),
    fun _ _ _ => by simp [Pose.m, Pose.b, vert_mulVec, asymptoticUnitVec]⟩

lemma up : Nudge albumLeaf l.folio x.b := by
  have hr := hx.fee
  refine ⟨album_grows l, hr.b.fresh, ?_⟩
  intro t σ
  refine cap_day (albumLeaf.pos t) (hr.b.day t σ).full (hr.b.day t σ).height (by tfast) ?_
  change waxX * depthProfile t.t ^ 3 * _ ≤ _
  trop

lemma onStage [YardLaws] (σ) : EqOn (x.Y σ ∘ x.M σ) (x.G σ) lodge.S :=
  fun _ hp => congrArg (x.G σ) ((hx.across.invOn σ).1 hp)

end Playing

/-! ## Lines -/

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Repinning.Base] [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] in
private lemma Nudge.disc_line {m n : Folio} {u v : Film} {w : 𝓡 → Vec}
    (hu : Nudge m n u) (hv : Nudge m n v) (σ)
    {p} (hp : p ∈ lodge.S)
    (e : ∀ z, w z p = u σ p + z • v σ p)
    {g : ST → E} (hg : MovingDomain.HasLineExtensionBound (m.day ⟨p.1, hp.1⟩) g) :
    Disc (fun z => g (turn (w z) p)) := by
  let h : Hour := ⟨p.1, hp.1⟩
  have start : turn (u σ) p ∈ (m.day h).dom := m.ok.day_mem (hu.maps σ hp)
  have go := (cap_lt (Real.exp_pos _) (m.tall h)).mpr (hv.small σ hp)
  have ray := hg.loan.space_fare (m.dayOK h) start go
  refine fun _ hr => (ray.congr (g := fun z => g (turn (w z) p)) ?_).bdisc.tate hr
  intro z _
  simp [turn, e, add_assoc]

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Repinning.Base] [Accepted] [HarmonicTransfer.FarApart] in
theorem initial_play [Repinning.Purses] (l) : Playing l initialPose :=
  (portfolio_good l).zero' (by positivity)

namespace Row

variable (s : Row l x e)
include s

omit [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Repinning.Base] [Accepted] [HarmonicTransfer.FarApart] in
lemma holds [Repinning.Purses] (z) (hz : ‖z‖ ≤ 1) :
    Playing l (path x e z) :=
  (portfolio_good l).add s.base ((portfolio_good l).mono
    ((portfolio_good l).smul s.direction z) (mul_le_of_le_one_left (by positivity) hz))

section

omit [HarmonicTransfer.FarApart]

lemma r (σ z) {p} (hp : p ∈ lodge.S) :
    (path x e z).r σ p = x.r σ p + z • e.r σ p := by
  have n {x : Pose} (h : Holds l x lab) :
      NearlyInternalOn (fun t => x.w σ (t, p.2)) (uIcc start p.1) :=
    (h.w.reg σ).ni.comp (by fun_prop) (fun _ ht => star hp _ ht)
  unfold Pose.r accrue
  change x.k σ (start, p.2) + z • e.k σ (start, p.2) +
    intervalIntegral _ _ (fun t => x.w σ (t, p.2) + z • e.w σ (t, p.2)) = _
  rw [intervalIntegral_add (n s.base) ((NearlyInternalOn.const z).smul (n s.direction)),
    intervalIntegral_smul (n s.direction), smul_add]
  abel

lemma b (σ z) : EqOn ((path x e z).b σ) (x.b σ + z • e.b σ) lodge.S := by
  intro p hp
  simp [Pose.b, s.r σ z hp, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma m (σ z) : EqOn ((path x e z).m σ) (x.m σ + z • e.m σ) lodge.S := by
  intro p hp
  simp [Pose.m, s.b σ z hp, s.r σ z hp, smul_sub]
  abel

end

lemma disc_B (σ)
    {p} (hp : p ∈ lodge.S) {g : ST → E}
    (hg : MovingDomain.HasLineExtensionBound (albumLeaf.day ⟨p.1, hp.1⟩) g) :
    Disc (fun z => g ((path x e z).B σ p)) :=
  s.base.up.disc_line s.direction.up σ hp
    (fun z => s.b σ z hp) hg

lemma disc_M (σ)
    {p} (hp : p ∈ lodge.S) {g : ST → E}
    (hg : MovingDomain.HasLineExtensionBound (l.day ⟨p.1, hp.1⟩) g) :
    Disc (fun z => g ((path x e z).M σ p)) :=
  s.base.across.nudge.disc_line s.direction.across.nudge σ hp
    (fun z => s.m σ z hp) hg

variable (σ : Pitch) {p : ST}

section

omit [HarmonicTransfer.FarApart]

lemma moves (hp : p ∈ lodge.S) (z) :
    (path x e z).material σ p = x.material σ p + z • e.m σ p :=
  (congrArg (p.2 + ·) (s.m σ z hp)).trans (add_assoc ..).symm

lemma material_deriv (hp : p ∈ lodge.S) :
    HasDerivAt (fun z => (path x e z).material σ p) (e.m σ p) 0 := by
  rw [funext (s.moves σ hp)]
  exact dc_affine ..

/-- Given variation at the moving label, subtract off frame times drift. -/
lemma fixed (hp : p ∈ lodge.S) (Y : Pose → Vec)
    (h : RegularAt (fun z : 𝓡 × ST => Y (path x e z.1) z.2) (0, x.M σ p))
    {v} (moving : HasDerivAt (fun z => Y (path x e z) ((path x e z).M σ p)) v 0) :
    HasDerivAt (fun z => Y (path x e z) (x.M σ p))
      (v - MovingDomain.frame (Y x) (x.M σ p) *ᵥ e.m σ p) 0 := by
  let w : ST := (0, e.m σ p)
  have visit z : (path x e z).M σ p = x.M σ p + z • w :=
    Prod.ext (by simp [Pose.M, turn, w]) (s.moves σ hp z)
  simp_rw [visit] at moving
  have d := hasDerivAt_dirDerivWithin_line h.diff (1, w)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_add, smul_eq_mul,
    mul_one] at d
  have ry : RegularAt (Y (path x e 0)) (x.M σ p) :=
    h.comp ((RegularAt.const _).prod .id)
  rw [moving.unique d, show ((1 : 𝓡), w) = (1, 0) + (0, w) by simp,
    dirDerivWithin_add_dir, ← h.dirDerivWithin_right]
  rw [show Y x = Y (path x e 0) by rw [path_zero]]
  rw [MovingDomain.frame_mulVec ry, add_sub_cancel_right]
  exact hasDerivAt_dirDerivWithin_left h.diff

end

end Row

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
