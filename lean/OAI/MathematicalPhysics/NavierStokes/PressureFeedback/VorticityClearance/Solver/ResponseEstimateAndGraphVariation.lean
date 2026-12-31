module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Material
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Press
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Near
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField AnalyticDisc
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open Geo (fb bar scale)
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

open Graph
open VorticityClearance renaming rate → ρ

/-! ## Response to a signal -/

namespace Graph

variable [Scale]

def flux (G u : Vec) (p : ST) := (MovingDomain.frame G p).adjugate *ᵥ u p

lemma unbarAdj (d : ℝ) (A : AsymptoticMatrix3) :
    A.adjugate = scale d * (bar d A).adjugate := by
  rw [Geo.bar, Matrix.adjugate_mul_distrib, ← mul_assoc, Matrix.mul_adjugate]
  simp

variable {G u : Vec} {p : ST}

lemma trace_flux (hg : RegularAt G p) (hd : (MovingDomain.frame G p).det ≠ 0) (hu : RegularAt u p) :
    (MovingDomain.frame (flux G u) p).trace =
      (MovingDomain.frame G p).det * MovingDomain.divY G u p := by
  rw [MovingDomain.frame, trace_jacobianWithin]
  have h := MovingDomain.piola_div hg.freeze hd hu.freeze
  exact h

lemma bottom_flux (A : AsymptoticMatrix3) (w : AsymptoticVector3) :
    ((1 - A * horiz) *ᵥ w) 2 = ((1 + vert * A).adjugate *ᵥ w) 2 := by
  have j : (1 - A * horiz) 2 = (1 + vert * A).adjugate 2 := by
    rw [adjugate_eq_cross, cross_apply]
    simp [vert, asymptoticUnitVec]
    funext i
    fin_cases i <;> simp [horiz]
  exact congrArg (· ⬝ᵥ w) j

end Graph

-- Common solver hypotheses.

wvariable Booking Hotel Accepted
variable [HarmonicTransfer.FarApart]
variable {l : Stock} {x e : Pose}

abbrev signal := ρ 504
abbrev gainSignal := carat (-0.05)
abbrev broad := ρ 812.25

/-- Strong bounds through costs of the response. -/
structure SignalCost (l : Stock) (x : Pose) (f : Film) (A : ℝ) : Prop where
  fresh : l.folio.Fresh f
  div (σ) : EqOn (MovingDomain.divY (x.G σ) (f σ)) 0 lodge.S
  day (h σ) : MovingDomain.LineExtensionBound (l.day h) (f σ) (A / depthProfile h.t)
  vertical (h σ) : MovingDomain.LineExtensionBound (l.day h)
    (zed (f σ)) (signal * depthProfile h.t ^ 2)

namespace Playing

variable (k : Playing l x)
include k

lemma transfer (f : Film) (σ) {p} (hp : p ∈ lodge.S) :
    x.drift f σ p 2 = flux (x.G σ) (f σ) p 2 := by
  change (x.R σ p *ᵥ f σ p) 2 = ((jac x.G σ p).adjugate *ᵥ f σ p) 2
  rw [k.jacG σ hp, Matrix.adjugate_mul_distrib, Pose.R, inv_of_det_one (k.detF σ hp),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact bottom_flux _ _

variable {f : Film} {A B C : ℝ}

section Day

variable {h : Hour} {σ : Pitch}

lemma height_day (w : SignalCost l x f B)
    (hw : MovingDomain.LineExtensionBound (l.day h) (x.drift f σ) C)
    (u : MovingDomain.LineExtensionBound (l.day h) (flux (x.G σ) (f σ)) A)
    (ac : A * waxX ≤ C) :
    MovingDomain.LineExtensionBound (l.day h) (fun q => zed (x.drift f σ) q 2) C := by
  have col (i) (hi : i ≠ 2) := ((l.folio.cdH u hi).mono ac).apply i
  refine ((col 0 (by decide)).add_same (col 1 (by decide))).neg.congr ?_
  intro q hq
  have e := dirDerivWithin_congr_open (l.openDay h) hq
    (fun _ hr => k.transfer f σ hr.1) (0, asymptoticUnitVec 2)
  rw [(dayAt hw hq).cdr.dirDerivWithin_apply, (dayAt u hq).cdr.dirDerivWithin_apply] at e
  dsimp only [zed]
  rw [e, eq_neg_iff_add_eq_zero, add_comm]
  have j := trace_flux (k.atG σ hq.1) (k.uprightG.pos σ hq.1).ne' (dayAt (w.day h σ) hq)
  rw [Matrix.trace_fin_three, w.div σ hq.1, Pi.zero_apply, mul_zero] at j
  simpa only [MovingDomain.frame_apply (dayAt u hq)] using j

omit k [HarmonicTransfer.Material.Farm] [RP.BannerID] [Booking]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate]
  [Repinning.Base] [Accepted] [HarmonicTransfer.FarApart] in
lemma drift_eq : (fun q => scale (depthProfile h.t) *ᵥ
    (x.T (depthProfile h.t) σ q *ᵥ f σ q)) = x.drift f σ := by
  funext q
  dsimp only [Pose.T, Pose.drift]
  rw [Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ (by simp), one_mul]

end Day

lemma charge (ha : gainSignal ≤ A) (w : SignalCost l x f A) :
    Wage l (x.drift f) (ρ 495 * A) := by
  refine ⟨by trop [ha], k.drift_fresh w.fresh, fun h σ => ?_⟩
  have u : Paid l h .height (f σ) (A / depthProfile h.t) :=
    Paid.of (w.day h σ) (rough_dir.mpr ((w.vertical h σ).mono (by trop [ha])))
  have s := Booking.one h.t
  let v : Vec := fun q => x.T (depthProfile h.t) σ q *ᵥ f σ q
  have a : Paid l h .height v _ := (k.T_paid σ h _).mulVec u
  have eq : (fun q => scale (depthProfile h.t) *ᵥ v q) = x.drift f σ := drift_eq
  have j : Pocket (l.day h) (depthProfile h.t) (x.drift f σ) (ρ 495 * A) := eq ▸
    (Pocket.scale_by s a.loan).mono (depth_pos _) (by trop [ha])
  refine ⟨j, ?_, ?_⟩
  · rw [← eq]
    exact ((Pocket.scale_by s (rough_dir.mp a.extra)).full.mono (by trop [ha])).congr
      fun _ hq => dirDerivWithin_left (dayAt a.loan hq) (scale (depthProfile h.t)) _
  · have b := (k.fb_paid σ h).loan
    refine k.height_day w j.full
      ((Pocket.scale_by s (b.adjugate.mulVec u.loan)).full.congr ?_) (by trop [ha])
    intro q _
    dsimp only [flux]
    rw [unbarAdj (depthProfile h.t), Matrix.mulVec_mulVec]; rfl

-- Broad estimate for the final lifting call; no special gain needed.
lemma broad_day (hz : l.Z ≤ ρ 812) (h σ)
    (u : MovingDomain.LineExtensionBound (l.day h) (f σ) A) :
    Allowance l h (x.drift f σ) (broad * A) := by
  have ha := u.nonneg
  have s := Booking.one h.t
  have j : Pocket (l.day h) (depthProfile h.t) (x.drift f σ) (depthProfile h.t * (ρ 365 * A)) :=
    drift_eq ▸ Pocket.scale_by s ((k.T_paid σ h .time).loan.mulVec u)
  have z : MovingDomain.LineExtensionBound (l.day h) (zed (x.drift f σ)) (broad * A) :=
    (l.folio.cdZ j.full).mono (by change _ * l.Z ≤ _; trop [hz, ha])
  exact ⟨j.mono (depth_pos _) (by trop [ha]), z.mono (by trop [ha]), z.apply 2⟩

lemma deliver (hz : l.Z ≤ ρ 812) (hf : l.folio.Fresh f) (ha : 0 ≤ A)
    (u : ∀ h σ, MovingDomain.LineExtensionBound (l.day h) (f σ) A) :
    Wage l (x.drift (fun σ => f σ ∘ x.M σ)) (broad * A) :=
  ⟨by positivity, k.drift_fresh (k.across.nudge.pull hf),
    fun h σ => k.broad_day hz h σ ((k.across.nudge.carries h σ).pull (u h σ))⟩

end Playing

/-! ## Variation along lines of poses -/

wvariable YardLaws
variable [Repinning.Purses]

open Motor (opU zeroU Joint)

abbrev aisle := {z : 𝓡 | ‖z‖ < 1}
abbrev cylinder := aisle ×ˢ lodge.S

namespace Row

variable (s : Row l x e) (σ : Pitch)
include s

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [YardLaws] in
lemma plays {z} (hz : z ∈ aisle) : Playing l (path x e z) :=
  s.holds z (le_of_lt hz)

omit s [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [YardLaws] [Repinning.Purses] in
lemma turn_joint {f : 𝓡 → Vec} {a b : Film}
    (e : ∀ z : 𝓡, EqOn (f z) (a σ + z • b σ) lodge.S)
    (fa : l.folio.Fresh a) (fb : l.folio.Fresh b) :
    RegularOn (fun p => turn (f p.1) p.2) cylinder := by
  have i : RegularOn (fun p => p.2) cylinder := RegularOn.id.snd
  have g := (((l.folio.rules fa).reg σ).comp i (fun _ h => h.2)).add
    (RegularOn.id.fst.smul (((l.folio.rules fb).reg σ).comp i (fun _ h => h.2)))
  exact i.fst.prod (i.snd.add (g.congr fun _ h => e _ h.2))

omit [YardLaws] in
lemma jointG : RegularOn (fun p => (path x e p.1).G σ p.2) cylinder :=
  (l.studio.travel σ).reg.comp
    (turn_joint σ (s.b σ) s.base.fee.b.fresh s.direction.fee.b.fresh)
    fun _ hp => (s.plays hp.1).up.maps σ hp.2

omit [YardLaws] [Repinning.Purses] in
lemma jointM : RegularOn (fun p => (path x e p.1).M σ p.2) cylinder :=
  turn_joint σ (s.m σ) s.base.fee.m.fresh s.direction.fee.m.fresh

/-- Joint regularity by descent through M. -/
lemma jointY : Joint lodge.S (fun z => (path x e z).Y σ) := by
  let f (z) := (path x e z).M σ
  let g (p : 𝓡 × ST) := (p.1, f p.1 p.2)
  have surj : cylinder ⊆ g '' cylinder := by
    rintro ⟨z, q⟩ ⟨hz, hq⟩
    obtain ⟨p, hp, w⟩ := (s.plays hz).surjM σ hq
    exact ⟨(z, p), ⟨hz, hp⟩, Prod.ext rfl w⟩
  have i : RegularOn (fun p => f p.1 p.2) cylinder := s.jointM σ
  have reg : RegularOn g cylinder := RegularOn.id.fst.prod i
  have o := opU.prod ground
  refine ⟨space_open, (reg.descend ?_ o ?_).mono surj⟩
  · exact (s.jointG σ).congr fun _ hp => (s.plays hp.1).onStage σ hp.2
  · exact fun _ hp => bijective_fderiv_fiber (p := f)
      (i.regAt (o.isOpen.mem_nhds hp)).diff
      (((s.plays hp.1).travelM σ).bijective_fderiv _ hp.2)

variable [Geo.SectorTheory] [Geo.CollarTheory]

lemma variation {p} (hp : p ∈ lodge.S) :
    x.R σ p *ᵥ x.η e σ (x.M σ p) = e.r σ p := by
  have j : x.η e σ (x.M σ p) + jac x.Y σ (x.M σ p) *ᵥ e.m σ p =
      x.F σ p *ᵥ e.b σ p := by
    have h : (0, x.M σ p) ∈ cylinder := ⟨zeroU, s.base.mapsM σ hp⟩
    rw [← eq_sub_iff_add_eq]
    refine (s.fixed σ hp (·.Y σ) ((s.jointY σ).at_joint h) ?_).deriv
    rw [Pose.F, F₀, MovingDomain.frame_mulVec (s.base.atF σ hp)]
    refine (hasDerivAt_dirDerivWithin_line (s.base.atF σ hp).diff _).congr_of_eventuallyEq ?_
    filter_upwards [opU.isOpen.mem_nhds zeroU] with z hz
    exact ((s.plays hz).onStage σ hp).trans (congrArg (old σ) (by
      simp [Pose.B, turn, s.b σ z hp, ← add_assoc]))
  simp only [e.m_eq, Pose.b, Matrix.neg_mulVec, Matrix.mulVec_neg, ← sub_eq_add_neg] at j
  exact s.base.response σ hp (sub_eq_iff_eq_add.mp j)

/-! ## Final tangent price -/

variable (h : Hour)

-- At M, the time derivative doesn't incur a temporal-window rate.
lemma paid : Paid l h .time (x.η e σ ∘ x.M σ) 1 :=
  have b : Paid l h .time (fun p => (scale (depthProfile h.t))⁻¹ *ᵥ e.r σ p)
    (sparse / depthProfile h.t) :=
    Paid.of_dot (scaled_displacement (s.direction.fee.r.day h σ))
      ((scaled_displacement (s.direction.dot_disp.day h σ)).congr
        fun _ hp => dirDerivWithin_left (s.direction.atDisp σ hp.1) _ _)
  (((s.base.Ti_paid σ h).mulVec b).mono (by trop [])).congr
    fun _ hp => s.base.recover σ h hp.1 (s.variation σ hp.1)

lemma value : MovingDomain.LineExtensionBound (l.day h) (x.η e σ) 1 :=
  s.base.throughM σ h (s.paid σ h).loan

omit s [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [YardLaws] [Repinning.Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma slope {f : Vec} {a} (u : MovingDomain.LineExtensionBound (l.day h) f a) :
    MovingDomain.LineExtensionBound (l.day h) (MovingDomain.frame f) (a * l.Z) :=
  frame_lineExtensionBound (l.dayOK h) u (by trop []) fun _ _ _ =>
    norm_cap_asymptoticUnitVec_le (H := waxX) (Z := l.Z) (by positivity) (by trop []) _

-- Differentiate at fixed material label, adding back the transport cost.
lemma dot_price : MovingDomain.LineExtensionBound (l.day h) (MovingDomain.dot (x.η e σ)) l.Z := by
  let w := s.value σ h
  let c := s.base.across.nudge.carries h σ
  refine s.base.throughM σ h
    ((((s.paid σ h).time.sub ((c.pull (slope h w)).mulVec
      (s.base.fee.dotM.day h σ).full)).mono (by trop [])).congr ?_)
  intro q hq
  have i : MovingDomain.dot (x.η e σ ∘ x.M σ) q =
      MovingDomain.dot (x.η e σ) (x.M σ q) + MovingDomain.frame (x.η e σ)
        (x.M σ q) *ᵥ velocity x.material σ q :=
    MovingDomain.dot_comp (Y := x.material σ) (dayAt w (c.maps hq)) (s.base.atM σ hq.1)
  rw [s.base.dotMaterial_eq σ hq.1] at i
  exact (sub_eq_iff_eq_add.mpr i).symm

lemma price (hz : l.Z ≤ ρ 812) (m : MovingDomain.Move lodge.S (x.Y σ)) :
    MovingDomain.LineExtensionBound (l.day h) (stir (x.Y σ) (x.η e σ)) broad := by
  have inv : MovingDomain.LineExtensionBound (l.day h)
    (fun p => (MovingDomain.frame (x.Y σ) p)⁻¹) ((ρ 351 * l.Z) ^ 2) :=
    (slope h (s.base.posY σ h)).inv_unit_det (fun _ hp => m.vol _ hp.1)
  exact ((s.dot_price σ h).sub (((slope h (s.base.speedY σ h)).matMul inv).mulVec
    (s.value σ h))).mono (by trop [hz])

/-! ## Analyticity -/

omit [YardLaws] [Repinning.Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma base_disc
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    {f : Pitch → ST → E} (u : albumLeaf.Fresh f) (σ) {p} (hp : p ∈ lodge.S) :
    Disc (fun z => f σ ((path x e z).B σ p)) :=
  s.disc_B σ hp (((albumLeaf.rules u).filed σ).day _)

variable {p : ST}

omit [YardLaws] [Repinning.Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma discG (hp : p ∈ lodge.S) : Disc (fun z => (path x e z).G σ p) :=
  s.base_disc album_quotes.fresh σ hp

omit [YardLaws] in
lemma discJac (hp : p ∈ lodge.S) : Disc (fun z => jac (path x e z).G σ p) :=
  Motor.Pulse.frame (fun _ hy => s.discG σ hy) space_open
    (fun _ hz => ((s.holds _ hz.le).travelG σ).reg) _ hp

omit [YardLaws] [Repinning.Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma discOval (hp : p ∈ lodge.S) : Disc (fun z => (path x e z).oval σ p) :=
  s.base_disc album_quotes.vel σ hp

omit [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma discR (hp : p ∈ lodge.S) : Disc (fun z => (path x e z).R σ p) := by
  have r : Disc (fun z => MovingDomain.frame ((path x e z).r σ) p) :=
    Motor.Pulse.frame (v := fun z => (path x e z).r σ)
      (fun _ hy => ((Disc.const _).add (Disc.id.smul (.const _))).congr
        (fun z _ => (s.r σ z hy).symm)) space_open
      (fun _ hz => (l.folio.rules (s.holds _ hz.le).fee.r.fresh).reg σ) p hp
  have f : albumLeaf.Fresh (fun τ y => (F₀ τ y)⁻¹) :=
    (Fresh.motion_frame album_quotes.fresh albumLeaf.recd).mat_inv
      fun τ => ((Hotel.ready l.tall).move τ).vol
  exact ((Disc.const 1).sub (r.matMul (.const horiz))).matMul (s.base_disc f σ hp)

end Row

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] [Booking]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Hotel] [LaunchLabels.Address] [ReferenceMotion.Plate] [Repinning.Base]
  [Accepted] [HarmonicTransfer.FarApart] [YardLaws] [Repinning.Purses] in
lemma initial_R (σ p) : initialPose.R σ p = (F₀ σ p)⁻¹ := by
  have a : MovingDomain.frame (initialPose.r σ) p = 0 := by
    rw [initial_r]
    exact MovingDomain.jacobianWithin_const (x := p.2) 0
  rw [Pose.R, Pose.U, jac, a, zero_mul, sub_zero, one_mul, Pose.F, initial_B]; rfl

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
