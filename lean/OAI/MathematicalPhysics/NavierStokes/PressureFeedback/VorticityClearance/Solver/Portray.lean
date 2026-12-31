module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Targets
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Sheet
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Comparing bids

Drift equations, their tangents, and how to get estimates back
from the nonlinear plot. Sell via the `Spigot` spill.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped Repinning.Fast FastCol FastMatrix Matrix Matrix.Norms.Elementwise

open Repinning

-- Common hypotheses.
wvariable Booking Accepted Hotel AeroLaw
variable [HarmonicTransfer.FarApart] [YardLaws] [Purses]
variable [Geo.SectorTheory] [Geo.CollarTheory]

variable {l : Stock} {x e : Pose}

omit [Act] [Motif] [AeroLaw] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem Row.reg (h : Row l x e) (σ) : RegularOn (x.η e σ) lodge.S :=
  (h.jointY σ).reg_change

section

abbrev Φ (i : Bool) (x : Pose) := x.drift (mood x i)

omit [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem mood_plot (s : Row l x e)
    (i σ) (p) (hp : p ∈ lodge.S) : Disc (fun z => mood (path x e z) i σ p) :=
  ((AeroLaw.plot s i).velocity σ p hp).sub (s.discOval σ hp)

section
wvariable Customs SkiffLaw

omit [Booking] [HarmonicTransfer.BufferedCylinder.Signal] [Accepted] [Hotel] [AeroLaw]
  [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] [Customs] in
theorem valid (hx : Playing l x) (σ) : (trip x σ).Valid := by
  simpa only [path_zero] using (SkiffLaw.plot ⟨hx, hx⟩ σ).valid (show ‖(0 : 𝓡)‖ < 1 by simp)

omit [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem comparison (hx : Playing l x) : Comparison l plain full x := by
  have p := AeroLaw.prices hx
  refine ⟨(hx.charge (by tfast) p.plain).mono (by tfast), Wage.zero.mono (by positivity),
    p.echoCost, ?_, ?_, ?_⟩
  · exact ((hx.charge le_rfl p.change).mono (by tfast)).congr
      fun σ p _ => (Matrix.mulVec_sub (x.R σ p) (mood x true σ p) (mood x false σ p)).symm
  · change Wage _ (exit x - 0) _
    rw [sub_zero]
    exact SkiffLaw.price hx
  · change Cash _ ((trip x 0).earned + echo x true - echo x false) _
    rw [add_sub_assoc]
    exact Cash.mono (Cash.add (Customs.earned dial (valid hx 0)) p.echoGain dial)
      (max_le (by tfast) le_rfl)

omit [YardLaws] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem analytic (s : Row l x e) :
    plain.Lines x e ∧ full.Lines x e := by
  have d (i σ p) (hp : p ∈ lodge.S) : Disc (fun z => Φ i (path x e z) σ p) :=
    (s.discR σ hp).mulVec (mood_plot s i σ p hp)
  exact ⟨⟨d false, fun _ _ _ => Disc.const _, (AeroLaw.plot s false).bill⟩,
    ⟨d true, SkiffLaw.exitPlot s,
      (Customs.earned_plot (SkiffLaw.plot s 0)).add (AeroLaw.plot s true).bill⟩⟩

end

variable {i : Bool} {σ : Pitch} {p : ST}

omit [AeroLaw] [Purses] in
theorem Φ_eq (hx : Playing l x) (i σ) (hp : p ∈ lodge.S) :
    Φ i x σ p = x.w σ p + x.R σ p *ᵥ discrepancy x i σ p := by
  rw [← hx.mismatch σ hp, ← Matrix.mulVec_add, add_comm,
    discrepancy, Pi.sub_apply, Function.comp_apply, sub_add_sub_cancel]; rfl

omit [Act] [Motif] [AeroLaw] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem response_inj (hx : Playing l x) (σ) (hp : p ∈ lodge.S) :
    Function.Injective (x.R σ p).mulVec :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (hx.nonsingular σ hp).isUnit)

omit [AeroLaw] [Purses] in
theorem track (hx : Playing l x) (i) :
    (∀ σ, EqOn (Φ i x σ) (x.w σ) lodge.S) ↔ Agreement x i := by
  constructor
  · intro eq σ p hp
    apply sub_eq_zero.mp
    apply response_inj hx σ hp
    rw [Matrix.mulVec_zero, ← add_eq_left (a := x.w σ p)]
    exact (Φ_eq hx i σ hp).symm.trans (eq σ hp)
  · intro eq σ p hp
    rw [Φ_eq hx i σ hp, discrepancy, Pi.sub_apply, eq σ hp, sub_self, Matrix.mulVec_zero, add_zero]

theorem plain_zero : plain.Zero :=
  ⟨(track (initial_play low) false).mpr AeroLaw.zero, fun _ _ _ => rfl⟩

theorem mood_zero (σ) (hp : p ∈ lodge.S) :
    mood initialPose false σ p = 0 := by
  apply response_inj (initial_play low) σ hp
  rw [Matrix.mulVec_zero]
  exact plain_zero.drift _ hp

omit [SeparatedParameters.Params] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm] [RP.BannerID]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Motif] [AeroLaw]
  [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
private theorem impulse {A : 𝓡 → AsymptoticMatrix3} {f : 𝓡 → AsymptoticVector3} {v}
    (h : Disc A) (hf : HasDerivAt f v 0) (zero : f 0 = 0) :
    HasDerivAt (fun z => A z *ᵥ f z) (A 0 *ᵥ v) 0 := by
  have : CompleteSpace AsymptoticMatrix3 := ModelVectorSpace.complete
  have c : Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) :=
    (h.differentiableAt (z := 0) (by simp)).continuousAt.mono_left nhdsWithin_le_nhds
  have m : Continuous (fun p : AsymptoticMatrix3 × AsymptoticVector3 => p.1 *ᵥ p.2) := by fun_prop
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  simpa [Function.comp_def, zero, Matrix.mulVec_smul]
    using (m.tendsto (A 0, v)).comp (c.prodMk_nhds hf)

/-- Velocity made minus velocity demanded at linear order
(light plus incidence minus stir). -/
def defect (x e : Pose) (i : Bool) : Film :=
  fun σ => light lodge.S (x.Y σ) (blownRub x e i σ) + greedy (x.Y σ) e.pack -
    stir (x.Y σ) (x.η e σ)

theorem Φ_chain (s : Row l x e)
    (eq : Agreement x i) (b : Start x)
    (σ) (hp : p ∈ lodge.S) :
    HasDerivAt (fun z => Φ i (path x e z) σ p)
      (e.w σ p + x.R σ p *ᵥ defect x e i σ (x.M σ p)) 0 := by
  have u : HasDerivAt (fun z => (path x e z).w σ p) (e.w σ p) 0 :=
    dc_affine (x.w σ p) _ _
  have d := impulse (s.discR σ hp)
    ((AeroLaw.variation s eq b).deriv σ p hp) (by
      rw [path_zero]; exact sub_eq_zero.mpr (eq σ hp))
  rw [path_zero] at d
  exact (u.add d).congr_of_eventuallyEq
    ((Motor.opU.isOpen.eventually_mem Motor.zeroU).mono fun _ hz =>
      Φ_eq (s.plays hz) i σ hp)

/-- Back-estimate: at the unperturbed plain solution,
one can read variation velocity from variation of drift target.
This still goes through plots on the unknown-price side providing
the direction was scaled down accordingly. -/
theorem mood_first (he : Playing l e) (σ) (hp : p ∈ lodge.S) {v : AsymptoticVector3}
    (hd : HasDerivAt (fun z => plain.drift (path initialPose e z) σ p)
      (initialPose.R σ p *ᵥ v) 0) :
    HasDerivAt (fun z => mood (path initialPose e z) false σ p) v 0 := by
  have hz := initial_play l
  have d := ((mood_plot ⟨hz, he⟩ false σ p hp).differentiableAt (z := 0) (by simp)).hasDerivAt
  have c := impulse ((Row.mk hz he).discR σ hp) d (by rw [path_zero, mood_zero _ hp])
  rw [path_zero] at c
  rw [response_inj hz σ hp (hd.unique c)]
  exact d

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal]
  [Base] [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Motif] [AeroLaw]
  [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
/-- The velocity back-estimate includes the priced vertical derivative. -/
private theorem back {h : Hour} {f : 𝓡 → Vec} {v} {C : ℝ}
    (reg : ∀ z, ‖z‖ < 1 → RegularOn (f z) lodge.S)
    (plot : ∀ p ∈ lodge.S, Disc (fun z => f z p))
    (first : ∀ p ∈ lodge.S, HasDerivAt (fun z => f z p) (v p) 0)
    (price : ∀ z, ‖z‖ < 1 → MovingDomain.LineExtensionBound (l.day h) (zed (f z)) C) :
    MovingDomain.LineExtensionBound (l.day h) (zed v) C := by
  refine (Sheet.deriv_loan' ?_ price).1.congr ?_
  · exact fun p hp => Disc.cds_univ space_open reg plot [(0, asymptoticUnitVec 2)] hp.1
  intro p hp
  have eq : EqOn v (Motor.change f) lodge.S :=
    fun p m => (first p m).deriv.symm
  rw [zed, dirDerivWithin_congr_open space_open hp.1 eq]
  exact (Motor.Pulse.joint plot ground reg).dirDerivWithin_change hp.1 _

/-- Pull a velocity back to a rate on the incumbent. -/
abbrev inlay := initialPose.drift

omit [HarmonicTransfer.Material.Farm] [RP.BannerID] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Motif] [AeroLaw]
  [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] in
theorem inlay_smul (a : 𝓡) (v : Film) :
    inlay (a • v) = a • inlay v := by
  funext σ p
  exact Matrix.mulVec_smul _ a (v σ p)

/-- Bootstrap through plots.

Given a velocity (plain tangent) with ordinary day prices, we want
to charge its rate in wages. Assume that **if** a multiple (small
enough for the lab) already pays, then that multiple fits a pose
direction actually realizing this variation velocity.

Through `Playing.charge`, for the vertical derivative we can then use
the back-estimate, with room to spare; for the vertical derivative of the
height component we need only the velocity price by solenoidality.
This allows decreasing the wage
until we reach ordinary prices. -/
theorem bootstrap {v : Film}
    (fresh : l.folio.Fresh v)
    (div : ∀ σ, EqOn (MovingDomain.divY (old σ) (v σ)) 0 lodge.S)
    (cheap : ∀ h σ, MovingDomain.LineExtensionBound (l.day h) (v σ) (pour / depthProfile h.t))
    (realize : ∀ a : 𝓡, ‖a‖ ≤ lab → Wage l (a • inlay v) (payWeight * lab) →
      ∃ e, Playing l e ∧ ∀ σ p, p ∈ lodge.S →
        HasDerivAt (fun z => plain.drift (path initialPose e z) σ p)
          (inlay (a • v) σ p) 0) :
    Wage l (inlay v) payWeight := by
  let Q (C : ℝ) := Wage l (inlay v) (C * rate 496)
  suffices step : ∀ C, 1 ≤ C → (l.Z ≤ C ∨ Q (C * rate 490)) → Q C by
    have atOne (n : ℕ) : Q (rate 490 ^ n) → Q 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        exact fun h => ih (step _ (one_le_pow₀ (by tfast)) (.inr h))
    obtain ⟨n, h⟩ := pow_unbounded_of_one_lt l.Z (show 1 < rate 490 by tfast)
    exact Wage.mono (atOne n (step _ (one_le_pow₀ (by tfast)) (.inl h.le))) (by tfast)

  intro C hc lest
  have hz := initial_play l
  obtain ⟨a, ha⟩ := NormSurj.exists_eq (K := 𝓡) (show 0 < lab / C by trop [hc])
  have b (h σ) : MovingDomain.LineExtensionBound (l.day h)
    ((a • v) σ) (‖a‖ * (pour / depthProfile h.t)) :=
    (LineExtensionBound.const _ _).smul (cheap h σ)

  have d0 : ∀ σ, EqOn (MovingDomain.divY (initialPose.G σ) ((a • v) σ)) 0 lodge.S := by
    rw [initial_G]
    intro σ p hp
    refine (MovingDomain.divY_const_smul (v σ) a).trans ?_
    rw [div σ hp, Pi.zero_apply, smul_zero]
  have sig : SignalCost l initialPose (a • v) (lab * pour) := by
    refine ⟨fresh.const_smul a, d0, fun h σ => (b h σ).mono (by trop [ha, hc]), ?_⟩
    rcases lest with high | low
    · exact fun h σ => (l.folio.cdZ (b h σ)).mono
        (show ‖a‖ * (pour / depthProfile h.t) * l.Z ≤ _ by trop [high, ha, hc])
    · obtain ⟨e, he, drift⟩ := realize a (by trop [ha, hc])
        ((Wage.smul low a).mono (by trop [ha, hc]))
      have cost (z) (hz' : ‖z‖ < 1) :=
        (AeroLaw.prices ((Row.mk hz he).holds z hz'.le)).plain
      exact fun h σ => back (fun z h => (l.folio.rules (cost z h).fresh).reg σ)
        (mood_plot ⟨hz, he⟩ false σ)
        (fun p hp => mood_first he σ hp (drift σ p hp))
        (fun z n => (cost z n).vertical h σ)

  have k : Wage l (inlay (a • v)) _ :=
    hz.charge (by tfast) sig
  have h := k.smul a⁻¹
  rw [inlay_smul, inv_smul_smul₀ (norm_pos_iff.mp (by trop [ha, hc])), norm_inv] at h
  exact h.mono (by trop [ha, hc])

end

/-!
## Portraying a tangent

Sell the plain linear lift by a call to the `Spigot` spill
service. Order in this argument:

* The spill grants a Delta.
* Propose the candidate pose direction, pulling back that Delta
  for the velocity contribution to the rate.
* For a multiple of the candidate that pays for the lab, recognize
  it as a lift of the corresponding demands. This identification
  uses Eulerian variation on the genuine reference, and the impulse
  dynamics.
* Bootstrap to get the required wage estimate itself.
-/

wvariable ReferenceMotion.Plate.OnScreen
variable [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame]

variable {w k : Film} {p : Pack}

abbrev advance (w : Film) : Film := fun σ m => F₀ σ m *ᵥ w σ m

/-- Forcing to pay for a rate demand. -/
def source (w : Film) : Film :=
  fun σ => MovingDomain.swirlDrive (old σ) (advance w σ)

omit [Act] [Motif] [AeroLaw] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
private theorem supplied (b : Wage l w askWeight) :
    l.folio.Fresh (source w) ∧
    (∀ σ, MovingDomain.Inside lodge.S lodge.K (source w σ)) ∧
    (∀ h σ, MovingDomain.LineExtensionBound (l.day h)
      (source w σ) (drip / depthProfile h.t ^ 2)) := by
  have u := Hotel.ready l.tall
  have f : Fresh RP.banner l.ledger F₀ := u.fresh.motion_frame l.record
  have c : Fresh RP.banner l.ledger
    (fun σ => MovingDomain.curlY (old σ) (MovingDomain.dot (old σ))) :=
    Fresh.motion_curl (f.mat_inv (fun σ => (u.move σ).vol))
    ((l.folio.rules u.fresh).cd (1, 0)) l.record
  refine ⟨?_, ?_, ?_⟩
  · change Fresh RP.banner l.ledger _
    unfold source MovingDomain.swirlDrive advance
    spool [f, b.fresh, c]
  · exact fun σ _ hp ne => u.vortex σ hp (fun eq => ne (by
      rw [source, MovingDomain.swirlDrive, eq, map_zero]))
  · intro h σ
    have cf := l.folio.issue (h := h) c σ (fun x => rate 355 / x)
      (Accepted.legacy.each σ).curl (by trop [])
    have bar := (Folio.carries (album_grows l) h).pull (album_quotes.bar h σ)
    exact (((b.day h σ).toPocket.mulVec (depth_pos _) bar).cross cf).mono (by trop [])

omit [Act] [Motif] [AeroLaw] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
theorem tap (bw : Wage l w askWeight) (bk : Wage l k askWeight)
    (bp : Fee RP.D p hitchWeight 1 1) :
    Tap l.Z (source w) (still (source k) start) p :=
  let ⟨a, b, c⟩ := supplied bw
  let ⟨u, v, y⟩ := supplied bk
  ⟨l.tall, a, b, fun σ => ofDay (fun h => c h σ),
    (l.folio.rules u).good _ first_mem,
    fun σ _ hx ne => (v σ ⟨first_mem, hx⟩ ne).2,
    fun σ _ hx => (y opening σ).bound (l.ok.day_mem ⟨first_mem, hx⟩), bp⟩

abbrev openingForm (k : Film) (π : Mint) (σ y) :=
  (F₀ σ (start, y))ᵀ *ᵥ source k σ (start, y) + vertical (π σ) y

/-- A pose direction matches a Delta spill on its rate and entry. -/
structure Portrait (l : Stock) (e : Pose) (w v : Film) : Prop where
  holds : Playing l e
  rate : e.w = w + inlay v
  delta (σ) : MovingDomain.Delta lodge.S lodge.K (old σ) (v σ) (greedy (old σ) e.pack) (source w σ)
  starts (σ) : MovingDomain.Starts lodge.S (old σ) (v σ) start (openingForm e.k e.π σ)

omit [Booking] [Act] [Motif] [AeroLaw] [HarmonicTransfer.FarApart] [YardLaws]
  [Purses] [Geo.SectorTheory] [Geo.CollarTheory] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
theorem initial_start : Start initialPose := by
  intro σ y hy
  rw [initial_Y]
  exact (Hotel.ready le_rfl).move σ |>.vol _ ⟨first_mem, hy⟩

omit [Act] [Motif] [AeroLaw] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
theorem initial_variation (h : Playing l e) (σ) :
    EqOn (Dynamics.lag (old σ) (initialPose.η e σ)) (e.r σ) lodge.S := by
  intro p hp
  have b := (Row.mk (initial_play l) h).variation σ hp
  rw [initial_R, initial_M] at b
  exact b

omit [Act] [Motif] [AeroLaw] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
theorem initial_stir (h : Playing l e) (σ) {p} (hp : p ∈ lodge.S) :
    (F₀ σ p)⁻¹ *ᵥ stir (old σ) (initialPose.η e σ) p = e.w σ p :=
  have u := (Hotel.ready l.tall).move σ
  (Dynamics.lag_dot u ((Row.mk (initial_play l) h).reg σ) hp).symm.trans
    ((MovingDomain.dot_congr ((initial_variation h σ).eventuallyEq_of_mem (u.nhds hp))).trans
      ((h.draw σ).rate hp))

namespace Portrait

variable {v : Film} (b : Portrait l e w v)
include b

omit [AeroLaw] [HarmCol] [HarmFrame] in
/-- Recognize the spill momentum as the variation momentum of
positions with this launch direction. -/
theorem generates (σ) :
    Generates lodge.S lodge.K (old σ) (v σ) (greedy (old σ) e.pack) (source w σ)
      (blownRub initialPose e false σ) := by
  have r := Hotel.ready l.tall
  have u := r.move σ
  have pos := (Row.mk (initial_play l) b.holds).reg σ
  have launch := b.holds.π.coin.reg σ
  have field := vertical_regular launch
  have src := rub_source u (r.vortex σ) pos launch
    ((b.holds.π.core σ).trans (yard_mono (by norm_num)))

  rw [blownRub, initial_Y]
  change Generates _ _ _ _ _ _ (rub _ _ (vertical (e.π σ)))
  refine Dynamics.match_from r.inlage r.outside star src.reg src.inside ?_ (b.delta σ)
    ((b.starts σ).congr (eqOn_refl ..) (eqOn_refl ..) ?_)
  · intro p hp
    have stir_eq : stir (old σ) (initialPose.η e σ) p = advance w σ p + v σ p := by
      rw [(inv_mulVec_eq_iff (u.det _ hp).isUnit).mp (initial_stir b.holds σ hp),
        advance, b.rate, Pi.add_apply, Pi.add_apply, Matrix.mulVec_add,
        inlay, Pose.drift, initial_R, mulVec_inv _ (u.det p hp).isUnit]
    rw [Dynamics.haul_rub (Accepted.owner.run σ).euler pos field hp,
      Pi.add_apply, MovingDomain.swirlDrive,
      stir_eq, map_add]
    rfl
  · intro y hy
    have e₀ : initialPose.η e σ (start, y) = advance e.k σ (start, y) := by
      exact (inv_mulVec_eq_iff (u.det _ hy).isUnit).mp
        ((initial_variation b.holds σ hy).trans ((b.holds.draw σ).entry _ hy.2))
    rw [MovingDomain.freeze, Dynamics.form_rub u hy, MovingDomain.swirlDrive, e₀]
    rfl

omit [HarmCol] [HarmFrame] in
theorem tangent : plain.Tangent 0 e (inlay v) 0 (emit (RP.fade (old 0) (v 0))) where
  drift σ p hp := by
    have d := Φ_chain ⟨initial_play l, b.holds⟩ AeroLaw.zero initial_start σ hp
    rw [defect, initial_Y, initial_M, id_eq, Pi.sub_apply, ← (b.generates σ).light hp,
        Matrix.mulVec_sub, initial_R, initial_stir b.holds σ hp, add_sub_cancel] at d
    rw [inlay, Pose.drift, initial_R]
    exact d
  entry _ _ _ := hasDerivAt_const ..
  earn := by
    have d := (AeroLaw.variation ⟨initial_play l, b.holds⟩ AeroLaw.zero initial_start).bill
    rw [initial_Y] at d
    rw [(b.generates 0).fade]
    exact d

end Portrait

/-- Candidate lift. -/
def candidate (w k v : Film) (π : Mint) (q : Pack) : Pose :=
  (w + inlay v, k, π, q)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [RP.BannerID] [Booking] [LaunchLabels.Address]
  [ReferenceMotion.Plate] [HarmonicTransfer.BufferedCylinder.Signal] [Base]
  [HarmonicTransfer.Return.Baseline] [Accepted] [Hotel] [Act] [Motif] [AeroLaw]
  [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
theorem smul_source (a : 𝓡) (w : Film) : source (a • w) = a • source w := by
  funext σ m
  rw [source, MovingDomain.swirlDrive, advance, Pi.smul_apply, Pi.smul_apply,
    Matrix.mulVec_smul, map_smul, LinearMap.smul_apply]
  rfl

section

variable {v : Film} {π : Mint} {q : Pack}
variable (hw : Wage l w askWeight) (hk : Wage l k askWeight)
  (b : Poured l.Z (source w) (still (source k) start) p v π q)
include b

local notation "h" => candidate w k v π q

omit [Booking] [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Hotel] [Act] [Motif]
  [AeroLaw] [HarmonicTransfer.FarApart] [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [HarmFrame] in
private theorem cast_role {a : 𝓡} (he : Playing l (a • h)) :
    Portrait l (a • h) (a • w) (a • v) where
  holds := he
  rate := by rw [inlay_smul, ← smul_add]; rfl
  delta σ := by
    change MovingDomain.Delta _ _ _ _ (greedy _ (a • q)) _
    rw [greedy_smul, smul_source]
    exact (b.change σ).1.smul a
  starts σ := by
    apply ((b.change σ).2.smul a).congr (eqOn_refl ..) (eqOn_refl ..)
    intro y _
    change openingForm (a • k) (a • π) σ y = a • openingForm k π σ y
    simp [openingForm, smul_source, Matrix.mulVec_smul, vertical, smul_smul]

include hw hk

omit [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Hotel] [Act] [Motif] [AeroLaw]
  [YardLaws] [Purses] [Geo.SectorTheory] [Geo.CollarTheory] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [HarmCol] [NearlyInternal.ColKernelTheory] [HarmFrame] in
private theorem billing {a : 𝓡} {C} (ha : ‖a‖ ≤ C)
    (cost : Wage l (a • inlay v) (payWeight * C)) :
    Holds l (a • h) C := by
  have weak : ‖a‖ * askWeight ≤ payWeight * C := by trop [ha]
  refine ⟨?_, ?_, ?_, (b.fee.smul a).mono (by trop [ha]) (by trop [ha]) (by trop [ha]),
    b.redeem.pin.smul a⟩
  · refine ⟨a • (w + inlay v), ?_, rfl⟩
    rw [smul_add]
    exact ((hw.smul a).mono weak).add cost
  · exact ⟨_, (hk.smul a).mono weak, rfl⟩
  · exact foil_firm.mono (foil_firm.smul b.note a) (by trop [ha])

omit [HarmFrame] in
theorem priced : Holds l h 1 := by
  rw [← one_smul 𝓡 h]
  refine billing hw hk b (by simp) ?_
  rw [one_smul, mul_one]
  refine bootstrap b.fresh (fun σ => (b.change σ).1.div) ?_ ?_
  · exact fun hour σ => l.folio.issue b.fresh σ (fun d => pour / d)
      (b.price σ) (by trop [])
  · intro a ha cost
    have role := cast_role b (billing hw hk b ha cost)
    exact ⟨_, role.holds, role.tangent.drift⟩

theorem played (a : 𝓡) (ha : ‖a‖ ≤ radius) :
    plain.Tangent 0 (a • h) (a • ((h).w - w)) (a • ((h).k - k))
      (a • (request (h).pack - p.bill)) := by
  have role := cast_role b ((portfolio_good l).mono
    ((portfolio_good l).smul (priced hw hk b) a) (by trop [ha]))
  have d := (b.change 0).1
  change plain.Tangent _ _ (a • (w + inlay v - w)) (a • (k - k)) (a • (request q - p.bill))
  rw [add_sub_cancel_left, sub_self, smul_zero, ← inlay_smul, b.redeem.request_eq,
    add_sub_cancel_right, ← bill_smul d.toCurrent]
  exact role.tangent

end

wvariable Customs SkiffLaw

theorem program [Spigot] (l : Stock) : Program l plain full where
  zero := plain_zero
  analytic _ _ hx hh := analytic ⟨hx, hh⟩
  compare _ := comparison
  sell w k p hw hk hp := by
    obtain ⟨_, _, _, b⟩ := Spigot.spill (tap hw hk hp)
    exact ⟨_, priced hw hk b, b.repin, played hw hk b⟩

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
