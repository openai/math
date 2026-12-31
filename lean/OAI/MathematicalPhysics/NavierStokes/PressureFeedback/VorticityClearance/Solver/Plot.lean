module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Prices
public import OAI.Analysis.AsymptoticField.MovingDomain.MovingKernelEstimatesOnLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix


open OAI.Analysis.AsymptoticField AnalyticDisc
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VorticityClearance.Solver

open Aero

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Repinning Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

-- Common hypotheses of Aero, including geometry, incumbent, launch services.

wvariable Hotel Booking

/-! ## The fixed-time room -/
open Motor (Joint slice opU zeroU)

local notation "U" => aisle

-- Use the line parameter as the new time and keep the actual time
-- fixed. Thus we can use all our space-time results on this slice.
abbrev strip := U ×ˢ lodge.W
abbrev stripCore := U ×ˢ lodge.core

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Hotel] [Booking] in
lemma reg_still {t} (ht : t ∈ J) {Y : 𝓡 → Vec} (r : Joint lodge.S Y) :
    RegularOn (slice Y t) strip := by
  simpa only [Motor.area, MovingDomain.fibre_prod_of_mem ht] using r.reg_slice t

omit [Booking] in
lemma strip_inlage : MovingDomain.Inlage U strip stripCore :=
  Inlage.prod opU (Hotel.ready le_rfl).open_W (Hotel.ready le_rfl).inset

omit [Booking] in
lemma chart_still {t} (ht : t ∈ J) {Y : 𝓡 → Vec}
    (r : Joint lodge.S Y)
    (c : ∀ z ∈ U, Chart J lodge.S lodge.K (Y z)) :
    Chart U strip stripCore (slice Y t) where
  inlage := strip_inlage
  op := strip_inlage.op
  reg := reg_still ht r
  inj _ _ ha _ hb := (c _ ha.1).inj t ⟨ht, ha.2⟩ ⟨ht, hb.2⟩
  det p hp := (c _ hp.1).det (t, p.2) ⟨ht, hp.2⟩
  pos p hp := (c _ hp.1).pos (t, p.2) ⟨ht, hp.2⟩

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline] [Hotel] in
lemma curlSource_still {t} (ht : t ∈ J) {Y : 𝓡 → Vec}
    (r : RegularOn (fun p => Y p.1 p.2) cylinder)
    (s : ∀ z ∈ U, CurlSource lodge.S lodge.K (Y z)) :
    CurlSource strip stripCore (slice Y t) :=
  ⟨reg_still ht ⟨space_open, r⟩, fun p hp nz =>
    ⟨hp.1, ((s p.1 hp.1).inside (p := (t, p.2)) ⟨ht, hp.2⟩ nz).2⟩⟩

omit [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Hotel] [Booking] in
lemma wind_still {t} (ht : t ∈ J) (Y a : 𝓡 → Vec) {z} (hz : z ∈ U) (y : AsymptoticVector3) :
    wind strip (slice Y t) (slice a t) (z, y) =
      wind lodge.S (Y z) (a z) (t, y) := by
  dsimp only [wind, MovingDomain.emitOp, NearlyInternal.cSpatial,
    MovingDomain.freeze, MovingDomain.denPush2]
  rw [MovingDomain.fibre_prod_of_mem hz, MovingDomain.fibre_prod_of_mem ht]
  rfl

/-! ## Analyticity through emissions

A straight line of trials within budget. We have a bounded density
analytic through this plot: `disc_density`. The close-pair estimate
here is the stage gap identity (valuation of distances unaffected).
For exterior emissions we only need small movement compared to exterior
separation.
-/

wvariable Accepted GridOK Motif ReferenceMotion.Plate.OnScreen YardLaws HarmonicTransfer.FarApart
variable [Geo.SectorTheory] [Geo.CollarTheory] [Purses]

omit [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [RP.BannerID] [Hotel] [Booking] [ReferenceMotion.Plate] [Base] [Accepted] [Encore]
  [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
lemma launch_along (x e) (i σ z) (p : ST) :
    launch (path x e z) i σ p = launch x i σ p + z * e.δ i σ p.2 := by
  rw [launch, Pose.along]
  rfl

omit [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Base]
  [Accepted] [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
lemma Playing.regular_delta {l e} (h : Playing l e) (i σ) : Regular (e.δ i σ) := by
  cases i
  · exact h.extra.reg σ
  · exact (h.sealed σ).reg

omit [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
lemma Playing.density_bound {l x} (h : Playing l x) (i σ) :
    ∀ p ∈ lodge.S, ‖density x i σ p‖ ≤ rate 500 :=
  fun p hp => ((h.density_price ⟨p.1, hp.1⟩ σ i).loan.bound (l.ok.day_mem hp)).trans (by trop [])

namespace Row

variable {l : Stock} {x e : Pose} (w : Row l x e)
include w

omit [Hotel] [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
lemma launch_regular (i σ) : Regular (fun p : 𝓡 × ST => launch (path x e p.1) i σ p.2) := by
  simp only [launch_along]
  exact ((w.base.launch_regular i σ).comp RegularOn.id.snd (mapsTo_univ _ _)).add
    (RegularOn.id.fst.mul
      ((w.direction.regular_delta i σ).comp RegularOn.id.snd.snd (mapsTo_univ _ _)))

omit [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
lemma script_reg (i σ) : RegularOn (fun p => script (path x e p.1) i σ p.2) cylinder :=
  (w.launch_regular i σ).comp (RegularOn.id.fst.prod (w.jointM σ)) (mapsTo_univ _ _)

omit [Geo.SectorTheory] [Geo.CollarTheory] in
lemma disc_script (i σ) {p} (hp : p ∈ lodge.S) :
    Disc (fun z => script (path x e z) i σ p) := by
  have d {y} (h : Playing l y) : Disc (fun z => launch y i σ ((path x e z).M σ p)) :=
    w.disc_M σ hp (h.μ_day i _ σ).filed
  have a := d w.base
  have b := d (w.holds 1 (by simp))
  refine (a.add (Disc.id.mul (b.sub a))).congr fun z _ => ?_
  simp [script, launch_along]

lemma disc_density (i σ) {p} (hp : p ∈ lodge.S) :
    Disc (fun z => density (path x e z) i σ p) := by
  let a z := script (path x e z) i σ
  have m := space_open.mem_nhds hp
  have r z (hz : ‖z‖ < 1) : RegularAt (a z) p :=
    ((w.plays hz).script_reg i σ).regAt m
  have d j : Disc (fun z => dirDerivWithin univ (0, asymptoticUnitVec j) (a z) p) :=
    Disc.cd (f := a) (mem_of_superset m fun _ h => w.disc_script i σ h) r _
  have b : Disc (fun z => ![dirDerivWithin univ (0, asymptoticUnitVec 1)
    (a z) p, -dirDerivWithin univ (0, asymptoticUnitVec 0) (a z) p, 0]) := by
    refine Disc.pi fun i => ?_
    fin_cases i
    · exact d 1
    · exact (d 0).neg
    · exact Disc.const 0
  exact (w.discJac σ hp).mulVec (b.congr fun z hz => (beta_eq (r z hz)).symm)

lemma disc_speed [NearlyInternal.ColKernelTheory] (i σ) {p} (hp : p ∈ lodge.S) :
    Disc (fun z => speed (path x e z) i σ p) := by
  let Y z := (path x e z).G σ
  let G := slice Y p.1
  let a z := axialForm (script (path x e z) i σ)
  have c : Chart U strip stripCore G :=
    chart_still hp.1 ⟨space_open, w.jointG σ⟩ (fun _ hz => ((w.plays hz).change σ).stage)
  have s : CurlSource strip stripCore (slice a p.1) :=
    curlSource_still hp.1 ((w.script_reg i σ).smul (.const _))
      (fun _ hz => (w.plays hz).script_curlSource i σ)
  have obs : RegularOn (fun z => G (z, p.2)) {z | ‖z‖ < 1} :=
    c.reg.comp (RegularOn.id.prod (.const _)) fun _ hz => ⟨hz, hp.2⟩
  have src := c.curlDensity_source s
  have o := (w.plays zeroU).lens
  have det (y) (hy : y ∈ lodge.W) : 1 ≤ ‖(MovingDomain.frame G (0, y)).det‖ :=
    (o.studio.vol σ (p.1, y) ⟨hp.1, hy⟩).ge
  suffices BDisc (fun z => wind strip G (slice a p.1) (z, G (z, p.2))) (rate 500 * 1) from
    this.disc.congr fun _ hz => wind_still hp.1 Y a hz _
  refine MovingDomain.door_cBs.cargo.bdisc_emit c.toTravel (c.inlage.lading src.reg src.inside)
    obs det (by positivity) zero_le_one ?_ ?_
  · exact fun y hy => (w.disc_density i σ (p := (p.1, y)) ⟨hp.1, hy⟩).bdisc
      fun _ hz => (w.plays hz).density_bound i σ _ ⟨hp.1, hy⟩
  · intro y hy _
    constructor
    · refine ((w.discG σ hp).sub (w.discG σ (p := (p.1, y)) ⟨hp.1, hy⟩)).bdisc fun _ hz => ?_
      exact (((w.plays hz).lens.gap σ hp.1 hp.2 hy).trans
        (o.gap σ hp.1 hp.2 hy).symm).le
    · rw [pow_one, ← dist_eq_norm]
      apply (IsUltrametricDist.dist_triangle_max _ 0 _).trans
      rw [dist_zero_right, dist_zero_left]
      exact max_le (o.studio.bound σ p hp) (o.studio.bound σ (p.1, y) ⟨hp.1, hy⟩)

variable [Exposures]

lemma peered (i) :
    Peered (fun z t => HarmonicTransfer.BufferedCylinder.Signal.shutter t • breezeSelf
      (path x e z) i 0 t) := by
  have ready := Hotel.ready le_rfl
  have stage : Peered (fun z =>
      expose .bs lodge.S ((path x e z).G 0)
        (density (path x e z) i 0) HarmonicTransfer.BufferedCylinder.Signal.shutter) := by
    refine Exposures.peered ready.inlage
      (fun z h => (w.plays h).travelG 0)
      (fun z h => (w.plays h).source i 0) (fun _ h _ => (w.plays h).safeG 0)
      (fun _ => w.discG 0)
      (fun _ h => w.disc_density i 0 h) ?_ .bs _
    intro z hz p hp _
    have shift y (h : Playing l y) : dist (y.G 0 p) (old 0 p) ≤ pad := by
      let k : Hour := ⟨p.1, hp.1⟩
      rw [dist_eq_norm]
      exact (((h.up.offset k 0).diff (album_quotes.pos k 0)).bound
        (l.ok.day_mem hp)).trans (by tfast)
    rw [← dist_eq_norm]
    refine (IsUltrametricDist.dist_triangle_max _ (old 0 p) _).trans
      (max_le (shift _ (w.plays hz)) ?_)
    rw [dist_comm]; exact shift _ (w.plays zeroU)
  refine stage.congr fun z h => ?_
  rw [(w.plays h).stage_beam]
  exact Same.refl _

lemma plot [Sales] [NearlyInternal.ColKernelTheory] [Breeze] (i) : AeroPlot x e i where
  velocity σ p hp := by
    have b := Breeze.disc w σ p hp
    refine ((w.disc_speed i σ hp).add b).congr fun z h => ?_
    rw [(w.plays h).aero_eq]
  bill := Sales.plot (w.peered i)

end Row

/-! ## Variation

Now fix a physical time t. Use material label charts along a disc line,
with t fixed. This computes the derivative of the emission at a fixed
observation point and the variation of the velocity discrepancy at stage
points (where the material label moves).
-/

omit [SeparatedParameters.Params] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Hotel] [Booking]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Encore] [Act]
  [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
private lemma momentum_slice (Y a : 𝓡 → Vec) (t z : 𝓡) (y : AsymptoticVector3) :
    momentum (slice Y t) (slice a t) (z, y) =
      MovingDomain.dot (slice Y t) (z, y) ⨯₃ MovingDomain.curlY (Y z)
        (MovingDomain.worldForm (Y z) (a z)) (t, y)
      + ((MovingDomain.frame (Y z) (t, y))⁻¹)ᵀ *ᵥ MovingDomain.dot (slice a t) (z, y) := rfl

omit [SeparatedParameters.Params] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [HarmonicTransfer.Material.Farm]
  [HarmonicTransfer.BufferedCylinder.Signal] [HarmonicTransfer.Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID] [Hotel] [Booking]
  [LaunchLabels.Address] [ReferenceMotion.Plate] [Base] [Accepted] [Encore] [Act]
  [GridOK] [Motif] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [YardLaws] [HarmonicTransfer.FarApart] [Geo.SectorTheory] [Geo.CollarTheory] [Purses] in
/-- At a genuine solution, when the discrepancy vanishes, we can take
its variation at a fixed physical point instead of following the stage
point. Here `m` is a moving label, `V` a reference speed in labels, `f`
a field in physical coordinates. -/
private lemma mismatch_deriv {S : Set ST} {Y f V : Vec}
    {m : 𝓡 → AsymptoticVector3} {p : ST}
    (hm : DifferentiableAt 𝓡 m p.1) (start : m p.1 = p.2)
    (g : MovingDomain.Travel S Y) (hp : p ∈ S)
    (rf : RegularAt f (MovingDomain.along Y p)) (rv : RegularAt V p)
    (agree : ∀ y : AsymptoticVector3, (p.1, y) ∈ S → f (MovingDomain.along Y (p.1, y)) = V (p.1, y)) :
    HasDerivAt (fun z => f (MovingDomain.along Y (z, m z)) - V (z, m z))
      (MovingDomain.dot f (MovingDomain.along Y p) - MovingDomain.snap Y V p) p.1 := by
  let D q := f (MovingDomain.along Y q) - V q
  have ry := (g.regAt hp).along
  have rd : RegularAt D p := (rf.comp ry).sub rv
  have zero : MovingDomain.frame D p = 0 := by
    refine (jacobianWithin_congr ?_).trans (MovingDomain.jacobianWithin_const 0)
    have n : p.2 ∈ MovingDomain.fibre S p.1 := hp
    exact mem_of_superset ((MovingDomain.isOpen_fibre g.isOpen _).mem_nhds n)
      fun y hy => sub_eq_zero.mpr (agree y hy)
  have fixed : MovingDomain.snap Y D p = MovingDomain.dot f
    (MovingDomain.along Y p) - MovingDomain.snap Y V p := by
    rw [MovingDomain.snap]
    unfold D
    rw [(rf.comp ry).cdr.dirDerivWithin_sub rv.cdr,
      rf.cdr.dirDerivWithin_after ry.cdr, g.dirDerivWithin_labelDrift hp]
    rfl
  have e (v) : dirDerivWithin univ (1, v) D p = MovingDomain.snap Y D p := by
    rw [MovingDomain.snap, MovingDomain.dirDerivWithin_split rd,
      MovingDomain.dirDerivWithin_split rd (x := -_), zero, Matrix.zero_mulVec, Matrix.zero_mulVec]
  rw [← fixed, ← e (deriv m p.1), dirDerivWithin_univ]
  exact rd.diff.hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_id' _).prodMk hm.hasDerivAt) (Prod.ext rfl start.symm)

variable [NearlyInternal.ColKernelTheory] [HarmCol] [Profile]

/-- Work at fixed time and pitch on a line through a genuine solution. -/
structure Still (l : Stock) (x e : Pose) (i : Bool) where
  line : Row l x e
  agree : Agreement x i
  volume : Start x
  σ : Pitch
  t : 𝓡
  active : t ∈ J

namespace Still

variable {l : Stock} {x e : Pose} {i : Bool} (w : Still l x e i)

abbrev Y (z) := (path x e z).Y w.σ
abbrev V (z) := MovingDomain.dot (w.Y z)
abbrev a (z) := axialForm (launch (path x e z) i w.σ)
abbrev n := blownRub x e i w.σ
abbrev field := wind strip (slice w.Y w.t) (slice w.a w.t)

omit [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [NearlyInternal.ColKernelTheory] [HarmCol] [Profile] in
lemma chart : Chart U strip stripCore (slice w.Y w.t) :=
  chart_still w.active (w.line.jointY w.σ) (fun _ hz => ((w.line.plays hz).change w.σ).material)

omit [NearlyInternal.ColKernelTheory] [HarmCol] [Profile] [Geo.SectorTheory] [Geo.CollarTheory] in
lemma curlSource : CurlSource strip stripCore (slice w.a w.t) :=
  curlSource_still w.active
    (((w.line.launch_regular i w.σ).mono (subset_univ _)).smul (.const _))
    (fun _ hz => (w.line.plays hz).launch_curlSource i w.σ)

omit [HarmCol] [Profile] in
lemma wind_reg : RegularOn w.field (U ×ˢ univ) :=
  w.chart.wind_reg w.curlSource

omit [NearlyInternal.ColKernelTheory] [HarmCol] [Profile] in
lemma launch_dot {p} (hp : p ∈ strip) :
    MovingDomain.dot (slice w.a w.t) p = vertical (e.δ i w.σ) p.2 := by
  apply (w.curlSource.reg.regAt (w.chart.nhds hp)).hasDerivAt_dot.unique
  simp only [slice, axialForm, launch_along]
  exact (dc_affine (launch x i w.σ (w.t, p.2)) (e.δ i w.σ p.2) _).smul_const _

omit [NearlyInternal.ColKernelTheory] [HarmCol] [Profile] in
lemma launch_inside : MovingDomain.Inside strip stripCore (MovingDomain.dot (slice w.a w.t)) := by
  have c : Function.support (e.δ i w.σ) ⊆ yard 6.28 := by
    cases i
    · exact w.line.direction.π.core w.σ
    · exact (w.line.direction.spark w.σ).trans inter_subset_left
  intro p hp nz
  refine ⟨hp.1, yard_mono (r := 6.28) (by norm_num) (c ?_)⟩
  rw [w.launch_dot hp, vertical] at nz
  exact left_ne_zero_of_smul nz

omit [HarmCol] in
lemma momentum_eq {y} (hy : y ∈ lodge.W) :
    momentum (slice w.Y w.t) (slice w.a w.t) (0, y) = w.n (w.t, y) := by
  have p : (w.t, y) ∈ lodge.S := ⟨w.active, hy⟩
  have c := (w.line.base.change w.σ).material
  have curl := (c.identities (w.line.base.launch_curlSource i w.σ) (w.line.base.allowed w.σ)
    (w.line.base.velocity_eq w.agree w.σ) p).2
  have vel : MovingDomain.dot (slice w.Y w.t) (0, y) = x.η e w.σ (w.t, y) :=
    (w.line.jointY w.σ).dot_slice p
  rw [momentum_slice, vel, w.launch_dot ⟨zeroU, hy⟩, Y, a, path_zero, ← curl]
  rfl

omit [HarmCol] in
/-- Variation at a fixed observation point. -/
lemma wind_deriv (y) :
    MovingDomain.dot w.field (0, y) = beam .leray lodge.S (x.Y w.σ) w.n w.t y := by
  have m := w.line.base.move w.agree w.volume w.σ
  rw [w.chart.variation w.curlSource w.launch_inside zeroU, leray_eq m]
  let f := (m.place w.t)
  dsimp only [shoot, NearlyInternal.cSpatial, MovingDomain.freeze, MovingDomain.put2]
  have e (y) : slice w.Y w.t (0, y) = x.Y w.σ (w.t, y) := by rw [slice, Y, path_zero]
  have same : MovingDomain.fibre strip 0 = MovingDomain.fibre lodge.S w.t := by
    rw [MovingDomain.fibre_prod_of_mem zeroU, MovingDomain.fibre_prod_of_mem w.active]
  rw [same]
  exact congrFun (congrArg NearlyInternal.cLeray (f.put_congr (fun y _ => e y)
    (fun _ h => w.momentum_eq h.2))) y

omit [HarmCol] [Profile] in
lemma beam_reg :
    RegularOn (fun p => breezeSelf (path x e p.1) i w.σ w.t p.2) (Metric.ball 0 1 ×ˢ univ) :=
  (w.wind_reg.mono (fun _ h => ⟨mem_ball_zero_iff.mp h.1, h.2⟩)).congr fun _ h =>
    (wind_still w.active w.Y w.a (mem_ball_zero_iff.mp h.1) _).symm

omit [HarmCol] [Profile] in
lemma field_at (y) : RegularAt w.field (0, y) :=
  w.wind_reg.regAt ((opU.isOpen.prod isOpen_univ).mem_nhds ⟨zeroU, trivial⟩)

omit [HarmCol] in
lemma beam_deriv (y) :
    HasDerivAt (fun z => breezeSelf (path x e z) i w.σ w.t y)
      (beam .leray lodge.S (x.Y w.σ) w.n w.t y) 0 := by
  rw [← w.wind_deriv]
  exact (w.field_at y).hasDerivAt_dot.congr_of_eventuallyEq
    (mem_of_superset (opU.isOpen.mem_nhds zeroU) fun _ h => (wind_still w.active w.Y w.a h y).symm)

omit [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen]
  [Geo.SectorTheory] [Geo.CollarTheory] [NearlyInternal.ColKernelTheory] [HarmCol] [Profile] in
/-- The reference-speed variation in the fixed-time slice. -/
lemma speed_snap {y} (hy : y ∈ lodge.W) :
    MovingDomain.snap (slice w.Y w.t) (slice w.V w.t) (0, y) =
      stir (x.Y w.σ) (x.η e w.σ) (w.t, y) := by
  have j : Joint lodge.S w.Y := w.line.jointY w.σ
  have k : Joint lodge.S w.V := j.dotted
  have d := j.dot_change (p := (w.t, y)) ⟨w.active, hy⟩
  change _ = Motor.change w.V _ at d
  refine (k.snap_slice j (p := (w.t, y)) ⟨w.active, hy⟩).trans ?_
  rw [← d, V, Y, path_zero]
  rfl

/-- Actual velocity as a field in physical coordinates along this slice. -/
def physicalVelocity (p : ST) :=
  w.field p + ((total x).ambient w.t p.2 + p.1 • e.pack.incident w.t p.2)

omit [ReferenceMotion.Plate] [Accepted] [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [YardLaws] [HarmonicTransfer.FarApart]
  [Geo.SectorTheory] [Geo.CollarTheory] [Purses] [NearlyInternal.ColKernelTheory]
  [Profile] [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Booking] in
lemma physicalVelocity_eq {z} (hz : z ∈ U) (y) :
    w.physicalVelocity (z, y) =
      breezeSelf (path x e z) i w.σ w.t y + (total (path x e z)).ambient w.t y := by
  have : total (path x e z) = total x + z • e.pack := (add_assoc ..).symm
  rw [this, Pack.ambient_add, Pack.incident_smul, physicalVelocity, field,
    wind_still w.active w.Y w.a hz]
  rfl

/-- Regularity and fixed-position response on the solution. -/
lemma response {y} (hy : y ∈ lodge.W) :
    let obs := x.Y w.σ (w.t, y)
    RegularAt w.physicalVelocity (0, obs) ∧
    MovingDomain.dot w.physicalVelocity (0, obs) =
      light lodge.S (x.Y w.σ) w.n (w.t, y) + e.pack.incident w.t obs := by
  intro obs
  have room : region ∈ 𝓝 (w.t, obs) :=
    region_open.mem_nhds (w.line.base.reach w.σ (show (w.t, y) ∈ lodge.S from ⟨w.active, hy⟩))
  have rb : RegularAt ((total x).ambient w.t) ((0 : 𝓡), obs).2 :=
    (w.line.base.ambient_fair.reg.regAt room).freeze
  have rg : RegularAt (e.pack.incident w.t) ((0 : 𝓡), obs).2 :=
    (((Holds.cheap w.line.direction le_rfl).fair dial).reg.regAt room).freeze
  have p : RegularAt w.physicalVelocity (0, obs) :=
    (w.field_at obs).add ((rb.comp RegularAt.id.snd).add
      (RegularAt.id.fst.smul (rg.comp RegularAt.id.snd)))
  have d := (w.field_at obs).hasDerivAt_dot
  rw [w.wind_deriv] at d
  exact ⟨p, p.hasDerivAt_dot.unique (d.add
    (dc_affine ((total x).ambient w.t obs) (e.pack.incident w.t obs) 0))⟩

omit [Encore] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Purses] [NearlyInternal.ColKernelTheory] [Profile] in
lemma agree_slice (u) (hu : (0, u) ∈ strip) :
    w.physicalVelocity (MovingDomain.along (slice w.Y w.t) (0, u)) = slice w.V w.t (0, u) := by
  rw [MovingDomain.along, w.physicalVelocity_eq zeroU, add_comm]
  dsimp only [slice, V, Y]
  rw [path_zero]
  exact (w.line.base.velocity_eq w.agree w.σ (show (w.t, u) ∈ lodge.S from ⟨w.active, hu.2⟩)).symm

/-- Evaluating the variation on stage gives the claimed derivative.
Use `mismatch_deriv` with `m` the material label corresponding to
this stage point. -/
lemma mismatch {y} (hy : y ∈ lodge.W) :
    HasDerivAt (fun z => discrepancy (path x e z) i w.σ (w.t, y))
      ((light lodge.S (x.Y w.σ) w.n + greedy (x.Y w.σ) e.pack -
        stir (x.Y w.σ) (x.η e w.σ)) (x.M w.σ (w.t, y))) 0 := by
  let base := x.material w.σ (w.t, y)
  let p : ST := (0, base)
  let obs := x.Y w.σ (w.t, base)
  let m z := (path x e z).material w.σ (w.t, y)
  have hy' : (w.t, y) ∈ lodge.S := ⟨w.active, hy⟩
  have hbase : (w.t, base) ∈ lodge.S := w.line.base.nudge.maps w.σ hy'
  have hp : p ∈ strip := ⟨zeroU, hbase.2⟩
  have q : MovingDomain.along (slice w.Y w.t) p =
    (0, obs) := by simp [p, obs, MovingDomain.along, slice, Y, path_zero]
  have md : DifferentiableAt 𝓡 m p.1 :=
    (w.line.material_deriv w.σ hy').differentiableAt
  obtain ⟨rf, dotf⟩ := w.response hbase.2
  have rv : RegularAt (slice w.V w.t) p :=
    (reg_still w.active (w.line.jointY w.σ).dotted).regAt (w.chart.nhds hp)
  have d := mismatch_deriv (p := p) md (by simp [m, p, base, path_zero])
    w.chart.toTravel hp (q.symm ▸ rf) rv w.agree_slice
  rw [q, dotf, w.speed_snap hbase.2] at d
  refine d.congr_of_eventuallyEq (mem_of_superset (opU.isOpen.mem_nhds zeroU) fun z hz => ?_)
  have pos : slice w.Y w.t (z, m z) = (path x e z).G w.σ (w.t, y) :=
    (w.line.plays hz).onStage w.σ hy'
  dsimp only [MovingDomain.along, Set.mem_ofPred_eq]
  rw [pos, w.physicalVelocity_eq hz]
  rfl

end Still

lemma Row.aero_variation [Sales] {l x e i} (w : Row l x e)
    (ag : Agreement x i) (v : Start x) : Variation x e i where
  deriv τ _ hp := Still.mismatch ⟨w, ag, v, τ, _, hp.1⟩ hp.2
  bill := by
    have active := (Hotel.ready le_rfl).shutter.active
    unfold echo returnBill
    refine Sales.reg_tangent ?_ ?_
    · intro t ht
      by_cases hh : HarmonicTransfer.BufferedCylinder.Signal.shutter t = 0
      · simp only [expose, hh, zero_smul]
        exact RegularOn.const _
      exact (RegularOn.const _).smul (Still.beam_reg ⟨w, ag, v, 0, t, active t ht hh⟩)
    · intro t ht y _
      by_cases hh : HarmonicTransfer.BufferedCylinder.Signal.shutter t = 0
      · simp only [expose, hh, zero_smul]
        exact hasDerivAt_const _ _
      exact (Still.beam_deriv ⟨w, ag, v, 0, t, active t ht hh⟩ y).const_smul _

end PressureFeedback.VorticityClearance.Solver

/-! ## Conclusion -/

namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence

theorem stepAero [HarmFrame] [HarmCol] [NearlyInternal.ColKernelTheory]
    [Geo.SectorTheory] [Geo.CollarTheory] :
    WStep (Hotel Booking GridOK Motif ReferenceMotion.Plate.OnScreen
      YardLaws HarmonicTransfer.FarApart
        Accepted Breeze
        Repinning.Profile Repinning.Sales Repinning.Purses Repinning.Exposures)
      (: AeroLaw) := by
  filter_upwards with p
  intros
  exact {
    prices h := Playing.prices h
    plot w := w.plot
    zero := initial_agreement
    initial := echo_of_glow (initial_beam 0)
    blow h a v := ⟨Playing.blown h a v, Playing.earned h a⟩
    variation w := w.aero_variation
    curtains h := Playing.curtains h }

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
