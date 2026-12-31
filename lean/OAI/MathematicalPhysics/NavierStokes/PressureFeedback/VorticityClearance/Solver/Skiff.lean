module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Targets
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.LocalVorticitySolutionGiven
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open SpatialIntegral
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.VorticityClearance.Solver.Skiff

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Repinning PressureFeedback Set
open Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Replay on the overlap

The earlier run needn't have launched anywhere near the overlap!
At a seam in the overlap we know equality of placements, and hence
of vorticities, since both are launched runs on the same momentum.
We can use first-track flight uniqueness. Compare the hop replays in
Reach; here we just use equality on a slice for two runs (same spatial
workspace but possibly different launch times). -/

section Replay
open WaveMatch

variable [Scale]
variable {W K : Set AsymptoticVector3} {U V : Set 𝓡} {Y Z : Vec}
  {τ σ t : 𝓡} {g h : AsymptoticVector3 → AsymptoticVector3}
  {P : AsymptoticVector3 → 𝓡} {H H' : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

lemma vort_slice (ht : t ∈ U) :
    vort (U ×ˢ W) Y t = MovingDomain.put W (MovingDomain.freeze Y t)
      (MovingDomain.freeze (MovingDomain.curlY Y (MovingDomain.dot Y)) t) := by
  unfold vort MovingDomain.freeze MovingDomain.put2
  simp only [MovingDomain.fibre_prod_of_mem ht]

lemma change_slice (y : SupplementaryPaths.LaunchedMotion U W K τ g P Y H 0) (ht : t ∈ U) :
    IsChange W (MovingDomain.freeze Y t) :=
  (MovingDomain.fibre_prod_of_mem ht W) ▸ (y.euler.move.place t).toIsChange

variable [Params] {c : VorticityPreparation.LaunchDepth.Track} {i : ℕ}

lemma flight (y : SupplementaryPaths.LaunchedMotion U W K τ g P Y H 0) (sub : V ⊆ U)
    (ambient : EqOn H (WaveMatch.ambient c i) V) :
    Flight c i V (U ×ˢ W) Y :=
  ⟨_, _, _, _, Inlage.prod y.time y.op y.inset, y.euler, sub,
    fun _ hp ht => ⟨congrFun (ambient ht) _, rfl, y.size _ hp⟩⟩

/-- Flight replay, given placement agreement on one slice, common launch and weather. -/
lemma replay (cc : Concord c)
    (y : SupplementaryPaths.LaunchedMotion U W K τ g P Y H 0) (oy : U.OrdConnected)
    (z : SupplementaryPaths.LaunchedMotion V W K σ h P Z H' 0) (oz : V.OrdConnected)
    (ht : t ∈ V ∩ U)
    (meet : EqOn (MovingDomain.freeze Y t) (MovingDomain.freeze Z t) W)
    (small : ∀ x ∈ W, ‖MovingDomain.curlY Y (MovingDomain.dot Y) (t, x)‖ ≤ (cost c)⁻¹ ^ 8)
    (leg : WaveMatch.Local c i (V ∩ U))
    (hy : EqOn H (ambient c i) (V ∩ U)) (hz : EqOn H' (ambient c i) (V ∩ U)) :
    EqOn Y Z ((V ∩ U) ×ˢ W) := by
  have equal : vort (U ×ˢ W) Y t = vort (V ×ˢ W) Z t := by
    rw [vort_slice ht.2, vort_slice ht.1]
    refine (change_slice z ht.1).put_congr meet (fun x hx => ?_)
    have e : MovingDomain.frame Y (t, x) = MovingDomain.frame Z (t, x) :=
      jacobianWithin_congr (meet.eventuallyEq_of_mem (y.op.isOpen.mem_nhds hx))
    unfold MovingDomain.freeze
    rw [y.cauchy oy _ ⟨ht.2, hx⟩, z.cauchy oz _ ⟨ht.1, hx⟩, e]
  have cap (x) : ‖vort (U ×ˢ W) Y t x‖ ≤ (cost c)⁻¹ ^ 8 := by
    rw [vort_slice ht.2]
    exact MovingDomain.put_norm_le (by positivity) small x
  have u := flight y inter_subset_right hy
  have v := flight z inter_subset_left hz
  have sync := cc.same (z.time.inter y.time).isOpen (oz.inter oy) leg
    u.solution v.solution ht equal cap
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact sync.2 _ _
    (u.trajectory (fun _ h => ⟨h.2, hx⟩))
    (v.trajectory (fun _ h => ⟨h.1, hx⟩))
    (meet hx) (y.size _ ⟨ht.2, hx⟩) hs

end Replay

-- Common bundles of hypotheses in each stage of the solve.

/-! ## Bringing the exit back to stage -/

lemma small_neighborhood [Scale] : ∀ᶠ z : 𝓡 in 𝓝 0, ‖z‖ < 1 :=
  Motor.opU.isOpen.mem_nhds Motor.zeroU

wvariable Booking HarmonicTransfer.FarApart

lemma eye : Eyepiece RP.banner workspace Sloop.exitRate := Booking.width (by tfast)
lemma deck : IsOpen workspace := eye.width.region.isOpen

wvariable GridOK ReferenceMotion.Plate.OnScreen Motif Hotel Accepted
  WindingPlacement.Interlude VorticityPreparation.LaunchDepth.Cabinet YardLaws
variable [Purses]

/-- The short solver replayed on rhythmic launches over small poses. -/
structure Party [Skiff] : Prop where
  served {l x} : Playing l x → Sloop.Served RP.banner (x.μ true) (Skiff.send x)
  plot {l x e} : Row l x e →
    Sloop.Family (fun z => Skiff.send (path x e z))

lemma embark [Sloop.EarlySolver] : ∃ _ : Skiff, Party := by
  obtain ⟨r, s⟩ := Sloop.EarlySolver.service Accepted.warrant.toTicket Accepted.warrant.width
  let k : Skiff := ⟨fun x => r (x.μ true)⟩
  refine ⟨k, fun h => s.serves h.wax, ?_⟩
  intro l x e row
  exact s.plot
    (fun _ hz => (row.holds _ hz.le).wax)
    (fun σ y => ((Disc.const _).add (Disc.id.mul (Disc.const _))).congr (fun z _ => by
      rw [x.along]; rfl))

variable [Skiff] {l : Stock} {x e : Pose}

noncomputable abbrev water (x : Pose) := (send x).w

noncomputable abbrev fullFee := rate 493 / carat 0.29
noncomputable abbrev heightFee := rate 493 / carat 0.29 ^ 4

namespace Party

variable (k : Party)
include k

lemma pass (row : Row l x e) (σ) :
    Pass.Plot (fun z => trip (path x e z) σ) where
  row hi := (k.plot row).trail hi σ
  valid hz :=
    let w := row.holds _ hz.le
    ⟨w.wax.«seal» _, fun hi => (k.served w).stamp hi σ⟩

omit [Booking] [HarmonicTransfer.FarApart] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Base] [Accepted] [YardLaws] [Purses] in
lemma size (hx : Playing l x) (σ) (y) (hy : y ∈ workspace) :
    ‖water x σ y‖ ≤ fullFee := by
  have h := (k.served hx).exit.size σ y hy
  rw [GridOK.top₁] at h
  exact h

omit [Booking] [HarmonicTransfer.FarApart] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate] [ReferenceMotion.Plate.OnScreen]
  [HarmonicTransfer.BufferedCylinder.Signal] [Hotel] [Base] [Accepted] [YardLaws] [Purses] in
lemma height (hx : Playing l x) (σ) (y) (hy : y ∈ workspace) :
    ‖water x σ y 2‖ ≤ heightFee := by
  have h := (k.served hx).exit.vert σ y hy
  rw [GridOK.top₁] at h
  exact h

omit [Booking] [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate]
  [ReferenceMotion.Plate.OnScreen] [HarmonicTransfer.BufferedCylinder.Signal]
  [Hotel] [Base] [Accepted] [YardLaws] [Purses] in
lemma raise (hx : Playing l x) :
    Good RP.banner workspace l.Z (water x) :=
  (k.served hx).exit.good.mono subset_rfl (by positivity) (by trop)

omit [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] in
/-- Jointly varying the line parameter and the label: diagonal of a bidisc. -/
lemma exit_disc (row : Row l x e) (σ) (p) (hp : p ∈ lodge.S) :
    Disc (fun z => exit (path x e z) σ p) := by
  let v a := (path x e a).material σ p
  have mem (a : 𝓡) (ha : ‖a‖ < 1) : v a ∈ workspace :=
    ((row.holds _ ha.le).across.nudge.maps σ hp).2
  have b z (hz : ‖z‖ < 1) := k.size (row.holds z hz.le) σ
  refine (BDisc.diag (A := fullFee) (g := fun z a => water (path x e z) σ (v a)) ?_ ?_).disc
  · exact fun _ ha => ((k.plot row).exit σ _ (mem _ ha)).bdisc fun _ hz => b _ hz _ (mem _ ha)
  · intro z hz
    exact (row.disc_M σ hp
      (stationary _ (k.raise (row.holds z hz.le)) σ (by positivity) (b z hz)).filed).bdisc
        fun _ ha => b z hz _ (mem _ ha)

omit k [Encore] [Act] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Motif] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [YardLaws] [Purses] [Skiff] in
/-- Estimate for reading a time-independent displacement (or component) at material labels. -/
lemma static_exit (hx : Playing l x)
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    (h : Hour) (σ) {f : Field PolarPhase.KP E} (good : Good RP.banner workspace l.Z f)
    {A B} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (size : ∀ y ∈ workspace, ‖f σ y‖ ≤ A)
    (price : ∀ y ∈ workspace, ‖dirDerivWithin univ (asymptoticUnitVec 2) (f σ) y‖ ≤ B) :
    MovingDomain.LineExtensionBound (l.day h) (f σ ∘ x.material σ) A ∧
    MovingDomain.LineExtensionBound (l.day h)
      (dirDerivWithin univ (0, asymptoticUnitVec 2) (f σ ∘ x.material σ))
      (max B (rough * sparse * (A * waxX))) := by
  have p := stationary h good σ ha size
  have z : MovingDomain.LineExtensionBound (l.day h)
    (dirDerivWithin univ (0, asymptoticUnitVec 2) (fun q : ST => f σ q.2)) B :=
    let g := ((Booking.width ((by trop) : waxX ≤ l.Z)).book.rules good).cd (asymptoticUnitVec 2)
    (stationary h g σ hb price).congr fun _
      hq => (MovingDomain.dirDerivWithin_freeze (dayAt p hq) _).symm
  exact ⟨(hx.across.nudge.carries h σ).pull p,
    hx.across.dirDerivWithin_price p z (hx.fee.m.day h σ).shift⟩

section

omit [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [YardLaws] [Purses]

lemma payment (hx : Playing l x) (h : Hour) (σ) :
    MovingDomain.LineExtensionBound (l.day h) (exit x σ) gain ∧
      MovingDomain.LineExtensionBound (l.day h) (zed (exit x σ)) (carat 0.737) := by
  obtain ⟨p, z⟩ := static_exit hx h σ (k.raise hx) (by positivity) (by positivity)
    (k.size hx σ) ((k.served hx).exit.slope σ)
  exact ⟨p.mono (by tfast), z.mono (by trop)⟩

lemma price (hx : Playing l x) : Wage l (exit x) gain := by
  have u := l.book.still (fun _ _ => k.raise hx)
  refine ⟨by positivity, hx.across.nudge.pull u, fun h σ => ?_⟩
  have fair : Good RP.banner workspace Sloop.exitRate (fun σ y => water x σ y 2) := by
    have g : Good _ _ _ (water x) := (k.served hx).exit.good
    spool [g]
  have jet := ((eye.book.rules fair).improve (by positivity) (k.height hx)).jet σ
  have fee y (hy : y ∈ workspace) :
      ‖dirDerivWithin univ (asymptoticUnitVec 2)
        (fun y => water x σ y 2) y‖ ≤ heightFee * Sloop.exitRate := by
    refine ((jet y hy).dirDerivWithin_of_ball_subset (r := Sloop.exitRate⁻¹) (by positivity)
      (fun v hv => ?_) (asymptoticUnitVec 2)).norm.trans ?_
    · simp only [Metric.mem_closedBall, dist_zero_right] at hv
      exact ⟨hv.trans (by tfast), (norm_le_pi_norm v 2).trans hv⟩
    · simp [norm_asymptoticUnitVec]
  obtain ⟨p, z⟩ := static_exit hx h σ (fair.mono subset_rfl (by positivity) (by trop))
    (by positivity) (by positivity) (k.height hx σ) fee
  obtain ⟨e, s⟩ := k.payment hx h σ
  exact ⟨⟨e, p.mono (by trop)⟩, s.mono (by tfast),
    (z.mono (by trop)).congr fun _ hp => ((dayAt e hp).cdr.dirDerivWithin_apply 2 _).symm⟩

/-- At exact dock, the sharper short-exit estimates apply on the entry slice. -/
lemma wet (hx : Playing l x) (hd : Docked x) : Wet x := by
  intro σ y hy
  let p := (start, y)
  let h : Hour := ⟨start, first_mem⟩
  have hp : p ∈ lodge.S := ⟨first_mem, hy⟩
  have ph : p ∈ (l.day h).dom := l.ok.day_mem hp
  obtain ⟨q, z⟩ := k.payment hx h σ
  have hm := (hx.across.nudge.maps σ hp).2
  have agree : EqOn (MovingDomain.freeze (x.r σ) start)
    (MovingDomain.freeze (exit x σ) start) workspace :=
    fun _ hv => ((hx.draw σ).entry _ hv).trans (hd σ ⟨first_mem, hv⟩).symm
  have ep : x.r σ p = exit x σ p := agree hy
  have r := dayAt (hx.fee.r.day h σ).full ph
  have a : ‖x.r σ p‖ ≤ fullFee := ep.symm ▸ (k.size hx σ _ hm)
  have b : ‖x.b σ p‖ ≤ heightFee := by
    unfold Pose.b
    rw [vert_mulVec, norm_smul, norm_asymptoticUnitVec, mul_one, ep]
    simpa using! k.height hx σ _ hm
  have zr : ‖zed (x.r σ) p‖ ≤ carat 0.737 := by
    rw [zed, ← MovingDomain.dirDerivWithin_freeze r, dirDerivWithin_congr_open deck hy agree _,
      MovingDomain.dirDerivWithin_freeze (dayAt q ph)]
    exact z.bound ph
  have lat (v : AsymptoticVector3) : ‖-Graph.horiz *ᵥ v‖ ≤ ‖v‖ := by
    rw [Matrix.neg_mulVec, norm_neg, Graph.horiz_mulVec, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    simpa [norm_smul, norm_asymptoticUnitVec] using norm_le_pi_norm v 2
  rw [Booking.mount, x.m_eq σ]
  refine ⟨(lat _).trans (a.trans (by tfast)), b.trans (by tfast), ?_⟩
  rw [zed, dirDerivWithin_left r]
  exact (lat _).trans zr

end

/-! ### Entry matching

At the **moving material label** `M` of a stage point on the seam, the
discrepancy compares the **same** gate on inputs `M + k` and
`M + exit`. Thus vanishes if the entry equation is solved. -/

variable [Sloop.Almanac]

omit k [Booking] [HarmonicTransfer.FarApart] [GridOK]
  [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Motif]
  [Hotel] [VorticityPreparation.LaunchDepth.Cabinet] [YardLaws] [Purses] [Skiff] in
lemma afloat : start ∈ Sloop.piece t2.m := by
  have a : start ∈ Sloop.half :=
    subset_thicken (Real.exp_pos _) (mem_Iic.mpr le_rfl)
  rw [Sloop.piece_last]
  exact Or.inr (Sloop.Almanac.overlap ⟨a, first_mem.2⟩).1

omit [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Purses] [Sloop.Almanac] in
lemma slip (hx : Playing l x) (σ y) (hy : y ∈ workspace) :
    let p := (start, y)
    let v := x.material σ p
    v + x.k σ p ∈ workspace ∧
      x.Y σ (start, v) = WindingPlacement.gate₁ 0 (v + x.k σ p) ∧
      (trip x σ).row t2.m (start, v) = WindingPlacement.gate₁ 0 (v + exit x σ p) := by
  intro p v
  have hp : p ∈ lodge.S := ⟨first_mem, hy⟩
  have e : v + x.k σ p = (x.B σ p).2 := by
    change y + (x.b σ p - x.r σ p) + _ = y + x.b σ p
    rw [show x.r σ p = _ from (hx.draw σ).entry y hy]
    abel
  have b := hx.up.maps σ hp
  rw [e]
  exact ⟨b.2, (hx.onStage σ hp).trans ((Accepted.owner.run σ).anchor b.2),
    (k.served hx).exit.run σ (hx.across.nudge.maps σ hp).2⟩

omit k [Encore] [Act] [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Motif] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet] [Purses] [Skiff] [Sloop.Almanac] in
lemma surj (hx : Playing l x) (σ) :
    SurjOn (MovingDomain.freeze (x.material σ) start) workspace workspace :=
  fun y hy =>
    have hp : (start, y) ∈ lodge.S := ⟨first_mem, hy⟩
    have g := hx.across
    ⟨_, (g.reversed.nudge.maps σ hp).2, congrArg Prod.snd ((g.invOn σ).2 hp)⟩

omit [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Purses] [Sloop.Almanac] in
/-- Entrance match by slip and surjectivity. -/
lemma pair (hx : Playing l x) (hd : Docked x) (σ) :
    EqOn (MovingDomain.freeze ((trip x σ).row t2.m) start)
      (MovingDomain.freeze (x.Y σ) start) workspace := by
  intro v hv
  obtain ⟨y, hy, rfl⟩ := surj hx σ hv
  obtain ⟨-, a, b⟩ := k.slip hx σ y hy
  rw [hd σ (show (start, y) ∈ lodge.S from ⟨first_mem, hy⟩)] at b
  exact b.trans a.symm

omit [GridOK] [HarmonicTransfer.JoinedLayer.Page]
  [ReferenceMotion.Plate.OnScreen] [Purses] [Sloop.Almanac] in
/-- Thus the frames also match. -/
lemma weft (hx : Playing l x) (hd : Docked x) (σ) {y} (hy : y ∈ workspace) :
    MovingDomain.frame ((trip x σ).row t2.m) (start, y) = MovingDomain.frame (x.Y σ) (start, y) :=
  jacobianWithin_congr ((k.pair hx hd σ).eventuallyEq_of_mem (deck.mem_nhds hy))

omit [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Purses] in
lemma volume (hx : Playing l x) (hd : Docked x) : Start x := by
  intro σ y hy
  have run := ((k.served hx).stamp le_rfl σ).run
  unfold jacdet jac
  rw [← k.weft hx hd σ hy]
  exact run.euler.move.vol _ ⟨afloat, hy⟩

omit [GridOK] [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Sloop.Almanac] in
/-- Same placement variation on both sides, at the moving material label. -/
lemma moving (row : Row l x e) (hd : Docked x) (ho : Oar x e)
    (σ y) (hy : y ∈ workspace) :
    let p := (start, y)
    let q z := (path x e z).M σ p
    ∃ u, HasDerivAt (fun z => (trip (path x e z) σ).row t2.m (q z)) u 0 ∧
      HasDerivAt (fun z => (path x e z).Y σ (q z)) u 0 := by
  intro p q
  let v z := (path x e z).material σ p
  let a z := v z + exit (path x e z) σ p
  let b z := v z + (path x e z).k σ p
  have hp : p ∈ lodge.S := ⟨first_mem, hy⟩
  have hv := row.material_deriv σ hp
  have ha : HasDerivAt a _ 0 := hv.add (ho σ p hp)
  have hb : HasDerivAt b _ 0 := hv.add (dc_affine (x.k σ p) (e.k σ p) _)
  have e0 : a 0 = b 0 := by simp only [a, b, path_zero, hd σ hp]
  have hy' : b 0 ∈ workspace := by
    dsimp only [b, v]
    rw [path_zero]
    exact (k.slip row.base σ y hy).1
  have gate : DifferentiableAt 𝓡 (WindingPlacement.gate₁ 0) (b 0) := by
    have run := Accepted.owner.run σ
    exact ((run.euler.move.reg.regAt (space_open.mem_nhds
      (x := (start, b 0)) ⟨first_mem, hy'⟩)).freeze.congr
        (run.anchor.eventuallyEq_of_mem (deck.mem_nhds hy')).symm).diff
  have d := gate.hasFDerivAt
  have here := small_neighborhood.mono fun z hz => k.slip (row.holds z hz.le) σ y hy
  exact ⟨_, (d.comp_hasDerivAt_of_eq _ ha e0.symm).congr_of_eventuallyEq
    (here.mono fun _ h => h.2.2),
    (d.comp_hasDerivAt _ hb).congr_of_eventuallyEq (here.mono fun _ h => h.2.1)⟩

/-- Short placement regular jointly in the line parameter. -/
lemma joint (row : Row l x e)
    (σ y) (hy : y ∈ workspace) :
    RegularAt (fun q : 𝓡 × ST => (trip (path x e q.1) σ).row t2.m q.2) (0, start, y) := by
  let f z := (trip (path x e z) σ).row t2.m
  have op := (Sloop.Almanac.region le_rfl).prod eye.width.region
  have j := Disc.joint (f := f) op
    (fun z hz => ((k.served (row.holds z hz.le)).stamp le_rfl σ).run.euler.move.reg)
    ((k.pass row σ).row le_rfl).y
  have nh : {z : 𝓡 | ‖z‖ < 1} ∈ 𝓝 0 := small_neighborhood
  exact j.regAt (prod_mem_nhds nh (op.isOpen.mem_nhds ⟨afloat, hy⟩))

/-- Same placement variation at fixed label, via the matching of frames. -/
lemma tangent_fixed (row : Row l x e) (hd : Docked x) (ho : Oar x e)
    (σ y) (hy : y ∈ workspace) :
    HasDerivAt (fun z => (trip (path x e z) σ).row t2.m (start, y)) (x.η e σ (start, y)) 0 := by
  obtain ⟨q, hq, rfl⟩ := surj row.base σ hy
  obtain ⟨u, a, b⟩ := k.moving row hd ho σ q hq
  have hp : (start, q) ∈ lodge.S := ⟨first_mem, hq⟩
  have ry := row.fixed σ hp (·.Y σ) ((row.jointY σ).at_joint ⟨Motor.zeroU, first_mem, hy⟩) b
  have step : x.η e σ (x.M σ (start, q)) = _ := ry.deriv
  have frameEq : MovingDomain.frame _ (x.M σ (start, q)) =
    MovingDomain.frame (x.Y σ) (x.M σ (start, q)) :=
    k.weft row.base hd σ hy
  change HasDerivAt _ (x.η e σ (x.M σ (start, q))) 0
  rw [step, ← frameEq]
  exact row.fixed σ hp (fun y => (trip y σ).row t2.m) (k.joint row σ _ hy) a

variable [Itinerary]

lemma tangent [Express] (row : Row l x e) (hd : Docked x) (ho : Oar x e)
    (σ y) (hy : y ∈ front) :
    x.η e σ (start, y) =
      deriv (fun z => (trip (path x e z) σ).fast nodeV (start, y)) 0 := by
  have pat : start ∈ passage.patch nodeV t2.m :=
    SupplementaryPaths.Roll.mem_patch (((Itinerary.piece_eq le_rfl) ▸ afloat).1)
      (Itinerary.rear_suffix first_mem)
  exact ((k.tangent_fixed row hd ho σ y hy.1).congr_of_eventuallyEq
    (small_neighborhood.mono fun _ hz =>
      Express.patch ((k.pass row σ).valid hz) GridOK.v.lt.le le_rfl ⟨pat, hy⟩)).deriv.symm

/-! ## Overlap -/

wvariable Routes WaveMatch.Both

omit [HarmonicTransfer.JoinedLayer.Page] [ReferenceMotion.Plate.OnScreen] [Purses] in
lemma overlap (hx : Playing l x)
    (hd : Docked x) (blown : Blown x) (spans : Spans (total x)) (σ) :
    EqOn ((trip x σ).row t2.m) (x.Y σ) ((rear ∩ Sloop.piece t2.m) ×ˢ workspace) := by
  have r := (k.served hx).stamp le_rfl σ
  have back : SupplementaryPaths.LaunchedMotion rear workspace sparkCore start
    (MovingDomain.freeze (x.Y σ) start)
      (x.μ true σ) (x.Y σ) (total x).ambient 0 :=
    { time := Itinerary.open_rear
      start := first_mem
      op := r.run.op
      inset := r.run.inset
      euler := blown.euler σ
      launch := blown.launch σ
      size := fun _ hp => (Accepted.owner.run σ).size _
        (hx.up.maps σ (hx.across.reversed.nudge.maps σ hp))
      anchor := fun _ _ => rfl }
  have neck : rear ∩ Sloop.piece t2.m ⊆ Sloop.half ∩ (LaunchDepth.Track.path t1) 0 :=
    fun _ ht => ⟨(Sloop.Almanac.path le_rfl ht.2).1, ht.1.2⟩
  have span := neck.trans Sloop.Almanac.overlap
  have air : EqOn (breeze t2.m) (WaveMatch.ambient t1 0) (rear ∩ Sloop.piece t2.m) := by
    intro t ht
    rw [breeze, WaveMatch.ambient, Routes.routes₁.play_zero, Sloop.Almanac.cmd_neck (span ht).1,
      Sloop.Almanac.overlap_first (neck ht)]
  have budget : cold ≤ (WaveMatch.cost t1)⁻¹ ^ 8 := by
    have ok := GridOK.timed₁
    unfold WaveMatch.cost
    trop [ok.mesh, ok.mesh_min, ok.wide]
  exact replay WaveMatch.Both.one r.run (Sloop.Almanac.ord le_rfl)
    back (Ports.hours_ord.inter (LaunchDepth.Track.ord_path t1 _))
    ⟨first_mem, afloat⟩ (k.pair hx hd σ)
    (fun _ hy => (r.coldCurl.jet ⟨afloat, hy⟩).norm.trans budget)
    (.inl ⟨Nat.zero_le _, span.trans inter_subset_right⟩)
    air (fun _ ht => (spans.back le_rfl ht.1).symm.trans
      ((spans.row le_rfl ht.2).trans (air ht)))

end Party

end PressureFeedback.VorticityClearance.Solver.Skiff

namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence HarmonicTransfer PressureFeedback

public theorem stepSkiff :
    WStep (FarApart GridOK Routes YardLaws ReferenceMotion.Plate.OnScreen WaveMatch.Both
        Itinerary Sloop.Almanac Express Sloop.EarlySolver Accepted Hotel Booking
        Repinning.Purses)
      (Motif Skiff : SkiffLaw) := by
  filter_upwards
  intros
  obtain ⟨motif⟩ := Layer.exists_motif
  obtain ⟨s, k⟩ := Skiff.embark
  exact ⟨motif, s, {
    served := k.served
    plot := k.pass
    exitPlot := k.exit_disc
    price := k.price
    wet := k.wet
    volume := k.volume
    overlap := k.overlap
    tangent := k.tangent }⟩

end PressureFeedback.VorticityClearance.Solver

end OAI.MathematicalPhysics.NavierStokes
