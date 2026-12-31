module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TangentDynamics
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingGraph
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinSubmersion
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.AnalyticEquations

/-!
# Pose fitting and stable basin

Lemma 7.6 and Theorem 7.7 stable case, up to compact-uniform
assertions (in `Theory`).
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Filter Set Topology
open Real (exp log sqrt)

/-!
## Analytic charts for settings

The undo map of a fixed restart is a local analytic diffeomorphism:
in suitable charts, its pose component is just identity.
-/

section

open PoseGeometry

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private def encode (P : ProfileClass) (y : E) (a : Settings) : Coords P :=
  (a.1, a.2.1, P.coord y a.2.2)

private def decode (P : ProfileClass) (y : E) (m : Coords P) : Settings :=
  (m.1, m.2.1, P.orbit y m.2.2)

variable {P : ProfileClass}

private theorem chart [PoseGeometry] {y : E} (hy : y ∈ P.poses) {T : ℝ} (hT : 0 < T) (w : R3) :
    GermIso univ P.settings (decode P y) (encode P y) (T, w, 0) := by
  have center : decode P y (T, w, 0) = (T, w, y) := by simp [decode, orbit_zero hy]
  have c : AnalyticAt ℝ (fun a : Settings => a.2.2) (T, w, y) := by fun_prop
  have d : AnalyticAt ℝ (fun m : Coords P => m.2.2) (T, w, 0) := by fun_prop
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      ((orbit_analytic hy).comp_of_eq d rfl))
  · rw [center]
    exact analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod
      ((coord_analytic hy).comp_of_eq c rfl))
  · have pos : ∀ᶠ m : Coords P in 𝓝 (T, w, 0), 0 < m.1 :=
      continuous_fst.continuousAt (lt_mem_nhds hT)
    filter_upwards [d.continuousAt.eventually (coord_orbit hy), pos] with m he hm _
    exact ⟨⟨hm, trivial, orbit_mem hy _⟩, Prod.ext rfl (Prod.ext rfl he)⟩
  · rw [center]
    filter_upwards [c.continuousAt.eventually (eventually_nhdsWithin_iff.mp (orbit_coord hy))]
      with a he ha
    exact ⟨trivial, Prod.ext rfl (Prod.ext rfl (he ha.2.2))⟩

variable [PoseGeometry] [SpaceTheory] [FlowTheory] {t r : ℝ}

private theorem undo_germ (ht : 0 ≤ t) (z : R3) (hr : 0 < r)
    {a : Settings} (ha : a ∈ P.settings) :
    ∃ f g, GermIso P.settings P.settings f g a ∧
      ∀ᶠ b in 𝓝 a, b ∈ P.settings → f b = undo t z r b := by
  let step (m : Coords P) : Coords P := (t + r^2 * m.1, z + r • m.2.1, m.2.2)
  let back (m : Coords P) : Coords P := ((m.1 - t) / r^2, r⁻¹ • (m.2.1 - z), m.2.2)
  have middle (m) : GermIso univ univ step back m := by
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · unfold step; fun_prop
    · unfold back; fun_prop (disch := positivity)
    · simp [step, back, hr.ne']
    · simp [step, back, hr.ne', mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
  rcases a with ⟨T, w, y⟩
  have hy : y ∈ P.poses := ha.2.2
  have hT : 0 < T := ha.1
  have first : GermIso P.settings univ (encode P y) (decode P y) (T, w, y) := by
    simpa [decode, orbit_zero hy] using (chart hy hT w).symm
  let u := F (log r) y
  have last : GermIso univ P.settings (decode P u) (encode P u)
      (step (encode P y (T, w, y))) := by
    simp only [encode, step, coord_self hy]
    exact chart (P.F_mem hy _) (by positivity) _
  refine ⟨_, _, first.trans ((middle _).trans last), ?_⟩
  filter_upwards [first.left] with b h hb
  have e : P.orbit y (P.coord y b.2.2) = b.2.2 :=
    congrArg (fun d : Settings => d.2.2) (h hb).2
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change P.orbit (F _ y) (P.coord y b.2.2) = F _ b.2.2
  rw [← F_orbit hy, e]

end

/-! ## Local property at poses -/

section

/-- Tracking with bound B and settings in class P. -/
def Fits (P : ProfileClass) (B : ℝ) (f : E) : Prop :=
  settingsMap f ∈ P.settings ∧ TracksWith B f (settingsMap f)

/-- The desired local conclusion in Lemma 7.6. -/
structure Good (P : ProfileClass) (f : E) : Prop where
  fits : ∃ B, ∀ᶠ g in 𝓝 f, Fits P B g
  sub : SubmersiveAt (4 + P.b) P.settings settingsMap f

def PoseTube (P : ProfileClass) : Prop :=
  ∀ y ∈ P.poses, Good P y

variable {P : ProfileClass} {f : E} {B : ℝ}

theorem Fits.basin (h : Fits P B f) : f ∈ P.basinE :=
  ⟨_, h.1, h.2.tracks⟩

theorem Good.basin (h : Good P f) : f ∈ P.basinE := by
  obtain ⟨_, hb⟩ := h.fits
  exact hb.self_of_nhds.basin

theorem Good.eventually (h : Good P f) : ∀ᶠ g in 𝓝 f, Good P g := by
  obtain ⟨B, hb⟩ := h.fits
  filter_upwards [hb.eventually_nhds, h.sub.eventually] with g h hs using ⟨⟨B, h⟩, hs⟩

variable [SpaceTheory] [FlowTheory] [RecognitionTheory]

private theorem fits_of_tracks {a} (ha : a ∈ P.settings) (ht : TracksWith B f a) : Fits P B f := by
  unfold Fits
  rw [ht.tracks.settingsMap_eq]
  exact ⟨ha, ht⟩

end

/-!
## Solving for settings at poses

Lemma 7.6. Observe **at scale time one** in the tracking graph
equations. The launch derivative is onto by spectral transport;
the settings derivative is injective by the tangent dynamics. Thus
when q = 0 we can solve for the settings as an analytic submersion.
-/

section

open Function Spectral PoseGeometry

/-- Apply analytic implicit functions with a dimension match. -/
private theorem solve {X M Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {n : ℕ} (hm : Module.finrank ℝ M = n) (hz : Module.finrank ℝ Z = n)
    {G : X × M → Z} {x : X} {m : M} (ha : AnalyticAt ℝ G (x, m)) (he : G (x, m) = 0)
    (hs : Surjective (fderiv ℝ (fun y => G (y, m)) x))
    (hi : Injective (fderiv ℝ (fun a => G (x, a)) m)) :
    ∃ k, k x = m ∧ SubmersiveAt n Set.univ k x ∧ ∀ᶠ y in 𝓝 x, G (y, k y) = 0 := by
  let d := fderiv ℝ (fun a => G (x, a)) m
  have bij : Bijective d := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d.toLinearMap)
      (hm.trans hz.symm)).mp hi⟩
  obtain ⟨k, hk, han, root, -, hd⟩ := analytic_solve ha he bij
  refine ⟨k, hk, .of_surjective hm han ?_, root⟩
  rw [hd]
  exact neg_surjective.comp ((invertible_of_bijective bij).inverse.surjective.comp hs)

variable [SpaceTheory] [FlowTheory] {P : ProfileClass} {Y : E}

-- With the section variables P and Y above fixed; avoid using this
-- notation inside further `variable` commands.
local notation "Y₁" => F 1 Y
local notation "m₀" => ((1/2, 0, 0) : Coords P)
local notation "observe₁" => sample P 1 Y₁

/-- The observation takes place at a positive regular time. -/
private theorem observe_regular (hy : Y ∈ P.poses) :
    ∀ᶠ p in 𝓝 (Y, m₀), 0 < p.2.1 - exp (-1)^2/2 ∧
      ((p.2.1 - exp (-1)^2/2 : ℝ) : EReal) < life p.1 := by
  have ht : 0 < elapsed 1 := elapsed_pos.mpr zero_lt_one
  have hl := ((P.returning hy).regular 1 zero_le_one).2
  let u (p : E × Coords P) := p.2.1 - exp (-1)^2/2
  have c : ContinuousAt u (Y, m₀) := by unfold u; fun_prop
  exact (c.eventually (lt_mem_nhds ht)).and
    ((c.prodMk continuous_fst.continuousAt) (FlowTheory.isOpen_lt_life.mem_nhds hl))

variable [PoseGeometry]

private theorem at_reference (hy : Y ∈ P.poses) (x : E) :
    observe₁ (x, m₀) = (F 1 x, Y₁) := by
  simp only [sample, zoom_centered zero_le_one, orbit_zero (P.F_mem hy 1)]

private theorem analytic (hy : Y ∈ P.poses) : AnalyticAt ℝ observe₁ (Y, m₀) := by
  obtain ⟨ht, hl⟩ := (observe_regular hy).self_of_nhds
  exact analytic_sample ht hl (orbit_analytic (P.F_mem hy 1))

section
variable {D : ℝ} {R : O3} {d : Split (monodromy (F 1 Y) D R) .all}
  {γ : ℝ} (g : TrackingGraph P (F 1 Y) d γ)

/-- Launch derivative of equations is onto: at the reference settings
it's projection following the derivative of one unit of scale evolution. -/
private theorem launch_onto [SpectrumTheory] (hy : Y ∈ P.poses) (hD : Returns Y D R) :
    Surjective (fderiv ℝ (fun x => g.eqns (observe₁ (x, m₀))) Y) := by
  have hg := g.analytic.comp_of_eq
    (show AnalyticAt ℝ (fun x => (x, Y₁)) Y₁ from analyticAt_id.prod analyticAt_const) rfl
  simp only [comp_def] at hg
  have hf := ((P.returning hy).regular 1 zero_le_one).analyticAt
  simp only [at_reference hy]
  change Surjective (fderiv ℝ ((fun x => g.eqns (x, Y₁)) ∘ F 1) Y)
  rw [fderiv_comp _ hg.differentiableAt hf.differentiableAt, g.launch_deriv]
  obtain ⟨d₀⟩ := SpectrumTheory.split hy hD .all
  intro z
  obtain ⟨v, -, hv⟩ := (SpectrumTheory.bijOn hy hD zero_le_one d₀ d).surjOn z.property
  exact ⟨v, by rw [ContinuousLinearMap.comp_apply, hv, d.proj_coe]⟩

/-- Settings derivative is injective: projection of the difference
of event variations and pose variation. -/
private theorem settings_inj [TangentDynamics] (hy : Y ∈ P.poses) (hD : Returns Y₁ D R) :
    Injective (fderiv ℝ (fun m => g.eqns (observe₁ (Y, m))) m₀) := by
  let u (m) := observe₁ (Y, m)
  have ha : AnalyticAt ℝ u m₀ :=
    (analytic hy).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hd := ha.differentiableAt.hasFDerivAt
  have dg := g.deriv
  rw [← at_reference hy Y] at dg
  change Injective (fderiv ℝ (g.eqns ∘ u) m₀)
  rw [(dg.comp m₀ (f := u) hd).fderiv]
  have hi : Injective (fun b => d.proj
      (fderiv ℝ (fun m => (u m).1) m₀ b - fderiv ℝ (fun m => (u m).2) m₀ b)) :=
    TangentDynamics.injective_fit hy hD d
  rw [hd.fst.fderiv, hd.snd.fderiv] at hi
  exact hi

/-- A zero near the reference input gives actual tracking, with
uniform constants. -/
private theorem fit_track (hy : Y ∈ P.poses) (hγ : 0 < γ) :
    ∃ B, ∀ᶠ p in 𝓝 (Y, m₀), g.eqns (observe₁ p) = 0 →
      TracksWith B p.1 (decode P Y p.2) := by
  obtain ⟨B, hb⟩ := g.tracks hγ
  let r := exp (-1)
  have hr : 0 < r := Real.exp_pos _
  have c : Tendsto observe₁ (𝓝 (Y, m₀)) (𝓝 (Y₁, Y₁)) := by
    rw [← at_reference hy Y]; exact (analytic hy).continuousAt
  refine ⟨2 * (B + |log r|), ?_⟩
  filter_upwards [observe_regular hy, c.eventually hb]
  rintro ⟨f, m⟩ ⟨ht, hl⟩ h he
  let y := P.orbit Y₁ m.2.2
  have hy' := P.F_mem hy 1
  let t := m.1 - r^2/2
  have hw : TracksWith B (restart t m.2.1 r f) (1/2, 0, y) :=
    h (orbit_mem hy' _) he
  have hu : undo t m.2.1 r (1/2, 0, y) = decode P Y m := by
    have time : t + r^2 * (1/2) = m.1 := by unfold t; ring
    have pose : F (log r) y = P.orbit Y m.2.2 := by
      rw [show log r = -1 from Real.log_exp _]
      exact (F_orbit hy' _ _).trans (by rw [(P.returning hy).F_neg_F])
    simp only [undo, smul_zero, add_zero, time, pose, decode]
  exact hu ▸ hw.of_restart ht.le hl hr

end

variable [SpectrumTheory] [TrackingGraphTheory] [TangentDynamics] [RecognitionTheory]

private theorem good_pose (hs : P.Stable) (hy : Y ∈ P.poses) : Good P Y := by
  -- Choose return and equations.
  have ret := P.returning hy
  have hy' := P.F_mem hy 1
  obtain ⟨D, R, hD, -⟩ := ret.exists_return
  have hD' := hD.shift ret 1
  obtain ⟨d⟩ := SpectrumTheory.split hy' hD' .all
  obtain ⟨γ, -, hγ⟩ := exists_allowed d D zero_lt_one
  obtain ⟨g⟩ := TrackingGraphTheory.graph hy' hD' d hγ
  -- Solve the equations at (launch, settings coordinates) = (Y, m₀).
  have rank : Module.finrank ℝ d.Z = 4 + P.b := (SpectrumTheory.rank hy' hD' d).trans hs
  have ha := g.analytic.comp_of_eq (analytic hy) (at_reference hy Y)
  obtain ⟨k, hk, sub, root⟩ := solve (finrank_coords P) rank ha
    (by rw [comp_apply, at_reference hy, g.zero]) (launch_onto g hy hD) (settings_inj g hy hD')
  -- This solution gives submersive settings...
  have ch := chart hy (by norm_num : (0 : ℝ) < 1/2) 0
  rw [← hk] at ch
  have map := sub.post ch
  -- ...and actual tracking, so agrees with settingsMap.
  obtain ⟨B, h⟩ := fit_track g hy hγ.1
  have ev : ∀ᶠ f in 𝓝 Y, TracksWith B f (decode P Y (k f)) := by
    rw [← hk] at h
    filter_upwards [(tendsto_id.prodMk_nhds sub.analytic.continuousAt).eventually h, root]
      with f ht he using ht he
  constructor
  · refine ⟨B, ?_⟩
    filter_upwards [map.lands, ev] with f ha ht using fits_of_tracks ha ht
  · exact map.congr (ev.mono fun _ ht => ht.tracks.settingsMap_eq.symm)

theorem poseTube (hs : P.Stable) : PoseTube P :=
  fun _ => good_pose hs

end

/-!
## From a pose tube to slice fitting and open basins

If fitting is solved at each pose (`PoseTube`),
there is a whole tube around the compact set of poses where tracking
holds with submersive settings. Next, the transfer arguments:

* change of frame gives fitting near all slices;
* a single visit at a fixed regular restart yields local tracking, openness,
  submersion for H launches;
* such visits characterize the basin; the class is isolated among
  returning profiles.
-/

variable {P : ProfileClass} {f : E} [SpaceTheory] [FlowTheory]

namespace PoseTube

private theorem radius (h : PoseTube P) :
    ∃ δ > 0, ∀ x, Metric.infDist x P.poses < δ → Good P x := by
  have ho : IsOpen {x | Good P x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx => Good.eventually hx
  obtain ⟨δ, hδ, hs⟩ := P.compact.exists_thickening_subset_open ho (fun x => h x)
  exact ⟨δ, hδ, fun _ hx => hs ((Metric.mem_thickening_iff_infDist_lt P.nonempty).mpr hx)⟩

private theorem visits (hf : f ∈ P.basinE) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t > (0 : ℝ), (t : EReal) < life f ∧
      ∃ z, ∃ r > 0, Metric.infDist (restart t z r f) P.poses < δ := by
  obtain ⟨a, ha, B, ht⟩ := hf
  obtain ⟨s, hs, he⟩ := ((eventually_gt_atTop B).and
    (ht.tracks.tendsto.eventually (gt_mem_nhds hδ))).exists
  exact ⟨_, ht.zoom_pos hs, ht.tracks.zoom_lt_life _, _, _, Real.exp_pos _,
    lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (P.F_mem ha.2.2 s)) he⟩

private theorem visits_good (h : PoseTube P) (hf : f ∈ P.basinE) :
    ∃ t > (0 : ℝ), (t : EReal) < life f ∧ ∃ z, ∃ r > 0, Good P (restart t z r f) := by
  obtain ⟨_, hδ, hs⟩ := h.radius
  obtain ⟨t, ht, hl, z, r, hr, h⟩ := visits hf hδ
  exact ⟨t, ht, hl, z, r, hr, hs _ h⟩

/-- Visits characterize the basin; isolation follows from uniqueness. -/
theorem visit [RecognitionTheory] (h : PoseTube P) :
    ∃ δ > 0,
      (∀ f, f ∈ P.basinE ↔ ∃ t ≥ (0 : ℝ), (t : EReal) < life f ∧
        ∃ z, ∃ r > 0, Metric.infDist (restart t z r f) P.poses < δ) ∧
      ∀ (Q : ProfileClass), ∀ y ∈ Q.poses, Metric.infDist y P.poses < δ → Q = P := by
  obtain ⟨δ, hδ, hs⟩ := h.radius
  refine ⟨δ, hδ, fun f => ⟨?_, ?_⟩, ?_⟩
  · intro hf
    obtain ⟨t, ht, h⟩ := visits hf hδ
    exact ⟨t, ht.le, h⟩
  · rintro ⟨t, ht, hl, z, r, hr, hx⟩
    obtain ⟨a, ha, h⟩ := (hs _ hx).basin
    exact ⟨_, P.undo_mem ht hr ha, h.of_restart ht hl hr⟩
  · intro Q y hy hx
    obtain ⟨a, ha, h⟩ := (hs _ hx).basin
    rw [h.unique (Q.returning hy).tracks] at ha
    exact Q.eq_of_mem hy ha.2.2

end PoseTube

variable [RecognitionTheory] [PoseGeometry]

/-- Transfer through a fixed regular restart. This is the local
formula for settings as a submersion (on visited states) composed
with the restart. It gives locally uniform tracking as well. -/
private theorem transfer {t r : ℝ} {z : R3}
    (ht : 0 ≤ t) (hl : (t : EReal) < life f) (hr : 0 < r)
    (h : Good P (restart t z r f)) :
    SubmersiveAt (4 + P.b) P.settings (undo t z r ∘ settingsMap) (restart t z r f) ∧
    ((undo t z r ∘ settingsMap) ∘ restart t z r) =ᶠ[𝓝 f] settingsMap ∧
    ∃ B, ∀ᶠ g in 𝓝 f, Fits P B g := by
  constructor
  · obtain ⟨_, _, iso, eq⟩ := undo_germ ht z hr h.sub.lands.self_of_nhds
    refine (h.sub.post iso).congr ?_
    filter_upwards [h.sub.analytic.continuousAt.eventually eq, h.sub.lands]
      with _ e ha using e ha
  · obtain ⟨B, hb⟩ := h.fits
    have ev : ∀ᶠ g in 𝓝 f, undo t z r (settingsMap (restart t z r g)) = settingsMap g ∧
        Fits P (2 * (B + |log r|)) g := by
      filter_upwards [FlowTheory.eventually_lt_life hl,
        (analytic_restart hl z r).continuousAt.eventually hb] with g hl hg
      have hw := hg.2.of_restart ht hl hr
      exact ⟨hw.tracks.settingsMap_eq.symm, fits_of_tracks (P.undo_mem ht hr hg.1) hw⟩
    obtain ⟨he, hb⟩ := eventually_and.mp ev
    exact ⟨he, _, hb⟩

namespace PoseTube

/-- Change of frame at launch (time zero) is a linear isomorphism;
this propagates fitting in E to every slice. -/
theorem good_slice (h : PoseTube P) {a : Settings} (ha : a ∈ P.settings) :
    Good P (slice a) := by
  rcases a with ⟨T, z, y⟩
  have ht : 0 < T := ha.1
  have hy : y ∈ P.poses := ha.2.2
  let r := sqrt (2*T)
  have hr : 0 < r := by unfold r; positivity
  have fit : Good P (restart 0 z r (slice (T, z, y))) := by
    rw [restart, FlowTheory.S_zero, slice_formula (P.returning hy) ht z,
      translate_translate_neg, dilate_dilate_inv hr.ne']
    exact h _ (P.F_mem hy _)
  have hl : ((0 : ℝ) : EReal) < life (slice (T, z, y)) := by
    rw [EReal.coe_zero]
    exact FlowTheory.life_pos _
  obtain ⟨hs, he, hb⟩ := transfer le_rfl hl hr fit
  refine ⟨hb, (hs.pre (analytic_restart hl z r) ?_).congr he⟩
  rw [restart_zero, (frame z r).hasFDerivAt.fderiv]
  exact (frame_onto z hr).denseRange

theorem regularity (h : PoseTube P) (hf : f ∈ P.basinE) :
    AnalyticAt ℝ settingsMap f ∧ ∃ B, ∀ᶠ g in 𝓝 f, Fits P B g := by
  obtain ⟨t, ht, hl, z, r, hr, fit⟩ := h.visits_good hf
  obtain ⟨hs, he, hb⟩ := transfer ht.le hl hr fit
  exact ⟨(hs.analytic.comp (analytic_restart hl z r)).congr he, hb⟩

theorem open_basinE (h : PoseTube P) : IsOpen P.basinE := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  obtain ⟨_, _, hb⟩ := h.regularity hf
  exact hb.mono fun _ hg => hg.basin

theorem open_basin (h : PoseTube P) : IsOpen P.basin :=
  h.open_basinE.preimage incl.continuous

/-- On H launches, composing with restart preserves submersiveness
by density on the differential. -/
theorem submersion [DenseTheory] (h : PoseTube P) {x : H} (hx : x ∈ P.basin) :
    SubmersiveAt (4 + P.b) P.settings (settingsMap ∘ incl) x := by
  obtain ⟨t, ht, hl, z, r, hr, fit⟩ := h.visits_good hx
  obtain ⟨hs, he, -⟩ := transfer ht.le hl hr fit
  have ha := (analytic_restart hl z r).comp (incl.analyticAt _)
  exact (hs.pre (g := restart t z r ∘ incl) (z := x) ha (dense_restart ht hl z hr)).congr
    (he.comp_tendsto incl.continuous.continuousAt)

end PoseTube

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin
