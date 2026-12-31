module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Pose
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TrackingGraph
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.AnalyticEquations
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Realization and meagreness via finite-dimensional corrections

Paper V Theorem 7.7 up to the stable case.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin

open Filter Function Set Topology

/-!
## Cutting analytic zero sets

Two applications of analytic implicit functions for Theorem 7.7. At a nonsingular
zero one can preserve the equation by adjusting a nearby point in a
finite-dimensional set of directions. This allows realizing zeros on
dense subspaces. It also proves meagreness when the number of directions
needed exceeds the number of auxiliary variables.
-/

section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

variable [CompleteSpace X]

theorem correction {F : X → Z} {x : X}
    (ha : AnalyticAt ℝ F x) (hz : F x = 0) (i : Y →L[ℝ] X)
    (hs : Surjective ((fderiv ℝ F x).comp i)) :
    ∃ (J : Z →L[ℝ] Y) (g : X → Z), g x = 0 ∧ AnalyticAt ℝ g x ∧
      (∀ᶠ u in 𝓝 x, F (u + i (J (g u))) = 0) ∧
      (∀ᶠ p in 𝓝 (x, 0), F (p.1 + i (J p.2)) = 0 → g p.1 = p.2) := by
  obtain ⟨J, hJ⟩ :=
    ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  let G (p : X × Z) := F (p.1 + i (J p.2))
  have hg : AnalyticAt ℝ G (x, 0) := .comp (f := fun p : X × Z => p.1 + i (J p.2))
    (by simpa) (analyticAt_fst.add (((i.comp J).analyticAt _).comp analyticAt_snd))
  have d : HasFDerivAt (fun z => G (x, z)) (.id ℝ Z) 0 := by
    have h : HasFDerivAt F (fderiv ℝ F x) (x + (i.comp J) 0) := by
      simpa using ha.differentiableAt.hasFDerivAt
    exact (h.comp 0 ((i.comp J).hasFDerivAt.const_add x)).congr_fderiv
      (by ext z; exact hJ z)
  obtain ⟨g, h1, h2, h3, h4, -⟩ :=
    analytic_solve hg (by simpa [G]) (by rw [d.fderiv]; exact bijective_id)
  exact ⟨J, g, h1, h2, h3, h4.mono fun _ h => h.mp⟩

/-- A regular zero is approached by zeros on a dense subspace. -/
theorem zero_dense {F : X → Z} {x : X}
    (ha : AnalyticAt ℝ F x) (hz : F x = 0) (hs : Surjective (fderiv ℝ F x))
    {i : Y →L[ℝ] X} (hi : DenseRange i) {P : X → Prop} (hp : ∀ᶠ u in 𝓝 x, P u) :
    ∃ y, P (i y) ∧ F (i y) = 0 := by
  obtain ⟨J, g, hg, ga, h, -⟩ := correction ha hz i (surjective_comp_dense hs hi)
  have c : Tendsto (fun u => u + i (J (g u))) (𝓝 x) (𝓝 x) := by
    simpa [hg] using tendsto_id.add (((i.comp J).continuous.tendsto _).comp ga.continuousAt)
  obtain ⟨_, ok, y, rfl⟩ := mem_closure_iff_nhds.mp (hi x) _ ((c.eventually hp).and h)
  exact ⟨y + J (g (i y)), by rw [map_add]; exact ok⟩

open Metric

variable [FiniteDimensional ℝ Y]

/-- One local graph restriction suffices near the reference zero. -/
theorem local_projection (hd : Module.finrank ℝ Y < Module.finrank ℝ Z)
    {F : X × Y → Z} {x : X} {y : Y}
    (ha : AnalyticAt ℝ F (x, y)) (hz : F (x, y) = 0)
    (hs : Surjective (fderiv ℝ (fun u => F (u, y)) x)) :
    ∃ S : Set X, IsMeagre S ∧ ∀ᶠ p in 𝓝 (x, y), F p = 0 → p.1 ∈ S := by
  rw [partial_left ha] at hs
  obtain ⟨J, g, -, hg, -, H⟩ := correction ha hz _ hs
  -- On a closed box.
  replace H : ∀ᶠ p in 𝓝 ((x, y), (0 : Z)), AnalyticAt ℝ F p.1 ∧ AnalyticAt ℝ g p.1 ∧
      (F (p.1.1 + J p.2, p.1.2) = 0 → g p.1 = p.2) := by
    filter_upwards [continuous_fst.continuousAt.eventually ha.eventually_analyticAt,
      continuous_fst.continuousAt.eventually hg.eventually_analyticAt, H]
    rintro ⟨⟨u, v⟩, z⟩ h₁ h₂ h₃
    exact ⟨h₁, h₂, by simpa using h₃⟩
  obtain ⟨r, hr, box⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp H
  let A := closedBall x r
  let B := closedBall y r
  have := FiniteDimensional.proper_real Y
  have h0 : (0 : Z) ∈ closedBall (0 : Z) r := mem_closedBall_self hr.le
  have mem {u v z} (hu : u ∈ A) (hv : v ∈ B) (hz : z ∈ closedBall (0 : Z) r) :
      ((u, v), z) ∈ closedBall ((x, y), (0 : Z)) r := by
    rw [mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    exact max_le (max_le hu hv) hz
  let S := {u ∈ A | ∃ v ∈ B, F (u, v) = 0}
  -- Its projected zero set is closed by compactness in the Y variable.
  have hS : IsClosed S := by
    rw [isClosed_iff_frequently]
    intro u h
    have hu : u ∈ A :=
      isClosed_iff_frequently.mp isClosed_closedBall u (h.mono fun _ hu => hu.1)
    refine ⟨hu, ?_⟩
    by_contra! hn
    have ev : ∀ᶠ u' in 𝓝 u, ∀ v ∈ B, F (u', v) ≠ 0 :=
      (isCompact_closedBall y r).eventually_forall_of_forall_eventually fun v hv =>
        (box (mem hu hv h0)).1.continuousAt.eventually_ne (hn v hv)
    obtain ⟨_, ⟨_, v, hv, hz⟩, hne⟩ := (h.and_eventually ev).exists
    exact hne v hv hz
  refine ⟨S, IsNowhereDense.isMeagre (hS.isNowhereDense_iff.mpr ?_), ?_⟩
  · rw [eq_empty_iff_forall_notMem]
    intro u hu
    have huA := (interior_subset hu).1
    -- Through an interior point, *every* small correction would
    -- hit a zero for some choice of Y parameter.
    have im : (fun v => g (u, v)) '' B ∈ 𝓝 (0 : Z) := by
      have c : Tendsto (fun z => u + J z) (𝓝 0) (𝓝 u) := by
        simpa using (J.continuous.tendsto 0).const_add u
      filter_upwards [c (mem_interior_iff_mem_nhds.mp hu), closedBall_mem_nhds (0 : Z) hr]
      rintro z ⟨-, v, hv, hz⟩ hm
      exact ⟨v, hv, (box (mem huA hv hm)).2.2 hz⟩
    -- But this is impossible by dimension.
    have smooth : ContDiffOn ℝ 1 (fun v => g (u, v)) B := fun v hv =>
      ((box (mem huA hv h0)).2.1.comp (f := fun v => (u, v))
        (by fun_prop)).contDiffAt.contDiffWithinAt
    have small := (smooth.differentiableOn (by simp)).dimH_image_le
    rw [Real.dimH_of_mem_nhds im, Real.dimH_of_mem_nhds (closedBall_mem_nhds y hr)] at small
    exact hd.not_ge (Nat.cast_le.mp small)
  · filter_upwards [prod_mem_nhds (closedBall_mem_nhds x hr) (closedBall_mem_nhds y hr)]
      with p hp h using ⟨hp.1, _, hp.2, h⟩

/-- With fewer parameters `Y` than constraints `Z`, the set of inputs
that can hit a transverse zero is meagre. -/
theorem meagre_projection [SecondCountableTopology X]
    (hd : Module.finrank ℝ Y < Module.finrank ℝ Z) (F : X × Y → Z) :
    IsMeagre {x | ∃ y, AnalyticAt ℝ F (x, y) ∧ F (x, y) = 0 ∧
      Surjective (fderiv ℝ (fun u => F (u, y)) x)} := by
  let W := {p | AnalyticAt ℝ F p ∧ F p = 0 ∧ Surjective (fderiv ℝ (fun u => F (u, p.2)) p.1)}
  choose S hs h using fun p : W => local_projection hd p.2.1 p.2.2.1 p.2.2.2
  have lind : IsLindelof W := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨t, ht, cov⟩ := lind.elim_nhds_subcover'
    (fun p hp => {q | F q = 0 → q.1 ∈ S ⟨p, hp⟩}) (fun p hp => h ⟨p, hp⟩)
  refine (isMeagre_biUnion ht (fun i _ => hs i)).mono ?_
  rintro x ⟨y, hp⟩
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (cov (show (x, y) ∈ W from hp))
  exact mem_biUnion hi (h hp.2.1)

end

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Real (exp sqrt log)

/-!
## Realization of arbitrary settings

Paper V Theorem 7.7, first assertion. No stability assumption.
Apply `zero_dense` to the tracking graph equations centered at a pose,
with the pose fixed. This finds a tracking launch on any dense
subspace of E. By changing frame (also on the subspace), we can
so realize arbitrary settings by smooth compactly supported launches.
-/

section

variable [SpaceTheory] [FlowTheory] [SpectrumTheory] [TrackingGraphTheory]

theorem centered {P : ProfileClass} {y : E} (hy : y ∈ P.poses)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {i : X →L[ℝ] E} (hi : DenseRange i) : ∃ f, Tracks (i f) (1/2, 0, y) := by
  obtain ⟨D, R, hD, -⟩ := (P.returning hy).exists_return
  obtain ⟨d⟩ := SpectrumTheory.split hy hD .all
  obtain ⟨γ, -, hγ⟩ := exists_allowed d D zero_lt_one
  obtain ⟨g⟩ := TrackingGraphTheory.graph hy hD d hγ
  obtain ⟨B, ht⟩ := g.tracks hγ.1
  have a : AnalyticAt ℝ (fun x => (x, y)) y := analyticAt_id.prod analyticAt_const
  obtain ⟨f, mem, zero⟩ := zero_dense (g.analytic.comp_of_eq a rfl) g.zero g.onto hi
    (a.continuousAt.eventually ht)
  exact ⟨f, B, mem hy zero⟩

variable [RecognitionTheory]

public theorem realize (P : ProfileClass) {a : Settings} (ha : a ∈ P.settings) :
    ∃ f ∈ P.basin, H.IsTest f ∧ settingsMap (incl f) = a := by
  rcases a with ⟨T, z, y⟩
  have hy : y ∈ P.poses := ha.2.2
  let r := sqrt (2*T)
  have ht : 0 < 2*T := mul_pos zero_lt_two ha.1
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  -- In normalized frame use the transformed space of test launches,
  -- so we can conclude directly with a test launch in original frame.
  obtain ⟨M, hM⟩ := SpaceTheory.exists_testSub
  have dense : DenseRange M.subtypeL :=
    SpaceTheory.dense_test.mono (fun f hf => ⟨⟨f, (hM f).mpr hf⟩, rfl⟩)
  have hd : DenseRange ((frame z r).comp (incl.comp M.subtypeL)) :=
    (frame_onto z hr).denseRange.comp
      (SpaceTheory.denseRange_incl.comp dense incl.continuous) (frame z r).continuous
  obtain ⟨f, tracks⟩ := centered (P.F_mem hy (-log r)) hd
  have h : Tracks (restart 0 z r (incl f)) (1/2, 0, F (-log r) y) := by
    rw [restart_zero]
    exact tracks
  have hu : undo 0 z r (1/2, 0, F (-log r) y) = (T, z, y) := by
    simp [undo, (P.returning hy).F_F_neg, show r^2 = 2*T from Real.sq_sqrt ht.le]
    ring
  have hl : ((0 : ℝ) : EReal) < life (incl f) := by
    rw [EReal.coe_zero]; exact FlowTheory.life_pos _
  have h' := h.of_restart le_rfl hl hr
  rw [hu] at h'
  exact ⟨f, ⟨_, ha, h'⟩, (hM f).mp f.property, h'.settingsMap_eq⟩

public theorem nonempty (P : ProfileClass) : P.basin.Nonempty := by
  obtain ⟨y, hy⟩ := P.nonempty
  obtain ⟨f, hf, -⟩ := realize P (a := (1, 0, y)) ⟨Set.mem_Ioi.mpr zero_lt_one, trivial, hy⟩
  exact ⟨f, hf⟩

end

/-!
## Meagreness of a positive-q basin

Paper V Theorem 7.7, second assertion. We allow arbitrarily slow
exponential tracking and take integer observation times arbitrarily
late. For any one graph and observation time, with the number of
constraints exceeding the number of settings, even allowing all
settings (in the chart), only a meagre set of launches can satisfy
the equations at regular pairs.

Given a tracking constant B, take graphs at rates less than 1/B.
Finitely many graph neighborhoods cover the poses; every launch with
this tracking constant is captured by one of the systems (meagre
possibilities even accounting for all the integer times). To keep
track of the finite unions and countable unions we use the residual
filter. Since we can choose the graph rates separately at each pose
we don't need to transport a fixed rate over the pose class.
-/

open Spectral

variable [SpaceTheory] [FlowTheory] [DenseTheory] {P : ProfileClass}

section
variable {M : E →L[ℝ] E} {d : Split M .all} {y : E} {γ : ℝ}

/-- For one graph, even allowing all integer observation times and
all settings, a generic launch cannot hit a regular zero. -/
theorem avoid (g : TrackingGraph P y d γ) (hd : 4 + P.b < d.rank) :
    ∀ᶠ f in residual H, ∀ (n : ℕ) (m : Coords P),
      let p := sample P n y (incl f, m)
      let t : ℝ := m.1 - exp (-(n : ℝ))^2/2
      0 < t → (t : EReal) < life (incl f) →
      AnalyticAt ℝ (P.orbit y) m.2.2 →
      AnalyticAt ℝ g.eqns p →
      Surjective (fderiv ℝ (fun x => g.eqns (x, p.2)) p.1) →
      g.eqns p ≠ 0 := by
  rw [eventually_countable_forall]
  intro n
  let equations (p : H × Coords P) := g.eqns (sample P n y (incl p.1, p.2))
  have dim : Module.finrank ℝ (Coords P) < Module.finrank ℝ d.Z := by
    rw [finrank_coords]
    exact hd
  filter_upwards [meagre_projection dim equations]
  intro f hf m p t ht hl ho ha hs he
  refine hf ⟨m, ?_, he, ?_⟩
  · -- Joint analytic dependence.
    have sa := analytic_sample ht hl ho
    let j (p : H × Coords P) := (incl p.1, p.2)
    exact (ha.comp_of_eq sa rfl).comp (f := j) (x := (f, m))
      (((incl.analyticAt _).comp analyticAt_fst).prod analyticAt_snd)
  · -- Dense derivative of observation gives onto derivative.
    let r := exp (-(n : ℝ))
    let observe := restart t m.2.1 r ∘ incl
    have hx : AnalyticAt ℝ observe f := (analytic_restart hl _ _).comp (incl.analyticAt _)
    have ha₁ : AnalyticAt ℝ (fun x => g.eqns (x, p.2)) (observe f) :=
      ha.comp (f := fun x => (x, p.2)) (analyticAt_id.prod analyticAt_const)
    change Surjective (fderiv ℝ ((fun x => g.eqns (x, p.2)) ∘ observe) f)
    rw [fderiv_comp f ha₁.differentiableAt hx.differentiableAt]
    exact surjective_comp_dense hs (dense_restart ht hl _ (Real.exp_pos _))

open PoseGeometry

/-- Apply avoidance near a given observed pose, at sufficiently late
integer times. Uniformity is expressed by the product filter. -/
theorem local_exclusion [PoseGeometry] (hy : y ∈ P.poses)
    (g : TrackingGraph P y d γ) (hd : 4 + P.b < d.rank)
    {B : ℝ} (hB : 0 < B) (hγ : γ ≤ 1 / B) :
    ∀ᶠ p in ((residual H ×ˢ (atTop : Filter ℕ)) ×ˢ 𝓝 y),
      ∀ a ∈ P.settings, F p.1.2 a.2.2 = p.2 → ¬ TracksWith B (incl p.1.1) a := by
  -- A graph neighborhood where capture holds.
  obtain ⟨ε, hε, capture⟩ := g.converse
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp
    ((g.analytic.eventually_analyticAt.and g.eventually_onto).and capture)
  -- Times late enough, and observed poses in a chart.
  have late : ∀ᶠ n : ℕ in atTop, B < n ∧ B * exp (-(n : ℝ) / B) < min ε (r/2) :=
    tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop B).and
      ((tendsto_decay hB).eventually (gt_mem_nhds (by positivity))))
  have coord : Tendsto (P.coord y) (𝓝 y) (𝓝 0) := by
    simpa only [ContinuousAt, coord_self hy] using (coord_analytic hy).continuousAt
  have near := ((coord.eventually (orbit_analytic hy).eventually_analyticAt).and
    (eventually_nhdsWithin_iff.mp (orbit_coord hy))).and
    (show ∀ᶠ z in 𝓝 y, dist z y < r/2 from Metric.ball_mem_nhds _ (by positivity))
  -- Take these restrictions together with the residual one.
  filter_upwards [((avoid g hd).prod_mk late).prod_mk near]
  rintro ⟨⟨f, n⟩, z⟩
  dsimp only
  rintro ⟨⟨hf, hn, he⟩, ⟨ho, hc⟩, hz⟩ a ha rfl ht
  let z := F n a.2.2
  -- Capture a putative tracking trajectory.
  let x := zoom n (incl f) a.1 a.2.1
  have zmem : z ∈ P.poses := P.F_mem ha.2.2 n
  have small : dist x z < r/2 :=
    (ht.bound _ hn.le).trans_lt (lt_min_iff.mp he).2
  obtain ⟨⟨ha, hs⟩, heq⟩ := ball (y := (x, z)) (by
    rw [Prod.dist_eq]
    exact max_lt ((dist_triangle x z y).trans_lt (by linarith)) (by linarith))
  have zero := heq zmem (ht.shadows hn.le hγ (lt_min_iff.mp he).1.le)
  let m := (a.1, a.2.1, P.coord y z)
  have hm : sample P n y (incl f, m) = (x, z) := Prod.ext rfl (hc zmem)
  have no := hf n m (ht.zoom_pos hn) (ht.tracks.zoom_lt_life n) ho
  rw [hm] at no
  exact no ha hs zero

end

variable [SpectrumTheory] [PoseGeometry] [TrackingGraphTheory]

theorem exclusion (hd : 4 + P.b < P.N) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ f in residual H, ∀ a ∈ P.settings, ¬ TracksWith B (incl f) a := by
  have uniform : ∀ᶠ p in ((residual H ×ˢ (atTop : Filter ℕ)) ×ˢ 𝓝ˢ P.poses),
      ∀ a ∈ P.settings, F p.1.2 a.2.2 = p.2 → ¬ TracksWith B (incl p.1.1) a := by
    -- Compactness (finite subcover).
    rw [P.compact.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro y hy
    obtain ⟨D, R, hD, -⟩ := (P.returning hy).exists_return
    obtain ⟨d⟩ := SpectrumTheory.split hy hD .all
    obtain ⟨γ, hγ, allowed⟩ := exists_allowed d D (by positivity : 0 < 1/B)
    obtain ⟨g⟩ := TrackingGraphTheory.graph hy hD d allowed
    exact local_exclusion hy g (by rw [SpectrumTheory.rank hy hD d]; exact hd) hB hγ.le
  filter_upwards [uniform.curry.curry] with f hf a ha
  obtain ⟨n, hn⟩ := hf.exists
  exact hn.self_of_nhdsSet _ (P.F_mem ha.2.2 n) a ha rfl

public theorem meagre (hd : 4 + P.b < P.N) : IsMeagre P.basin := by
  have allB : ∀ᶠ f in residual H,
      ∀ (n : ℕ), ∀ a ∈ P.settings, ¬ TracksWith (n+1) (incl f) a :=
    eventually_countable_forall.mpr fun n => exclusion hd (by positivity)
  filter_upwards [allB]
  rintro f hf ⟨a, ha, B, ht⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact hf n a ha (ht.mono (by linarith))

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin
