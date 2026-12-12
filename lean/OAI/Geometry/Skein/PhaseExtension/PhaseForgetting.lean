import OAI.Geometry.Skein.BallDiagrams
import OAI.Geometry.Skein.BallGerm.GaugeDeformation
import OAI.Geometry.Skein.BallGerm.MovingPoints
import OAI.Geometry.Skein.CylinderMovie.PlacementNaturality
import OAI.Geometry.Skein.PhaseExtension.PuncturedSpace

/-!
Exterior phase matching yields bijectivity of phase forgetting on Euclidean movie modules in
dimension four.
-/

namespace OAI.Geometry.Skein.PhaseExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
  OAI.Topology.HermitianLine
open scoped ContDiff

variable {K : BallOperations} {W : Manifold.Collars.OrientedManifold 4}

open RadialCoordinates

def radialFold (x : AmbientSpace) : AmbientSpace := ((1 + (‖x‖ - 1)^2) / ‖x‖) • x

def exteriorInverse (x : AmbientSpace) : AmbientSpace := ((1 + Real.sqrt (‖x‖ - 1)) / ‖x‖) • x

variable {x : AmbientSpace}

lemma radialFold_norm (hx : x ≠ 0) : ‖radialFold x‖ = 1 + (‖x‖ - 1)^2 := by
  rw [radialFold, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _
      (norm_ne_zero_iff.mpr hx)]

lemma radialFold_exteriorInverse (hx : 1 ≤ ‖x‖) : radialFold (exteriorInverse x) = x := by
  have t := zero_lt_one.trans_le hx
  rw [radialFold, exteriorInverse, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ t.ne',
    add_sub_cancel_left,Real.sq_sqrt (by linarith),smul_smul]
  convert one_smul ℝ x using 2
  field_simp
  ring

lemma radialFold_fixesSphere (hx : ‖x‖ = 1) : radialFold x = x := by simp [radialFold, hx]

lemma exteriorInverse_fixesSphere (hx : ‖x‖ = 1) : exteriorInverse x = x := by
  simp [exteriorInverse, hx]

lemma radialFold_smooth (hx : x ≠ 0) :
    SmoothAt (TangleCategory.Euclidean 4) (TangleCategory.Euclidean 4) radialFold x := by
  apply (smoothAt_self_iff dim4 dim4 ..).mpr
  filter_upwards [eventually_ne_nhds hx] with y hy
  have n : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  unfold radialFold
  have h := contDiffAt_norm ℝ (n := ∞) hy
  fun_prop

lemma exteriorInverse_tendsto (hx : ‖x‖ = 1) : Tendsto exteriorInverse (𝓝 x) (𝓝 x) := by
  have n : ‖x‖ ≠ 0 := by rw [hx]; norm_num
  have h : ContinuousAt exteriorInverse x := by unfold exteriorInverse; fun_prop
  simpa [exteriorInverse_fixesSphere hx] using h.tendsto

lemma radialFold_back (L : FramedLink) (hx : x ≠ 0) :
    pullFrame (TangleCategory.Euclidean 4) (B := TangleCategory.Euclidean 4) radialFold L.cone.frame
      x = L.cone.frame x := by
  have e : direction ∘ radialFold = direction := by
    funext v
    by_cases h : v = 0
    · simp [h, radialFold]
    exact dir_smul _ (by positivity)
  have hv : radialFold x ≠ 0 := norm_ne_zero_iff.mp (by rw [radialFold_norm hx]; positivity)
  have d := mfderiv_comp x ((smooth_direction hv).mdifferentiableAt (by simp))
    (show MDifferentiableAt (𝓡 4) (𝓡 4) radialFold x from (radialFold_smooth hx).diff)
  rw [e] at d
  rw [pullFrame_eq, frame_dir L _ hv, frame_dir L _ hx, d,
    show direction (radialFold x) = direction x from congrFun e _]
  rfl

lemma reflect {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {L M : Line Y} {x : X} {f : X → Y} {s : Set Y}
    (covers : 𝓝[s] (f x) ≤ Filter.map f (𝓝 x))
    (p : Line.view univ x (L.pull f) = Line.view univ x (M.pull f)) :
    Line.view s (f x) L = Line.view s (f x) M := by
  apply (L.within_repr s (f x)).symm.trans
  apply (M.within_repr s (f x)).sectionWithinAt_iff_ratio.mpr
  apply Tendsto.mono_left _ covers
  apply tendsto_map'_iff.mpr
  exact Line.SectionAt.continuousAt ((L.pull_within f univ x).trans p) (M.pull_within _ _ _)

lemma exteriorInverse_covers (i : LabeledBall K W) (hx : ‖x‖ = 1) :
    𝓝[i.openingᶜ] (i.c (radialFold x)) ≤ Filter.map (i.c ∘ radialFold) (𝓝 x) := by
  rw [radialFold_fixesSphere hx]
  have m := i.covers (show x ∈ closedDisk 4 by simpa [closedDisk] using hx.le)
  have t : Tendsto (exteriorInverse ∘ i.c.symm) (𝓝 (i.c x)) (𝓝 x) :=
    (exteriorInverse_tendsto hx).comp (by
      have a := (i.c.symm.toOpenPartialHomeomorph.continuousAt (i.c.map_source m)).tendsto
      rwa [show i.c.symm.toOpenPartialHomeomorph (i.c x) = x from i.c.left_inv m] at a)
  intro S h
  filter_upwards [t.eventually (mem_map.mp h) |>.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (i.c.open_target.mem_nhds (i.c.map_source m)),
    self_mem_nhdsWithin] with y hy ty e
  have u : i.c.symm y ∉ disk 4 := fun d => e ⟨_, d, i.c.right_inv ty⟩
  have k : 1 ≤ ‖(i.c.symm y : AmbientSpace)‖ := by simpa [disk] using u
  change i.c (radialFold (exteriorInverse (i.c.symm y))) ∈ S at hy
  rwa [radialFold_exteriorInverse k, show i.c (i.c.symm y) = y from i.c.right_inv ty] at hy

variable {a b : Frame W.toOpenManifold} {i : LabeledBall K W}

/-- Restriction to exterior. -/
lemma exterior_phaseLine_eq (cone : Cone i a) (eq : EqOn a b i.openingᶜ)
    {y : W.X} (m : y ∈ i.openingᶜ)
    (na : RegularFrameAt W.toOpenManifold a y) (nb : RegularFrameAt W.toOpenManifold b y) :
    Line.view i.openingᶜ y (phaseLine W.toOpenManifold a) =
      Line.view i.openingᶜ y (phaseLine W.toOpenManifold b) := by
  by_cases mem : y ∈ i.body
  case neg =>
    apply na.view_congr
    filter_upwards [i.compact_body.isClosed.isOpen_compl.mem_nhds mem]
      with z hz using eq (compl_subset_compl.mpr i.opening_subset hz)
  obtain ⟨x, hx, rfl⟩ := mem
  have r : ‖x‖ = 1 := le_antisymm (by simpa [closedDisk] using hx) (by
    by_contra! h
    exact m ⟨x, by simpa [disk] using h, rfl⟩)
  have n : x ≠ 0 := norm_ne_zero_iff.mp (by rw [r]; norm_num)
  have h :=
    localDiffeoAt_partialDiffeo (A := TangleCategory.Euclidean 4) (B := W.toOpenManifold) i.c
      (i.covers hx)
  let f := i.c ∘ radialFold
  have e : f x = i.c x := congrArg _ (radialFold_fixesSphere r)
  have hs : SmoothAt (TangleCategory.Euclidean 4) W.toOpenManifold f x :=
    SmoothAt.comp (by rw [radialFold_fixesSphere r]; exact h.smoothAt) (radialFold_smooth n)
  have at_x :
      pullFrame (TangleCategory.Euclidean 4) f a x = pullFrame (TangleCategory.Euclidean 4) i.c a
        x := by
    refine ((radialFold_smooth n).pullFrame_comp (by rw [radialFold_fixesSphere r]; exact h.smoothAt) a).symm.trans ?_
    have k := (cone x hx).eq_of_nhds
    exact (pullFrame_mono (b' := i.lbl.boundaryLink.cone.frame)
      (by rw [radialFold_fixesSphere r]; exact k)).trans ((radialFold_back _ n).trans k.symm)
  have ta : f x ∈ TangleCategory.support a → Surjective (pullFrame (TangleCategory.Euclidean 4) f a x) := by
    rw [e, at_x]
    exact fun k => (h.pull na).surjective (h.supp_iff.mpr k)
  have g :
      pullFrame (TangleCategory.Euclidean 4) f a =ᶠ[𝓝 x] pullFrame (TangleCategory.Euclidean 4) f
        b := by
    filter_upwards [eventually_ne_nhds n,
      (radialFold_smooth n).diff.continuousAt.tendsto.eventually
        (i.c.open_source.mem_nhds (by rw [radialFold_fixesSphere r]; exact i.covers hx))]
      with y hy sy
    apply pullFrame_mono
    apply eq
    suffices radialFold y ∉ disk 4 from mt (i.c_opening sy).mp this
    simp [disk, radialFold_norm hy, sq_nonneg]
  rw [← e] at na nb m ⊢
  have tb : f x ∈ TangleCategory.support b → Surjective (pullFrame (TangleCategory.Euclidean 4) f b x) := by
    rw [← g.eq_of_nhds]
    exact fun k => ta (fun h => k ((eq m).symm.trans h))
  exact reflect (f := f) (exteriorInverse_covers i r)
    ((na.phaseLine_pull hs ta g).trans (nb.phaseLine_pull hs tb .rfl).symm)

lemma boundary_embedding (i : LabeledBall K W) :
    ∃ j : UnitSphere → W.X, IsEmbedding j ∧ range j = i.openingᶜ ∩ i.body := by
  have k (x : UnitSphere) : x.val ∈ closedDisk 4 := Metric.sphere_subset_closedBall x.property
  refine ⟨i.c ∘ (Subtype.val : UnitSphere → _), (Continuous.isClosedEmbedding ?_ ?_).isEmbedding,
      ?_⟩
  · exact i.c.toOpenPartialHomeomorph.continuousOn.comp_continuous continuous_subtype_val
      fun x => i.covers (k x)
  · exact fun x y h => Subtype.ext (i.c.injOn (i.covers (k x)) (i.covers (k y)) h)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨mt (i.c_opening (i.covers (k x))).mp ?_, ⟨x, k x, rfl⟩⟩
      exact fun m => (Metric.mem_ball.mp m).ne x.property
    · rintro ⟨n, x, hx, rfl⟩
      exact ⟨⟨x, le_antisymm (Metric.mem_closedBall.mp hx)
        (le_of_not_gt fun g => n ⟨_, g, rfl⟩)⟩, rfl⟩

lemma refit_inside {l} (r : BallEdit i a l) : centers l ⊆ i.opening := by
  cases r with
  | plug L d _ _ =>
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, d.d.interior j ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, rfl⟩
  | reparam j k _ =>
    rintro _ ⟨p, hp, rfl⟩
    rw [List.mem_singleton] at hp
    rw [hp, k.2.1]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩

abbrev addPhase (p : GermDiagram K W) (v : W.X → Circle) : GermDiagram K W :=
  ⟨makeField p.w v, p.labeledGerms⟩

abbrev movieLine (L : W.X → LocalPhases) (p : GermDiagram K W) :=
  line L * phaseLine W.toOpenManifold p.w

variable {p q r : GermDiagram K W} {L : W.X → LocalPhases}

lemma phase_is_section (hp : Admissible .lifted L p) : (movieLine L p).SectionOn p.u p.centersᶜ :=
  fun y hy => Line.SectionAt.within ((hp.phaseCompatible y hy).phased rfl) _

lemma movie_addPhase {h : PhaseMode} {B v} (hp : Admissible h B p)
    (u : (movieLine L p).SectionOn v p.centersᶜ) :
    Admissible .lifted L (addPhase p v) :=
  ⟨hp.fits,hp.distinctCenters,by simp, fun y hy =>
    ⟨(hp.phaseCompatible y hy).regularFrame,by simp,fun _ =>
      u.at_of_mem (finite_centers.isClosed.isOpen_compl.mem_nhds hy)⟩⟩

lemma locallyCompactSpace (W : Manifold.Collars.OrientedManifold 4) : LocallyCompactSpace W.X :=
    letI : LocallyCompactSpace W.atlas.H :=
      W.atlas.toModel.toHomeomorph.isClosedEmbedding.locallyCompactSpace
    ChartedSpace.locallyCompactSpace W.atlas.H W.X

lemma exists_phase (e : W.X ≃ₜ E4) (hp : Admissible .bare 1 p) (Lr : Regular L univ)
    {v} (tail : ∀ᶠ y in cocompact W.X, (movieLine L p).SectionAt v y) :
    ∃ u, Admissible .lifted L (addPhase p u) ∧ u =ᶠ[cocompact W.X] v := by
  let := locallyCompactSpace W
  obtain ⟨u, k, t⟩ := extend_section_from_infinity e finite_centers
    ((Lr.locallyTrivial.mono (subset_univ _)).mul (phaseLine_bundleOn fun y hy => (hp.phaseCompatible y hy).regularFrame)) tail
  exact ⟨u, movie_addPhase hp k, t⟩

lemma movie_boundaryEmbedding (hp : Admissible .lifted L p) (hq : Admissible .lifted L q)
    (cone : Cone i p.w)
    (eq : EqOn p.w q.w i.openingᶜ)
    (dots : p.centers \ i.opening ⊆ q.centers)
    (free : i.openingᶜ ∩ i.body ⊆ q.centersᶜ) :
    ∃ v, Admissible .lifted L (addPhase q v) ∧ EqOn p.field (addPhase q v).field i.openingᶜ := by
  have sub : i.openingᶜ ∩ q.centersᶜ ⊆ p.centersᶜ :=
    fun _ h m => h.2 (dots ⟨m, h.1⟩)
  have wh :
      (phaseLine W.toOpenManifold p.w).EqOn (phaseLine W.toOpenManifold q.w) (i.openingᶜ ∩
          q.centersᶜ) := by
    intro y hy
    let A := phaseLine W.toOpenManifold p.w
    let B := phaseLine W.toOpenManifold q.w
    refine ((A.within_repr _ y).symm.trans
      (show B.SectionWithinAt (A.repr y) _ y from ?_))
    apply Line.SectionWithinAt.mono _ inter_subset_left
    exact (A.within_repr _ y).trans (exterior_phaseLine_eq cone eq hy.1
      (hp.phaseCompatible _ (sub hy)).regularFrame (hq.phaseCompatible _ hy.2).regularFrame)
  let := locallyCompactSpace W
  obtain ⟨j, k, t⟩ := boundary_embedding i
  obtain ⟨v, w, m⟩ := glue_sections i.open_opening.isClosed_compl i.compact_body.isClosed
    (eq_univ_of_forall fun x => (em (x ∈ i.opening)).elim (fun h => .inr (i.opening_subset h)) .inl)
    k t (t.symm ▸ free) (phase_is_section hq)
    (((phase_is_section hp).mono sub).matched ((Line.EqOn.refl _ _).mul wh))
  exact ⟨v, movie_addPhase hq w, fun _ h => Fiber.ext (eq h) (m h).symm⟩

lemma movie_fit {l m} (hp : Admissible .lifted L p) (hq : Admissible .lifted L q)
    (apart : Disjoint i.body (centers (l ++ m)))
    (cone : Cone i p.w) (dots : p.centers \ i.opening ⊆ q.centers)
    (fit : LocalReplacement (addPhase p 1) l i m (addPhase q 1)) :
    ∃ v, Admissible .lifted L (addPhase q v) ∧ LocalReplacement p l i m (addPhase q v) := by
  obtain ⟨eq, n, e, f⟩ := fit
  have free : i.openingᶜ ∩ i.body ⊆ q.centersᶜ := by
    rw [GermDiagram.centers, show q.labeledGerms = _ from e, centers_append, centers_append]
    rw [centers_append] at apart
    rintro x ⟨m,d⟩ ((k|k)|k)
    · exact disjoint_left.mp apart d (.inl k)
    · exact m (refit_inside f k)
    · exact disjoint_left.mp apart d (.inr k)
  obtain ⟨v, hv, vp⟩ := movie_boundaryEmbedding hp hq cone
    (fun _ m => by have t := congrArg Fiber.frame (eq m); exact t) dots free
  exact ⟨v, hv, vp, _, e, f⟩

lemma lift_edit (hp : Admissible .lifted L p) (hq : Admissible .lifted L q)
    (hr : Admissible .lifted L r)
    {kt α β} (edit : Edit (addPhase p 1) kt α β (addPhase q 1) (addPhase r 1)) :
    ∃ v w, Admissible .lifted L (addPhase q v) ∧ Admissible .lifted L (addPhase r w) ∧
      Edit p kt α β (addPhase q v) (addPhase r w) := by
  obtain ⟨d, e⟩ := edit.centers
  obtain ⟨l, m, z, g, x, y, pod, u, t⟩ := edit
  obtain ⟨v, hv, f⟩ := movie_fit (i := labeledBall kt x) hp hq pod.disjointCenters pod.cone d u
  obtain ⟨w, hw, h⟩ := movie_fit (i := labeledBall kt y) hp hr pod.disjointCenters pod.cone e t
  exact ⟨v, w, hv, hw, l, m, z, g, x, y, ⟨pod.labeledGerms, pod.disjointCenters, pod.cone⟩, f, h⟩

lemma lift_swap (hp : Admissible .lifted L p) (hq : Admissible .lifted L q)
    {s} (swap : Swap (addPhase p 1) s (addPhase q 1)) :
    ∃ v, Admissible .lifted L (addPhase q v) ∧ Swap p s (addPhase q v) := by
  have e : p.w = q.w := by have t := congrArg Field.frame swap.1; exact t
  have d : p.centers = q.centers := by
    obtain ⟨l, r, i, j, m, n, -⟩ := swap.2
    rw [GermDiagram.centers, GermDiagram.centers, show p.labeledGerms = _ from m,
        show q.labeledGerms = _ from n]
    simp only [centers_append, centers_cons]
    rw [insert_comm]
  have f := phase_is_section hp
  rw [movieLine, d, e] at f
  exact ⟨_, movie_addPhase hq f, funext fun _ => Fiber.ext (congrFun e _) rfl, swap.2⟩

end

end OAI.Geometry.Skein.PhaseExtension

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
  OAI.Topology.HermitianLine
open scoped ContDiff

variable {K : BallOperations} {W : Manifold.Collars.OrientedManifold 4}

open CylinderMovie
variable {D : BoundaryCondition .lifted W} {B : BoundaryCondition .bare W}

structure PhaseExtension.CompatibleBoundary (D : BoundaryCondition .lifted W)
    (B : BoundaryCondition .bare W) :
    Prop where
  forget_ends {p} : D.ends p → B.ends (makeField p.frame 1)
  phase_at_infinity : ∃ p, D.ends p ∧ ∀ᶠ x in cocompact W.X, CompatibleAt .lifted W.toOpenManifold D.L p univ x

lemma PhaseExtension.CompatibleBoundary.fills (e : W.X ≃ₜ PhaseExtension.E4)
    (h : PhaseExtension.CompatibleBoundary D B) (a : BallGerm.Generator K B) :
    ∃ b : BallGerm.Generator K D, forgetPhasePic b.val = a.val := by
  obtain ⟨p, k, g⟩ := h.phase_at_infinity
  have w : a.val.w =ᶠ[cocompact W.X] p.frame :=
    (B.agreeAtInfinity a.prop.2 (h.forget_ends k)).mono fun _ r => by have x := congrArg Fiber.frame r; exact x
  have t : ∀ᶠ x in cocompact W.X, (PhaseExtension.movieLine D.L a.val).SectionAt p.phase x := by
    obtain ⟨C, c, r⟩ := mem_cocompact.mp w.symm
    filter_upwards [g, c.compl_mem_cocompact] with x m n
    apply (m.phased rfl).trans
    rw [PhaseExtension.movieLine, map_mul, map_mul, m.regularFrame.view_congr (mem_of_superset
      (c.isClosed.isOpen_compl.mem_nhds n) r)]
  have o : B.L = 1 := funext fun _ => B.base.unphased rfl trivial
  obtain ⟨v, hv, vt⟩ := PhaseExtension.exists_phase e (o ▸ a.prop.1) D.base.reg t
  exact ⟨⟨_, hv, D.change k ((w.and vt).mono fun _ r => Fiber.ext r.1.symm r.2.symm)⟩,
    GermDiagram.ext (Field.ext rfl (a.prop.1.bare rfl).symm) rfl⟩

variable {a b c : BallGerm.Generator K D}

lemma PhaseExtension.isotopic_of_same_bare (e : W.X ≃ₜ PhaseExtension.E4)
    (eq : forgetPhasePic a.val = forgetPhasePic b.val) :
    Motion .lifted D.L a.val b.val := by
  let := PhaseExtension.locallyCompactSpace W
  have pins : a.val.labeledGerms = b.val.labeledGerms := by have k := congrArg GermDiagram.labeledGerms eq; exact k
  have w : a.val.w = b.val.w := by have k := congrArg GermDiagram.w eq; exact k
  have v := PhaseExtension.phase_is_section b.prop.1
  rw [GermDiagram.centers, PhaseExtension.movieLine, ← pins, ← w] at v
  have t : b.val.u / a.val.u =ᶠ[cocompact W.X] 1 :=
    (D.agreeAtInfinity b.prop.2 a.prop.2).mono fun _ h => div_eq_one.mpr (congrArg Fiber.phase h)
  obtain ⟨p, hp, g, pt⟩ :=
    PhaseExtension.exists_compact_log e finite_centers (v.continuous
        (PhaseExtension.phase_is_section a.prop.1)) t
  let r (t : ℝ) x := Circle.exp (t * p x)
  have tide : PhaseDeformation .lifted a.val r := by
    refine ⟨by ext; simp [r], ?_, by simp, ?_⟩
    · exact pt.mono fun _ h _ => by simp [r,h]
    intro x n t
    have d := hp.continuousAt (finite_centers.isClosed.isOpen_compl.mem_nhds n)
    exact Circle.exp.continuous.continuousAt.comp
      (continuousAt_fst.mul (d.comp (x := (t, x)) continuousAt_snd))
  refine Motion.of_all _ ?_ ?_ (tide.diagramFamily a.prop.1) ?_
  · rw [tide.start, changePhase_one]
  · exact GermDiagram.ext (Field.ext w (by
      change r 1 * a.val.u = _
      rw [show r 1 = Circle.exp ∘ p by ext; simp [r],g,div_mul_cancel])) pins
  · filter_upwards [tide.small] with x hx t
    refine Fiber.ext rfl ?_
    change r t x * _ = _
    rw [hx, one_mul]

lemma PhaseExtension.lift_isotopy {L p} (m : AmbientMotion .bare L (forgetPhasePic a.val) p) :
    ∃ c : BallGerm.Generator K D, forgetPhasePic c.val = p ∧ Motion .lifted D.L a.val c.val := by
  obtain ⟨f, u, r, s, rfl⟩ := m
  obtain ⟨g, v, t, w⟩ := f.gauge D.base
  have rope : IsotopyGauge .lifted D.L f g := ⟨v, t, w⟩
  obtain ⟨c, -, mo, e, pins⟩ := rope.move a
  refine ⟨c, GermDiagram.ext (Field.ext ?_ ((r.admissible 1).bare rfl).symm) ?_, mo⟩
  · funext y
    obtain ⟨x, rfl⟩ := f.onto 1 y
    apply (place_here (f.e 1) x).cancel.mp
    rw [r.frame, s]
    have k := congrArg Fiber.frame (congrFun e x)
    exact k
  · rw [r.labeledGerms, s]
    exact pins

lemma PhaseExtension.lift_movie_motion [IsotopyAndCompression] (e : W.X ≃ₜ PhaseExtension.E4) {L}
    (m : Motion .bare L (forgetPhasePic a.val) (forgetPhasePic b.val)) :
    Motion .lifted D.L a.val b.val := by
  have aux {p} (m : Relation.ReflTransGen (AmbientMotion .bare L) (forgetPhasePic a.val) p) :
      ∃ c : BallGerm.Generator K D, forgetPhasePic c.val = p ∧ Motion .lifted D.L a.val c.val := by
    induction m with
    | refl => exact ⟨a,rfl,.refl a.prop.1⟩
    | tail _ t ih =>
      obtain ⟨c, rfl, n⟩ := ih
      obtain ⟨d, k, l⟩ := PhaseExtension.lift_isotopy t
      exact ⟨d, k, n.trans l⟩
  obtain ⟨c, k, l⟩ := aux (IsotopyAndCompression.isotopy _ _ _ _ _ _ m)
  exact l.trans (PhaseExtension.isotopic_of_same_bare e k)

lemma PhaseExtension.class_relation_of_bare_swap {s} (e : W.X ≃ₜ PhaseExtension.E4)
    (hs : Swap (forgetPhasePic a.val) s (forgetPhasePic b.val)) :
    classOf a = s • classOf b := by
  obtain ⟨v, hv, f⟩ := PhaseExtension.lift_swap a.prop.1 b.prop.1 hs
  let b' : BallGerm.Generator K D := ⟨_, hv, f.1 ▸ a.prop.2⟩
  have k : classOf a = s • classOf b' := classOf_respectsRelations.swap f
  rw [k, classOf_respectsRelations.motion (PhaseExtension.isotopic_of_same_bare (a := b')
        (b := b) e rfl)]

lemma PhaseExtension.class_relation_of_bare_edit (e : W.X ≃ₜ PhaseExtension.E4) {kt α β}
    (hs : Edit (forgetPhasePic a.val) kt α β (forgetPhasePic b.val) (forgetPhasePic c.val)) :
    classOf a = α • classOf b + β • classOf c := by
  obtain ⟨v, w, hv, hw, f⟩ := PhaseExtension.lift_edit a.prop.1 b.prop.1 c.prop.1 hs
  let b' : BallGerm.Generator K D := ⟨_, hv, D.change a.prop.2 f.tail_eq.1⟩
  let c' : BallGerm.Generator K D := ⟨_, hw, D.change a.prop.2 f.tail_eq.2⟩
  have k : classOf a = α • classOf b' + β • classOf c' := classOf_respectsRelations.edit f
  rw [k, classOf_respectsRelations.motion (PhaseExtension.isotopic_of_same_bare (a := b')
        (b := b) e rfl),
    classOf_respectsRelations.motion (PhaseExtension.isotopic_of_same_bare (a := c') (b := c) e rfl)]

theorem PhaseExtension.forgetPhase_bijective [IsotopyAndCompression] (e : W.X ≃ₜ PhaseExtension.E4)
    (h : PhaseExtension.CompatibleBoundary D B)
    (π : BallGerm.Generator K D → BallGerm.Generator K B) (p : ∀ a, (π a).val =
        forgetPhasePic a.val)
    (q : BallGerm.SkeinModule K D →ₗ[ℂ] BallGerm.SkeinModule K B) (k : ∀ a, q (classOf a) =
        classOf (π a)) :
    Bijective q := by
  choose f t using h.fills (K := K) e
  have g : BallGerm.RespectsRelations (fun a => classOf (f a)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro _ _ m
      exact classOf_respectsRelations.motion (PhaseExtension.lift_movie_motion (L := B.L) e
          (by rwa [t, t]))
    · intro _ _ _ s
      exact PhaseExtension.class_relation_of_bare_swap e (by rwa [t, t])
    · intro _ _ _ kt _ _ d
      exact PhaseExtension.class_relation_of_bare_edit e (kt := kt) (by rwa [t, t, t])
  have l : g.lift ∘ₗ q = LinearMap.id := skeinModule_ext fun a => by
    rw [LinearMap.comp_apply, k, g.lift_classOf, LinearMap.id_apply]
    exact classOf_respectsRelations.motion (PhaseExtension.isotopic_of_same_bare e
        ((t _).trans (p a)))
  have r : q ∘ₗ g.lift = LinearMap.id := skeinModule_ext fun a => by
    rw [LinearMap.comp_apply, g.lift_classOf, k, LinearMap.id_apply]
    exact congrArg classOf (Subtype.ext ((p _).trans (t a)))
  exact ⟨LeftInverse.injective (g := g.lift) (fun x => LinearMap.congr_fun l x),
    fun y => ⟨g.lift y, LinearMap.congr_fun r y⟩⟩

variable {M : Manifold.Collars.CollaredPiece 2}

def PhaseExtension.movieSpaceEquiv (e : M.inside.X ≃ₜ (TangleCategory.Euclidean 3).X) :
    (CylinderMovie.cylinder M).X ≃ₜ E4 :=
  let t : ℝ ≃ₜ OpenUnit := by
    have eq : Ioo (0:ℝ) 1 = Metric.ball (1/2) (1/2) := by rw [Real.ball_eq_Ioo]; norm_num
    change ℝ ≃ₜ Ioo (0 : ℝ) 1
    rw [eq]
    exact Hc.ball _ _ (by norm_num)
  have k : Module.finrank ℝ (Skein.Euclidean 3 × ℝ) = Module.finrank ℝ E4 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self, PhaseExtension.dim4]
  (e.prodCongr t.symm).trans (ContinuousLinearEquiv.ofFinrankEq k).toHomeomorph

variable [HasMovieOperations] {s : Background .lifted M}

lemma PhaseExtension.compatibleBoundary_strip (K : BallOperations) (x y : DecoratedTangle s) :
    PhaseExtension.CompatibleBoundary (strip x y) (strip x.forget y.forget) := by
  let p : Field (Ambient M) := fun z => if z.2 < midTime then still x z else still y z
  have l z (m : z.2 < midTime) : p z = still x z := ite_eq_left m
  have r z (m : midTime < z.2) : p z = still y z := ite_eq_right m.not_gt
  have fringe : EndCondition x y p := by
    refine ⟨eventually_startFilter.mpr ⟨midTime, fun _ h _ => l _ h⟩,
      eventually_endFilter.mpr ⟨midTime, fun _ h _ => r _ h⟩, ?_⟩
    filter_upwards [y.agree x] with z h t
    dsimp [p]
    split
    · rfl
    exact gaugePull_mono h
  have g (v : DecoratedTangle s) (z) :
      CompatibleAt .lifted (Ambient M) (ambientWeight s) (still v) univ z :=
    (idle K v).property.1.phaseCompatible _ (by change z ∉ centers (K := K) []; simp [centers])
  refine ⟨fun w => EndCondition.forgetPhase w, p, fringe, three_ends.mpr ⟨?_, ?_, ?_⟩⟩
  · refine eventually_startFilter.mpr ⟨midTime, fun _ h _ =>
      (g x _).congr trivial .rfl ?_⟩
    filter_upwards [continuousAt_snd.eventually (gt_mem_nhds h)] with z m using (l z m).symm
  · refine eventually_endFilter.mpr ⟨midTime, fun _ h _ =>
      (g y _).congr trivial .rfl ?_⟩
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds h)] with z m using (r z m).symm
  · obtain ⟨C, c, h⟩ := mem_cocompact.mp fringe.off
    filter_upwards [c.compl_mem_cocompact] with q n t
    refine (g x _).congr trivial .rfl ?_
    filter_upwards [continuousAt_fst.eventually
      (c.isClosed.isOpen_compl.mem_nhds n)] with z m using (h m _).symm

variable [IsotopyAndCompression]

theorem PhaseExtension.forgetMovie_bijective (e : M.inside.X ≃ₜ (TangleCategory.Euclidean 3).X)
    (x y : DecoratedTangle s) : Bijective (forgetMap K x y) :=
  PhaseExtension.forgetPhase_bijective (PhaseExtension.movieSpaceEquiv e)
    (PhaseExtension.compatibleBoundary_strip K x y) forgetPhaseMovie (fun _ => rfl) _ forgetMap_classOf

theorem CylinderMovie.CylinderModels.phaseForgetful_ff (k : CylinderModels K)
    (e : M.inside.X ≃ₜ (TangleCategory.Euclidean 3).X)
    (x y : DecoratedTangle s) : Bijective ((k.phaseForgetful .lifted).map (x := x) (y := y)) :=
  k.phaseForgetful_ff_iff x y |>.mpr (PhaseExtension.forgetMovie_bijective e x y)

end

end OAI.Geometry.Skein
