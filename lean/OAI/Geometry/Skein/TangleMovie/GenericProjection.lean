import OAI.Geometry.Skein.TangleMovie.ElementaryTiles
import OAI.Geometry.Skein.TangleMovie.ProjectionTests

/-!
Perturb time to give distinct nondegenerate critical values, then perturb the planar projection to
separate the movie events.
-/

/-! ## Morse time -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module

section
variable {A : PerturbationRegion} {W : FramedSurface} {p : SpaceTime}

lemma RegularOutside.fold_mem (h : RegularOutside W A) (u : p ∈ W.support) (v : p.1 ∈ A.times)
    (x : HorizontalCritical W p) : p ∈ A.region :=
  ⟨v, by_contra fun e => regularFiber_params (h.regular_seam _ e _ (Ioo_subset_Icc_self
    (A.times_subset v))) |>.1 _ u x⟩

lemma RegularOutside.coincidence_mem {q : SpaceTime} (h : RegularOutside W A) (u : p ∈ W.support)
    (d : q ∈ W.support) (v : p.1 ∈ A.times)
    (x : Coincide p q) : p ∈ A.region :=
  ⟨v, by_contra fun e => x.coordinates.2.1 (regularFiber_params (h.regular_seam (dx p) e _
          (Ioo_subset_Icc_self
    (A.times_subset v))) |>.2 u (show (p.1, dx p, q.2.2) ∈ W.support from
      (x.coordinates.1.symm ▸ d)) x.coordinates.2.2)⟩

lemma RegularOutside.timeCritical_mem (h : RegularOutside W A) (u : p ∈ W.slab A.a A.b)
    (x : TimeCritical (W.conormal p)) :
    p ∈ A.region :=
  let r:projectedTangent (W.conormal p)=0:=by rw [projectedTangent,sliceTangent_eq_zero x,map_zero]
  h.fold_mem u.2 (by_contra fun z => projectedTangent_ne_zero (h.regular_slice _ u.1 z)
    (p := p) ⟨u.2, rfl⟩ r) (congrArg Prod.fst r)

lemma valid_single {C : Set (GenericProjection.SurfaceChart W)}
    {c : GenericProjection.SurfaceChart W} {v : TransversePlane}
    (h : c ∈ C ∧ v ∈ c.domain ∧ c.parametrization v ∈ A.region) :
    JetTest.ValidPoints A C ![v] ![c]:=⟨by intro i; fin_cases i; exact h,
  fun i j _ => Subsingleton.elim ..⟩

lemma valid_pair {C : Set (GenericProjection.SurfaceChart W)}
    {c d : GenericProjection.SurfaceChart W} {v u : TransversePlane}
    (h : c ∈ C ∧ v ∈ c.domain ∧ c.parametrization v ∈ A.region)
    (e : d ∈ C ∧ u ∈ d.domain ∧ d.parametrization u ∈ A.region)
    (m : c.parametrization v ≠ d.parametrization u) :
    JetTest.ValidPoints A C ![v, u] ![c, d] :=
  ⟨by intro i; fin_cases i; exact h; exact e,by
    intro i j h; fin_cases i <;> fin_cases j;exacts [rfl, (m h).elim, (m h.symm).elim, rfl]⟩

end

private def timeGradient : JetTest 1 ℝ TransversePlane TransversePlane where
  points w := ![w]
  condition _ y := ((y 0).2.1, (y 0).2.2.1)

private def coincidentCriticalValues :
    JetTest 2 ℝ (TransversePlane×TransversePlane) (TransversePlane×TransversePlane×ℝ) where
  points w := ![w.1, w.2]
  condition _ y := (((y 0).2.1, (y 0).2.2.1),
    ((y 1).2.1, (y 1).2.2.1), (y 0).1-(y 1).1)

variable {W : FramedSurface} {A : PerturbationRegion} {C : Set (GenericProjection.SurfaceChart W)}

private lemma generic_time_tests :
    AlmostEveryPerturbation A dt C (fun _ D => timeGradient.Transverse A dt D ∧
        coincidentCriticalValues.AvoidsZero A dt D) := by
  apply AlmostEveryPerturbation.and
  · apply JetTest.Regular.generic_transverse (t := timeGradient)
    · refine ⟨by decide, ?_, ?_, ?_⟩
      · intro i;fin_cases i;exact contDiff_id
      · dsimp [timeGradient, uncurry];fun_prop
      intro _ w
      exact ⟨![(0, w.1, w.2, 0, 0)], fun _ _ => rfl⟩
    · simp
  apply JetTest.Regular.generic_avoidance (t := coincidentCriticalValues)
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · intro i; fin_cases i; exact contDiff_fst; exact contDiff_snd
    · dsimp [coincidentCriticalValues, uncurry];fun_prop
    intro _ w
    refine ⟨![(w.2.2, w.1.1, w.1.2, 0, 0), (0, w.2.1.1, w.2.1.2, 0, 0)], fun r y => ?_⟩
    ext <;> simp [coincidentCriticalValues, Matrix.vecHead, Matrix.vecTail];ring
  simp [TransversePlane, finrank_prod]

def timeCriticalPoints (W:FramedSurface) (A:PerturbationRegion) := {p∈W.slab A.a A.b | TimeCritical (W.conormal p)}

structure MorseTime (W : FramedSurface) (A : PerturbationRegion) : Prop where
  hessian_injective (p : SpaceTime) (u : p ∈ timeCriticalPoints W A) :
    ∃ (c : GenericProjection.SurfaceChart W) (w : TransversePlane), w ∈ c.domain ∧ c.parametrization w = p ∧
      Injective (fderiv ℝ (partials c.time) w)
  distinct_values : InjOn Prod.fst (timeCriticalPoints W A)

lemma MorseTime.countable_criticalPoints (z : MorseTime W A) : (timeCriticalPoints W A).Countable :=
  countable_of_isolated fun p e =>
    (isolated_of_morse e.2 (z.hessian_injective p e)).mono fun _ d i => d i.1.2 i.2

private lemma morseTime_of_tests
    (h : RegularOutside W A) (y : ∀p ∈ timeCriticalPoints W A, ∃ c ∈ C, SurfaceChart.Contains c p)
    (v : timeGradient.Transverse A dt C ∧ coincidentCriticalValues.AvoidsZero A dt C) :
    MorseTime W A := by
  constructor
  · intro p u
    obtain ⟨c, b, w, e, rfl⟩ := y _ u
    exact ⟨_, _, e, rfl, v.1 ![c] w (valid_single ⟨b, e, h.timeCritical_mem u.1 u.2⟩)
      ((timeCritical_iff_partials c e).mp u.2)⟩

  intro p u q i t
  obtain ⟨c, b, w, e, rfl⟩ := y _ u
  obtain ⟨d, z, r, k, rfl⟩ := y _ i
  exact by_contra fun m => v.2 ![c, d] (w, r)
    (valid_pair ⟨b, e, h.timeCritical_mem u.1 u.2⟩ ⟨z, k, h.timeCritical_mem i.1 i.2⟩ m)
      (Prod.ext ((timeCritical_iff_partials c e).mp u.2)
        (Prod.ext ((timeCritical_iff_partials d k).mp i.2)
          (show c.time w - d.time r = 0 from sub_eq_zero.mpr t)))

private abbrev timeInclusion : ℝ→L[ℝ]SpaceTime := .inl ℝ ℝ Space

def movingLocus (W : FramedSurface) (A : PerturbationRegion) : Set SpaceTime := W.support ∩ A.region

lemma RegularOutside.regularPoint {p : SpaceTime} (h : RegularOutside W A)
    (e : p ∈ movingLocus W A) :
    RegularPoint W p :=
  GenericProjection.regularPoint ((RegularMovie.regularSlab h.movie) _
      (Ioo_subset_Icc_self (A.times_subset e.2.1))) e.1

lemma SupportedIsotopy.pushChart_contains {f : ℝ→SpaceTime→SpaceTime} (r : SupportedIsotopy A f)
    (c : GenericProjection.SurfaceChart W) {p}
    (e : c.Contains p) : (r.pushChart c).Contains (f 1 p) :=
  let ⟨_, u, v⟩ := e; ⟨_, u, congrArg (f 1) v⟩

theorem exists_morseTime (h : RegularOutside W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f),
      MorseTime (r.imageSurface W) A := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (movingLocus W A) false (fun _ => h.regularPoint)
    (by intros; contradiction)

  obtain ⟨f, r, q, _⟩ :=
    generic_time_tests.exists_isotopy h u.countable u.linear (j := timeInclusion) fun _ => rfl
  have y := r.inverse.regularOutside h 1
  refine ⟨_, r, morseTime_of_tests y ?_ q⟩
  intro p e
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  obtain ⟨c, w, j⟩ := u.covers p
    ⟨(r.mem_imageSurface _).mp e.1.2, (r.mem_region_iff _ _).mp (y.timeCritical_mem e.1 e.2)⟩
  exact ⟨_, mem_image_of_mem _ w, r.pushChart_contains _ j⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Module Multijet

variable {W : FramedSurface} {A : PerturbationRegion}

abbrev regularLocus (W:FramedSurface) (A:PerturbationRegion) := {p∈movingLocus W A | ¬ TimeCritical (W.conormal p)}

structure GenericAtlas (A : PerturbationRegion) {W : FramedSurface}
    (C : Set (GenericProjection.SurfaceChart W))
    extends MorseTime W A, Multijet.TransverseEvents A C, Multijet.AvoidsDegeneracies A C where
  regularOutside : RegularOutside W A
  regular_chart (p : SpaceTime) (e : p ∈ regularLocus W A) :
    ∃ c ∈ C, SurfaceChart.Timed c ∧ SurfaceChart.Contains c p
  critical_chart (p : SpaceTime) (e : p ∈ timeCriticalPoints W A) :
    RegularTime A C p.1 ∧
    ∃ c ∈ C, ∃ v ∈ SurfaceChart.domain c, SurfaceChart.parametrization c v = p ∧ SeparatedPoint A C v p.1
  frequently_regularTime (t : ℝ) : ∃ᶠ y in 𝓝[>] t, RegularTime A C y ∧ ∀ p ∈ timeCriticalPoints W A, p.1 ≠ y

private abbrev planeInclusion : TransversePlane→L[ℝ]SpaceTime :=
  .prod 0 (ContinuousLinearMap.prod (.fst ℝ ℝ ℝ) (.prod (.snd ℝ ℝ ℝ) 0))

namespace SupportedIsotopy
variable {f : ℝ→SpaceTime→SpaceTime} (r : SupportedIsotopy A f) (e : ∀p : SpaceTime, dt (f 1 p) =
    dt p)
include e
lemma chart_time_eq (c : GenericProjection.SurfaceChart W) : (r.pushChart c).time = c.time :=
  funext fun _ => e _

lemma mem_slab_iff (p : SpaceTime) :
    f 1 p ∈ (r.imageSurface W).slab A.a A.b ↔ p ∈ W.slab A.a A.b :=
  and_congr (by change dt _ ∈ _ ↔ _;rw [e]; rfl) (r.mem_imageSurface p)

lemma timeCritical_iff {p : SpaceTime} (a : RegularPoint W p) :
    TimeCritical ((r.imageSurface W).conormal (f 1 p)) ↔ TimeCritical (W.conormal p) := by
  obtain ⟨c, h⟩ := exists_transverse_projection a.rank
  obtain ⟨d, u, w, k⟩ := a.exists_chart h
  have n := timeCritical_iff_partials (r.pushChart d) (v := c p) u
  rw [r.chart_time_eq e] at n
  have i := n.trans (timeCritical_iff_partials d u).symm
  change TimeCritical ((r.imageSurface W).conormal (f 1 (d.parametrization _))) ↔ _ at i
  rwa [w] at i

variable (h : RegularOutside W A)
include h
lemma mem_criticalPoints_iff (p : SpaceTime) :
    f 1 p ∈ timeCriticalPoints (r.imageSurface W) A ↔ p ∈ timeCriticalPoints W A := by
  change (_ ∈ _ ∧ _) ↔ (_ ∈ _ ∧ _)
  rw [r.mem_slab_iff e]

  exact and_congr_right fun u => r.timeCritical_iff e
    (regularPoint (RegularMovie.regularSlab h.movie _ u.1) u.2)

lemma morseTime (z : MorseTime W A) : MorseTime (r.imageSurface W) A := by
  constructor
  · rintro p v
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    obtain ⟨c, w, u, m, l⟩ := z.hessian_injective _ ((r.mem_criticalPoints_iff e h p).mp v)
    exact ⟨r.pushChart c, w, u, congrArg (f 1) m, (by rw [chart_time_eq r e];exact l)⟩
  intro p u q v t
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  obtain ⟨q, rfl⟩ := (r.diffeomorphism 1).bijective.2 q
  exact congrArg (f 1) (z.distinct_values ((r.mem_criticalPoints_iff e h _).mp u)
    ((r.mem_criticalPoints_iff e h _).mp v) ((e _).symm.trans (t.trans (e _))))

end SupportedIsotopy

lemma exists_genericAtlas (h : RegularOutside W A) (z : MorseTime W A) :
    ∃ (f : ℝ→SpaceTime→SpaceTime) (r : SupportedIsotopy A f)
      (C : Set (GenericProjection.SurfaceChart (r.imageSurface W))),
      GenericAtlas A C := by
  obtain ⟨u⟩ := Atlas.nonempty_atlas W (regularLocus W A) true
    (fun _ e => h.regularPoint e.1) (fun _ e _ => e.2)
  obtain ⟨v⟩ := Atlas.nonempty_atlas W (timeCriticalPoints W A) false
    (fun _ e => regularPoint (RegularMovie.regularSlab h.movie _ e.1.1) e.1.2) (by intros;contradiction)
  let := z.countable_criticalPoints.to_subtype
  choose c b w a g using fun y : timeCriticalPoints W A => v.covers y y.prop
  let R := (Prod.fst '' timeCriticalPoints W A)ᶜ
  obtain ⟨B, d, o⟩ := TopologicalSpace.exists_countable_dense ↥R
  have ρ : Dense (Subtype.val '' B) :=
    (show DenseRange ((↑) : R→ℝ) from (z.countable_criticalPoints.image Prod.fst).dense_compl ℝ
       |>.mono fun _ y => ⟨⟨_, y⟩, rfl⟩).dense_image continuous_subtype_val o
  let := d.to_subtype
  obtain ⟨f, r, ⟨⟨q, i⟩, j, k⟩, s⟩ :=
    AlmostEveryPerturbation.exists_isotopy h (u.countable.union v.countable)
    (fun _ h => h.elim (u.linear _) (v.linear _)) (j := planeInclusion) (L := planeProjection)
    (fun _ => rfl)

    ((generic_transversality.and generic_avoidance).and
     ((AlmostEveryPerturbation.forall_countable fun t : B => generic_regularTime (t.val : ℝ)).and
      (AlmostEveryPerturbation.forall_countable fun p : timeCriticalPoints W A =>
        (generic_regularTime p.val.1).and (generic_separation (w p) p.val.1))))
  have e (p : SpaceTime) : dt (f 1 p) = dt p :=
    let ⟨_, x⟩ := s 1 p
    sub_eq_zero.mp ((map_sub dt ..).symm.trans (congrArg dt x.symm))

  refine ⟨_, r, _, r.morseTime e h z, q, i, r.inverse.regularOutside h 1, ?_, ?_, ?_⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    have I : p ∈ movingLocus W A :=
      ⟨(r.mem_imageSurface _).mp l.1.1, (r.mem_region_iff _ _).mp l.1.2⟩
    obtain ⟨g, y, n⟩ := u.covers p ⟨I, (r.timeCritical_iff e (h.regularPoint I)).not.mp l.2⟩
    exact ⟨_, mem_image_of_mem _ (Or.inl y), fun _ l => (congrFun (r.chart_time_eq e g) _).trans
      (u.timed_charts _ y rfl _ l), r.pushChart_contains _ n⟩
  · intro p l
    obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
    let t : timeCriticalPoints W A := ⟨_, (r.mem_criticalPoints_iff e h _).mp l⟩
    specialize k t
    change RegularTime _ _ p.1 ∧ SeparatedPoint _ _ _ p.1 at k

    rw [show (f 1 p).1 = p.1 from e _]
    exact ⟨k.1, _, mem_image_of_mem _ (Or.inr (b t)), w t, a t, congrArg (f 1) (g t), k.2⟩
  intro t l
  obtain ⟨y, g, m⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp l
  obtain ⟨_, ⟨x, y, rfl⟩, u⟩ := ρ.exists_between g
  apply m u
  refine ⟨j ⟨x, y⟩, fun p i η => x.prop ?_⟩
  obtain ⟨p, rfl⟩ := (r.diffeomorphism 1).bijective.2 p
  exact ⟨_, (r.mem_criticalPoints_iff e h _).mp i, (e _).symm.trans η⟩

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Multijet

structure SlicePoint (A : PerturbationRegion) {W : FramedSurface}
    (C : Set (GenericProjection.SurfaceChart W)) (t : ℝ) where
  chart : GenericProjection.SurfaceChart W
  parameter : ℝ
  timed : chart.Timed
  admissible : chart ∈ C ∧ (t, parameter) ∈ chart.domain ∧ chart.parametrization (t, parameter) ∈ A.region

abbrev SlicePoint.point {A : PerturbationRegion} {W : FramedSurface}
    {C : Set (GenericProjection.SurfaceChart W)} {t : ℝ} (u : SlicePoint A C t) :
    SpaceTime :=
  u.chart.parametrization (t, u.parameter)

variable {A : PerturbationRegion} {W : FramedSurface} {C : Set (GenericProjection.SurfaceChart W)}
  {t : ℝ}

namespace SlicePoint
variable {a b c : SlicePoint A C t}

lemma projection_eq (m : Coincide a.point b.point) :
    a.chart.projection (t, a.parameter) = b.chart.projection (t, b.parameter) :=
  congrArg Prod.snd m.2

lemma coord_eq (x : dx a.point = dx b.point) :
    (a.chart.projection (t, a.parameter)).1 = (b.chart.projection (t, b.parameter)).1 := x

lemma valid_triple {c d e : GenericProjection.SurfaceChart W} {v u w : TransversePlane}
    (h : c ∈ C ∧ v ∈ c.domain ∧ c.parametrization v ∈ A.region)
    (f : d ∈ C ∧ u ∈ d.domain ∧ d.parametrization u ∈ A.region)
    (z : e ∈ C ∧ w ∈ e.domain ∧ e.parametrization w ∈ A.region)
    (m : c.parametrization v ≠ d.parametrization u)
    (i : c.parametrization v ≠ e.parametrization w)
    (j : d.parametrization u ≠ e.parametrization w) :
    JetTest.ValidPoints A C ![v, u, w] ![c, d, e] :=
  ⟨by intro i;fin_cases i;exacts [h,f,z],
   by intro i j h;fin_cases i <;> fin_cases j <;> simp_all⟩

lemma valid_quadruple {d : SlicePoint A C t} (i : a.point ≠ b.point) (j : c.point ≠ d.point)
    (x : a.point ≠ c.point) (y : a.point ≠ d.point)
    (m : b.point ≠ c.point) (n : b.point ≠ d.point) :
    JetTest.ValidPoints A C ![(t, a.parameter), (t, b.parameter), (t, c.parameter),
        (t, d.parameter)] ![a.chart, b.chart, c.chart, d.chart] :=
  ⟨by intro u; fin_cases u;exacts [a.admissible,b.admissible,c.admissible,d.admissible],
    by intro u v k; fin_cases u <;> fin_cases v <;> simp_all [point]⟩

lemma deriv_eq_zero (x : projectedTangent (W.conormal a.point) = 0) :
    d₂ a.chart.projection (t, a.parameter) = 0 := by
  obtain ⟨_, h, k⟩ := a.timed.projectedTangent_eq_smul a.admissible.2.1
  exact (smul_eq_zero.mp (k.symm.trans x)).resolve_left h

lemma deriv_ne_zero (v : Multijet.AvoidsDegeneracies A C) (m : Coincide a.point b.point) :
    d₂ a.chart.projection (t, a.parameter) ≠ 0 :=
  fun y => v.avoids_cuspCrossing _ (t, a.parameter, b.parameter)
    (valid_pair a.admissible b.admissible m.1)
    (Prod.ext (show a.chart.projection _-b.chart.projection _ = 0 from sub_eq_zero.mpr
          (projection_eq m)) y)

lemma mem_eventLocus (x : projectedTangent (W.conormal a.point) = 0) :
    projectedEvent a.point ∈ Multijet.eventLocus A C t :=
  .inl (.inl ⟨_, a.parameter, valid_single a.admissible, deriv_eq_zero x, fun i => by fin_cases i;rfl⟩)

lemma fold_cases (x : HorizontalCritical W a.point) :
    NondegenerateFold W a.point ∨ a.point ∈ degenerateFoldTest.valuesAt A C t id := by
  by_cases h : (d₂ (d₂ a.chart.projection) (t, a.parameter)).1 = 0
  · exact .inr ⟨_, a.parameter, valid_single a.admissible,
      Prod.ext ((SurfaceChart.horizontalCritical_iff a.timed a.admissible.2.1).mp x) h, by intro i;fin_cases i;rfl⟩
  exact .inl ⟨_, _, a.timed, a.admissible.2.1, rfl, h⟩

variable (v : GenericAtlas A C)
include v

lemma reidemeisterI (x : projectedTangent (W.conormal a.point) = 0) : ReidemeisterI W a.point := by
  have i : Injective (fderiv ℝ (d₂ a.chart.projection) (t, a.parameter)) :=
    v.cusp _ (t, a.parameter) (valid_single a.admissible) (deriv_eq_zero x)
  have k: d₂ (d₂ a.chart.projection) (t,a.parameter)≠0:= fun m=>one_ne_zero <|
    congrArg Prod.snd (i (m.trans (map_zero _).symm))
  refine ⟨_, _, a.timed, a.admissible.2.1, rfl, ?_, ?_⟩
  · intro h
    obtain ⟨r, p⟩ := smul_of_det_zero (show det (d₂ (d₂ (d₂ a.chart.projection)) (t, a.parameter))
      (d₂ (d₂ a.chart.projection) (t,a.parameter))=0 by rw [det_antisymm,h,neg_zero]) k
    exact v.avoids_degenerateCusp _ (t, a.parameter, r) (valid_single a.admissible)
      (Prod.ext (deriv_eq_zero x)
      (show d₂ (d₂ (d₂ a.chart.projection)) (t, a.parameter)-r • d₂ (d₂ a.chart.projection) (t, a.parameter) = 0 from sub_eq_zero.mpr p))
  intro h
  rw [det_antisymm, neg_eq_zero] at h
  obtain ⟨r, y⟩ := smul_of_det_zero h k
  exact one_ne_zero <| (congrArg Prod.fst (i (y.trans (map_smul ..).symm))).trans (smul_zero _)

lemma deriv_eq_smul (m : Coincide a.point b.point) (k : Tangent W a.point b.point) :
    ∃r : ℝ, d₂ a.chart.projection (t, a.parameter) = r • d₂ b.chart.projection (t, b.parameter) :=
  smul_of_det_zero ((SurfaceChart.tangent_iff a.timed b.timed a.admissible.2.1 b.admissible.2.1).mp
      k)
    (deriv_ne_zero v.toAvoidsDegeneracies m.symm)

lemma reidemeisterII (m : Coincide a.point b.point) (k : Tangent W a.point b.point) :
    ReidemeisterII W a.point b.point ∧ projectedEvent a.point ∈ eventLocus A C t := by
  obtain ⟨r, d⟩ := deriv_eq_smul v m k
  have h :
      tangencySystem a.chart.projection b.chart.projection (t, a.parameter, b.parameter, r) = 0 :=
    Prod.ext (sub_eq_zero.mpr (projection_eq m)) (sub_eq_zero.mpr d)
  have i := valid_pair a.admissible b.admissible m.1
  exact ⟨⟨_, _, _, _, _, r, a.timed, b.timed, a.admissible.2.1, b.admissible.2.1, rfl, rfl, d,
    v.tangency _ (t, a.parameter, b.parameter, r) i h⟩, .inl (.inr
      ⟨_,(a.parameter,b.parameter,r),i,h,by intro j;fin_cases j;rfl;exact m.2.symm⟩)⟩

lemma reidemeisterIII (m : Coincide a.point b.point) (k : Coincide a.point c.point)
    (x : b.point ≠ c.point) :
    (¬Tangent W a.point b.point ∧ ReidemeisterIII W a.point b.point c.point) ∧
      projectedEvent a.point ∈ eventLocus A C t := by
  have h :
      tripleSystem a.chart.projection b.chart.projection c.chart.projection (t, a.parameter,
          b.parameter, c.parameter) = 0 :=
    Prod.ext (sub_eq_zero.mpr (projection_eq m)) (sub_eq_zero.mpr (projection_eq k))
  have i := valid_triple a.admissible b.admissible c.admissible m.1 k.1 x
  refine ⟨⟨?_, ⟨_, _, _, _, _, _, _, a.timed, b.timed, c.timed, a.admissible.2.1, b.admissible.2.1,
          c.admissible.2.1, rfl, rfl, rfl,
    v.triple _ (t, a.parameter, b.parameter, c.parameter) i h⟩⟩, .inr
      ⟨_,(a.parameter,b.parameter,c.parameter),i,h,by intro j;fin_cases j;rfl;exact m.2.symm;exact k.2.symm⟩⟩
  intro d
  obtain ⟨r, y⟩ := deriv_eq_smul v m d
  exact v.avoids_tangentTriple _ (t, a.parameter, b.parameter, c.parameter, r) i (Prod.ext
    (show a.chart.projection _-b.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq m))
    (Prod.ext
      (show a.chart.projection _-c.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq k))
      (show d₂ a.chart.projection _-r • d₂ b.chart.projection _ = 0 from sub_eq_zero.mpr y)))

variable {d : SlicePoint A C t}

lemma no_quadruple (m : Coincide a.point b.point) (k : Coincide a.point c.point)
    (x : b.point ≠ c.point)
    (e : Coincide a.point d.point) : d.point = b.point ∨ d.point = c.point := by
  by_contra! i
  exact v.avoids_quadruple _ (t, a.parameter, b.parameter, c.parameter, d.parameter)
    (valid_quadruple m.1 (Ne.symm i.2) k.1 e.1 x (Ne.symm i.1))
    (Prod.ext
      (show a.chart.projection _-b.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq m))
      (Prod.ext
        (show a.chart.projection _-c.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq k))
        (show a.chart.projection _-d.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq e))))

omit v
variable (g : RegularTime A C t)
include g

lemma fold_unique (x : HorizontalCritical W a.point) (y : HorizontalCritical W b.point)
    (m : dx a.point = dx b.point) :
    a.point = b.point :=
  by_contra fun u => g.avoids_foldPair _ (a.parameter, b.parameter)
    (valid_pair a.admissible b.admissible u)
    (Prod.ext (show (a.chart.projection _).1-(b.chart.projection _).1 = 0 from sub_eq_zero.mpr
          (coord_eq m))
      (Prod.ext ((SurfaceChart.horizontalCritical_iff a.timed a.admissible.2.1).mp x)
        ((SurfaceChart.horizontalCritical_iff b.timed b.admissible.2.1).mp y)))

lemma no_crossing_at_fold (x : HorizontalCritical W a.point) (m : Coincide a.point b.point) :
    False :=
  g.avoids_crossingFold _ (a.parameter, b.parameter) (valid_pair a.admissible b.admissible m.1)
    (Prod.ext (show a.chart.projection _-b.chart.projection _ = 0 from sub_eq_zero.mpr
          (projection_eq m))
      ((SurfaceChart.horizontalCritical_iff a.timed a.admissible.2.1).mp x))

lemma folds_separate_crossings (x : HorizontalCritical W a.point) (y : Coincide b.point c.point)
    (m : dx a.point = dx b.point) :
    False := by
  by_cases i : a.point = b.point
  · exact no_crossing_at_fold g (i ▸ x) y
  by_cases j : a.point = c.point
  · exact no_crossing_at_fold g (j ▸ x) y.symm
  exact g.avoids_alignedFold _ (a.parameter, b.parameter, c.parameter)
    (valid_triple a.admissible b.admissible c.admissible i j y.1)
    (Prod.ext (show b.chart.projection _-c.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq y))
      (Prod.ext ((SurfaceChart.horizontalCritical_iff a.timed a.admissible.2.1).mp x)
        (show (a.chart.projection _).1-(b.chart.projection _).1 = 0 from sub_eq_zero.mpr (coord_eq m))))

lemma crossings_separated (x : Coincide a.point b.point) (y : Coincide c.point d.point)
    (m : dx c.point = dx a.point)
    (i : projectedEvent c.point ≠ projectedEvent a.point) : False :=
  g.avoids_alignedCrossings _ (a.parameter, b.parameter, c.parameter, d.parameter)
    (valid_quadruple x.1 y.1
    (fun u => i (congrArg _ u.symm)) (fun u => i (y.2.trans (congrArg _ u.symm)))
    (fun u => i ((congrArg _ u.symm).trans x.2.symm))
    (fun u => i (y.2.trans ((congrArg _ u.symm).trans x.2.symm))))

      (Prod.ext
        (show a.chart.projection _-b.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq x))
        (Prod.ext
          (show c.chart.projection _-d.chart.projection _ = 0 from sub_eq_zero.mpr (projection_eq y))
          (show (a.chart.projection _).1-(c.chart.projection _).1 = 0 from sub_eq_zero.mpr (coord_eq m).symm)))

end SlicePoint

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection

/-! ## Ordinary singularities -/

namespace OAI.Geometry.Skein.TangleMovie.GenericProjection

noncomputable section
open Projection
open Set Filter Function
open scoped _root_.Topology ContDiff Classical

open Multijet

namespace GenericAtlas

variable {A : PerturbationRegion} {W : FramedSurface} {C : Set (GenericProjection.SurfaceChart W)}
  (v : GenericAtlas A C)
  {p q r z : SpaceTime} {t : ℝ}
include v

lemma exists_slicePoint (u : p ∈ timeSlice W t) (s : p ∈ A.region)
    (h:¬ TimeCritical (W.conormal p)) :
    ∃ a : SlicePoint A C t, a.point = p := by
  obtain ⟨c, k, d, ⟨m, b⟩, i, rfl⟩ := v.regular_chart p ⟨⟨u.1, s⟩, h⟩
  cases (show m = t from (d _ i).symm.trans u.2)
  exact ⟨⟨c, b, d, k, i, s⟩, rfl⟩

lemma transverse_projection (x : p ∈ timeCriticalPoints W A) :
    Transverse (W.conormal p) planeProjection := by
  have m := v.regularOutside.timeCritical_mem x.1 x.2
  obtain ⟨_, c, h, k, δ, rfl, d⟩ := v.critical_chart p x
  apply (c.transverse_iff δ _).mpr
  apply injective_of_det_ne_zero
  intro u
  have i := valid_single ⟨h, δ, m⟩
  have z : d₂ c.projection k ≠ 0 := d.avoids_stationary _ 0 i
  obtain ⟨r, x⟩ := smul_of_det_zero u z
  exact d.avoids_rankDrop _ r i (sub_eq_zero.mpr x)

variable (u : t ∈ A.times)
include u

omit v in
private lemma mem_slab {p : SpaceTime} (x : p ∈ timeSlice W t) :
    p ∈ W.slab A.a A.b :=
  ⟨Ioo_subset_Icc_self (A.times_subset (x.2.symm ▸ u)), x.1⟩

lemma regular_of_crossing (x : p ∈ timeSlice W t) (y : q ∈ timeSlice W t) (d : Coincide p q) :
    ¬ TimeCritical (W.conormal p) := by
  intro h
  have m : p ∈ timeCriticalPoints W A := ⟨mem_slab u x, h⟩
  obtain ⟨z, rfl⟩ := v.exists_slicePoint y
    (v.regularOutside.coincidence_mem y.1 x.1 (y.2.symm ▸ u) d.symm)
    (fun j => d.1 (v.distinct_values m ⟨mem_slab u y, j⟩ d.time_eq))
  have l := v.regularOutside.timeCritical_mem m.1 m.2
  obtain ⟨_, c, w, k, i, rfl, f⟩ := v.critical_chart _ m
  rw [x.2] at f
  exact f.avoids_doublePoint _ z.parameter (valid_pair ⟨w, i, l⟩ z.admissible d.1)
    (sub_eq_zero.mpr (show c.projection k = z.chart.projection (t, z.parameter) from congrArg Prod.snd d.2))

lemma exists_crossing_point (x : p ∈ timeSlice W t) (y : q ∈ timeSlice W t) (d : Coincide p q) :
    ∃ a : SlicePoint A C t, a.point = p :=
  v.exists_slicePoint x (v.regularOutside.coincidence_mem x.1 y.1 (x.2.symm ▸ u) d)
    (v.regular_of_crossing u x y d)

lemma exists_fold_point (x : p ∈ timeSlice W t) (g : HorizontalCritical W p)
    (h:¬TimeCritical (W.conormal p)) :
    ∃ a : SlicePoint A C t, a.point = p :=
  v.exists_slicePoint x (v.regularOutside.fold_mem x.1 (x.2.symm ▸ u) g) h

lemma critical_separate_crossings (x : p ∈ timeSlice W t) (h : TimeCritical (W.conormal p))
    (y : q ∈ timeSlice W t) (z : r ∈ timeSlice W t)
    (e : dx q = dx p) (d : Coincide q r) : False := by
  have l := v.regularOutside.timeCritical_mem (mem_slab u x) h
  obtain ⟨_, c, w, k, i, rfl, f⟩ := v.critical_chart _ ⟨mem_slab u x, h⟩
  obtain ⟨a, rfl⟩ := v.exists_crossing_point u y z d
  obtain ⟨b, rfl⟩ := v.exists_crossing_point u z y d.symm
  have m := a.timed.time_regular a.admissible.2.1
  have n := b.timed.time_regular b.admissible.2.1
  rw [x.2] at f
  exact f.avoids_alignedCrossing _ (a.parameter, b.parameter)
    (SlicePoint.valid_triple ⟨w, i, l⟩ a.admissible b.admissible (fun t => m (t ▸ h)) (fun t => n (t ▸ h)) d.1)
    (Prod.ext (sub_eq_zero.mpr (SlicePoint.projection_eq d)) (sub_eq_zero.mpr e.symm))

lemma genericEvents : GenericEvents W (timeSlice W t) where
  morse p x h := ⟨v.transverse_projection ⟨mem_slab u x, h⟩, v.hessian_injective _ ⟨mem_slab u x, h⟩⟩
  cusp p x z e := by
    obtain ⟨_, rfl⟩ := v.exists_fold_point u x (congrArg Prod.fst z) e
    exact SlicePoint.reidemeisterI v z
  immersed_at_crossing p x q y d h := by
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
    exact SlicePoint.deriv_ne_zero v.toAvoidsDegeneracies d (SlicePoint.deriv_eq_zero h)
  tangency p x q y d k := by
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
    exact (SlicePoint.reidemeisterII v d k).1
  triple p x q y r w d e n := by
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u w x e.symm
    exact (SlicePoint.reidemeisterIII v d e n).1
  no_quadruple p x q y r w d e n z t f := by
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u w x e.symm
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u t x f.symm
    exact SlicePoint.no_quadruple v d e n f

lemma events_subset : events W (timeSlice W t) ⊆
    projectedEvent '' {p∈timeCriticalPoints W A | p.1=t} ∪ eventLocus A C t := by
  rintro _ ⟨p, ⟨x, k⟩, rfl⟩
  by_cases h : TimeCritical (W.conormal p)
  · exact .inl ⟨_, ⟨⟨mem_slab u x, h⟩, x.2⟩, rfl⟩
  right
  rcases k with e|⟨q,y,d,f⟩|⟨q,y,r,z,d,e,n⟩
  · obtain ⟨_, rfl⟩ := v.exists_fold_point u x (congrArg Prod.fst e) h
    exact SlicePoint.mem_eventLocus e
  · obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
    exact (SlicePoint.reidemeisterII v d f).2
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y d
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x d.symm
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u z x e.symm
  exact (SlicePoint.reidemeisterIII v d e n).2

omit u in
lemma unique_criticalPoint :
    {p∈timeCriticalPoints W A| p.1=t}.Subsingleton :=
  fun _ x _ y => v.distinct_values x.1 y.1 (x.2.trans y.2.symm)

lemma events_subsingleton : (events W (timeSlice W t)).Subsingleton := by

  have m := v.events_subset u
  by_cases d : ∃ p ∈ timeCriticalPoints W A, p.1 = t
  · obtain ⟨p, h, rfl⟩ := d
    rw [(v.critical_chart p h).1.no_event, union_empty] at m
    exact (v.unique_criticalPoint.image _).anti m
  exact (v.unique_event t).anti fun _ w => (m w).resolve_left (by rintro ⟨p, x, _⟩; exact d ⟨p, x⟩)

lemma degenerateFolds_subset :
    {p∈timeSlice W t| HorizontalCritical W p ∧ ¬ NondegenerateFold W p} ⊆
      {p∈timeCriticalPoints W A|p.1=t} ∪ degenerateFoldTest.valuesAt A C t id := by
  rintro p ⟨x, y, b⟩
  by_cases e : TimeCritical (W.conormal p)
  · exact .inl ⟨⟨mem_slab u x, e⟩, x.2⟩
  obtain ⟨a, rfl⟩ := v.exists_fold_point u x y e
  exact .inr ((SlicePoint.fold_cases y).resolve_left b)

lemma countable_singularities : W.projectableSlice t :=
  (v.genericEvents u).countable_singularities (RegularMovie.regularSlab v.regularOutside.movie _
    (Ioo_subset_Icc_self (A.times_subset u)))
    ((v.unique_criticalPoint.countable.union (v.unique_degenerateFold t).countable).mono
        (v.degenerateFolds_subset u))

lemma regular_slice (g : RegularTime A C t) (n : ∀p ∈ timeCriticalPoints W A, p.1 ≠ t) :
    W.genericSlice t := by
  have a : events W (timeSlice W t) ⊆∅ := by
    rintro _ y
    have i := v.events_subset u y
    rw [g.no_event, union_empty] at i
    obtain ⟨p, x, _⟩ := i
    exact (n _ x.1 x.2).elim
  have t_site {p : SpaceTime} (x : p ∈ timeSlice W t) (y : HorizontalCritical W p) :=
    v.exists_fold_point u x y (fun h => n _ ⟨mem_slab u x, h⟩ x.2)
  apply GenericSlice.regular_slice _ (fun p e => regularPoint
      (RegularMovie.regularSlab v.regularOutside.movie _ (mem_slab u e).1) e.1)
  constructor
  · exact fun p x h => a ⟨p, ⟨x, .inl h⟩, rfl⟩
  · intro p x y
    refine by_contra fun b => (v.degenerateFolds_subset u ?_).elim (fun i => n p i.1 i.2)
      (fun i => by rw [g.no_degenerateFold] at i; exact i)
    exact ⟨x, y, b⟩
  · intro p x y q h i m
    obtain ⟨_, rfl⟩ := t_site x y
    obtain ⟨_, rfl⟩ := t_site h i
    exact SlicePoint.fold_unique g y i m
  · intro p x y q r s l h m
    obtain ⟨_, rfl⟩ := t_site x y

    obtain ⟨_, rfl⟩ := v.exists_crossing_point u r l h
    obtain ⟨_, rfl⟩ := v.exists_crossing_point u l r h.symm
    exact SlicePoint.folds_separate_crossings g y h m

  · intro p x q y m k
    exact a ⟨p, ⟨x, .inr (.inl ⟨_, y, m, k⟩)⟩, rfl⟩
  intro p x q y m r z e s w i
  by_contra! f
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u x y m
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u y x m.symm
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u z w i
  obtain ⟨_, rfl⟩ := v.exists_crossing_point u w z i.symm
  exact SlicePoint.crossings_separated g m i e (fun n => a ⟨_,
        ⟨x, .inr (.inr ⟨_, y, _, z, m, ⟨f.1.symm, n.symm⟩,
    f.2.symm⟩)⟩, rfl⟩)

end GenericAtlas

end

end OAI.Geometry.Skein.TangleMovie.GenericProjection
