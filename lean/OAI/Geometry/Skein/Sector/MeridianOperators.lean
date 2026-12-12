import OAI.Geometry.Skein.Sector.MeridianSections

/-!
Sum the signed dot operators at a meridian. On the core pair this gives the difference of the left
and right dot actions.
-/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

open scoped _root_.Topology _root_.Manifold ContDiff Real Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
  DiskReading.LevelCurve DiskReading.LevelCurve.Orientation
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
  {E D : BoundaryLink R} (P : AxisChart) (q : P.PreservesOrientation T)
    (p : EvaluationLaws S.ballData)
variable (d : DotAction S.ballData) (w : d.SlideLaws) (f : Region.Filling (sector T h a E D))
variable (r : ℝ)
namespace MeridianDots

variable (E : BoundaryLink R) in
abbrev hits (φ : ℝ → Prop) := {u : Euclidean 2| (Circle.exp r,u)∈ E.link.support ∧ φ (determinant E (Circle.exp r,u)) }

abbrev plus := fun x : ℝ => 0 < x

abbrev minus := fun x : ℝ => x < 0

abbrev dotAt {H : BallOperations} (d : DotAction H) (E : BoundaryLink R) (u : Euclidean 2) :=
  d.onTotal (P.rimLink E) (P.embedding (Circle.exp r, u))

def sumDots {H : BallOperations} (d : DotAction H) (E : BoundaryLink R) (φ : ℝ→ Prop) :
    FiberSpace H P E→ₗ[ℂ] FiberSpace H P E :=
  ∑ᶠ u ∈ hits r E φ, dotAt P r d E u

lemma addHits_sum {H : BallOperations} (d : DotAction H) (E : BoundaryLink R) (φ : ℝ→ Prop)
    (m : (hits r E φ).Finite) :
    sumDots P r d E φ=∑ u ∈ m.toFinset, dotAt P r d E u := finsum_mem_eq_finite_toFinset_sum _ m

variable {r} (i : InAngleDomain r) (s : RegularStrip (P.meridianSheet f (-a.hi)) r a.lo a.hi)

-- Pair along wires to prove commutation.
abbrev insertDot (r t : ℝ) (u : Euclidean 2) : RectangleModel := (r, t, u)

include i
lemma colorFirst (φ : ℝ→ Prop) : insertDot r a.lo '' hits r E φ =
    P.intersections f (-a.hi) r ∩ {x | time x=a.lo ∧ φ (normalDet (P.meridianSheet f (-a.hi)) x)} := by
  ext x
  constructor
  · rintro ⟨u, ⟨p, k⟩, rfl⟩
    let x := insertDot r a.lo u; let W := P.meridianSheet f (-a.hi)
    have e := first_mem (x := x) P f (-a.hi) i rfl
    have b : normalDet W x = determinant E (Circle.exp r, u) :=
      (normalDet_meridianSheet P f (-a.hi) (x := x) i (bottom_cone P f (-a.hi) (x := x) rfl|>.self_of_nhds)).1
    exact ⟨⟨e.2 p, rfl, left_mem_Icc.mpr a.pos.le⟩, rfl,
        b.symm ▸ (show φ (determinant E (Circle.exp r, u)) from k)⟩
  rintro ⟨p, g, k⟩
  have u : x = insertDot r a.lo x.2.2 := Prod.ext p.2.1 (Prod.ext g rfl)
  generalize e : x.2.2 = t at u; clear e; subst x
  refine ⟨t, ⟨(first_mem P f (-a.hi) i (x := insertDot r a.lo t) rfl).1 p.1, ?_⟩, rfl⟩
  rw [show normalDet _ _ = _ from (normalDet_meridianSheet P f (-a.hi) (x := insertDot r a.lo t) i
        (bottom_cone P f (-a.hi) rfl|>.self_of_nhds)).1] at k
  exact k

lemma colorLast (φ : ℝ→ Prop) : insertDot r a.hi '' hits r D φ =
    P.intersections f (-a.hi) r ∩ {x | time x=a.hi ∧ φ (normalDet (P.meridianSheet f (-a.hi)) x)} := by
  ext x; constructor
  · rintro ⟨u, ⟨p, k⟩, rfl⟩
    let x := insertDot r a.hi u; let W := P.meridianSheet f (-a.hi)
    have e := last_mem (x := x) P f (-a.hi) i rfl
    have b : normalDet W x = determinant D (Circle.exp r, u) :=
      (normalDet_meridianSheet P f (-a.hi) (x := x) i (top_cone P f (-a.hi) (x := x) rfl|>.self_of_nhds)).1
    exact ⟨⟨e.2 p, rfl, right_mem_Icc.mpr a.pos.le⟩, rfl,
        b.symm ▸ (show φ (determinant D (Circle.exp r, u)) from k)⟩
  rintro ⟨p, g, k⟩
  have u : x = insertDot r a.hi x.2.2 := Prod.ext p.2.1 (Prod.ext g rfl)
  generalize e : x.2.2 = t at u; clear e; subst x
  refine ⟨t, ⟨(last_mem P f (-a.hi) i (x := insertDot r a.hi t) rfl).1 p.1, ?_⟩, rfl⟩
  rw [show normalDet _ _ = _ from (normalDet_meridianSheet P f (-a.hi) (x := insertDot r a.hi t) i
        (top_cone P f (-a.hi) rfl|>.self_of_nhds)).1] at k
  exact k

include s
lemma Lpair :
    s.arcCover.sources = (insertDot r a.lo '' hits r E plus) ∪
      (insertDot r a.hi '' hits r D minus) := by
  rw [colorFirst P f i, colorLast P f i, ← inter_union_distrib_left]; rfl

lemma Rpair :
    s.arcCover.sinks = (insertDot r a.lo '' hits r E minus) ∪
      (insertDot r a.hi '' hits r D plus) := by
  rw [colorFirst P f i, colorLast P f i, ← inter_union_distrib_left]; rfl

omit s i in
lemma insert_inj (r t : ℝ) : Injective (insertDot r t) := fun _ _ u => congrArg perpendicular u

omit s i in
private lemma separate (t r : ℝ) (p : t < r) {L R : Set (Euclidean 2)} (z : ℝ) :
    Disjoint (insertDot z t '' L) (insertDot z r '' R) :=
  Set.disjoint_left.mpr (by rintro _ ⟨x, i, e⟩ ⟨y, j, v⟩; exact p.ne (congrArg time (e.trans v.symm)))

lemma first_pos : (hits r E plus).Finite := Finite.of_finite_image
  (s.arcCover.sources_finite.subset ((Lpair P f i s).symm ▸ subset_union_left))
    (Function.Injective.injOn (insert_inj r a.lo))

lemma first_neg : (hits r E minus).Finite := Finite.of_finite_image
  (s.arcCover.sinks_finite.subset ((Rpair P f i s).symm ▸ subset_union_left))
    (Function.Injective.injOn (insert_inj r a.lo))

lemma last_pos : (hits r D plus).Finite := Finite.of_finite_image
  (s.arcCover.sinks_finite.subset ((Rpair P f i s).symm ▸ subset_union_right))
    (insert_inj r a.hi|>.injOn)

lemma last_neg : (hits r D minus).Finite := Finite.of_finite_image
  (s.arcCover.sources_finite.subset ((Lpair P f i s).symm ▸ subset_union_right))
    (insert_inj r a.hi|>.injOn)

omit i s in
private lemma summed {N : Type} [AddCommGroup N]
    {B : Set RectangleModel} {E D : Set (Euclidean 2)} {x y : ℝ} (p : x < y) (f : B.Finite)
      (g : E.Finite) (h : D.Finite)
    (e : B = insertDot r x '' E ∪ insertDot r y '' D) (a : RectangleModel→ N) :
    ∑ u ∈ f.toFinset, a u = ∑ u ∈ g.toFinset, a (insertDot r x u) + ∑ u ∈ h.toFinset,
      a (insertDot r y u) := by
  classical
  let A := g.toFinset.image (insertDot r x); let C := h.toFinset.image (insertDot r y)
  have j : (A : Set RectangleModel)=insertDot r x '' E := by simp [A]
  have i : (C : Set RectangleModel)=insertDot r y '' D := by simp [C]
  rw [show f.toFinset = A ∪ C from Finset.coe_inj.mp
      (by rw [Finite.coe_toFinset, Finset.coe_union, j, i, e]), Finset.sum_union (by
    rw [← Finset.disjoint_coe, j, i]; exact separate x y p r)]
  unfold A C; rw [Finset.sum_image (insert_inj r x|>.injOn), Finset.sum_image (insert_inj r y |>.injOn)]

variable (k : AvoidsLongitude f {r}) (j : Bidegree) (x : S.ballData.Label (P.rimLink E) j)

omit i s in
private lemma mem_rimLink_support (G : BoundaryLink R) (y : OpenSolidTorus)
    (u : y ∈ G.link.support) :
    P.embedding y ∈ (P.rimLink G).sheet.support :=
  G.link.mem_pushforward_apply P.embedding (by rw [P.total]; trivial)|>.2 u

omit i s in
private lemma cap0 (y : Euclidean 2) :
    P.meridianChart (-a.hi) (insertDot r a.lo y) = (roundPort (a.lo + -a.hi)).chart
      (P.embedding (Circle.exp r, y) : AmbientSpace) := by
  rw [P.meridianChart_apply]; rfl

omit i s in
private lemma cap1 (y : Euclidean 2) :
    P.meridianChart (-a.hi) (insertDot r a.hi y) = (P.embedding (Circle.exp r, y) :
        AmbientSpace) := by
  rw [P.meridianChart_apply]
  change radial (a.hi + -a.hi, P.embedding _) = _; rw [add_neg_cancel, RadialCoordinates.radial_apply, Real.exp_zero, one_smul]; rfl
include w k
theorem flow :
    P.transportMap q p f ((sumDots P r d E plus-sumDots P r d E minus)
        (includeLabel _ (P.rimLink E) j x)) =
    (sumDots P r d D plus-sumDots P r d D minus) (P.transportMap q p f
        (includeLabel _ (P.rimLink E) j x)) := by
  let u := P.ballDiagram q f j x
  let c := P.meridianChart (-a.hi); let ρ := s.arcCover
  obtain ⟨z, H, H', G⟩ := w.extends_over_filling u
  let a' := z ∘ c
  have ink (A : Set RectangleModel) (v : A ⊆ ρ.K) (u' : IsPreconnected A) :
      ∀ x ∈ A, ∀ y ∈ A, a' x = a' y := by
    have k' : c '' A ⊆ u.body := by
      rintro _ ⟨Y, t, rfl⟩
      have e := P.intersection_in_puncturedSheet q f (-a.hi) j x k (Set.mem_singleton r) i (v t)
      rw [AxisChart.finalBody a] at e; exact e
    have d' : IsPreconnected (c '' A) := u'.image c (c.continuousOn.mono fun x t =>
      (P.clockChart_source _).mpr ((show x.1 = r from (v t).2.1) ▸ i))
    exact fun x t y p => H _ k' d' _ (mem_image_of_mem _ t) _ (mem_image_of_mem _ p)
  have L (φ : ℝ→ Prop) (h : (hits r E φ).Finite) :
      (∑ v ∈ h.toFinset, a' (insertDot r a.lo v)) = P.transportMap q p f (sumDots P r d E φ (includeLabel _ (P.rimLink E) j x)) := by
    classical
    rw [addHits_sum P r d E φ h, LinearMap.sum_apply, map_sum]
    apply Finset.sum_congr rfl; intro b t'
    let v := P.embedding (Circle.exp r, b);
    have m : v ∈ (P.rimLink E).sheet.support := mem_rimLink_support P _ _ ((h.mem_toFinset.mp t').1)
    change a' _ = P.transportMap q p f (d.onTotal _ v (includeLabel _ _ _ _)); rw [d.onTotal_includeLabel, P.transportMap_homogeneous]
    let y := d.dot (P.rimLink E) v j x
    change z (P.meridianChart (-a.hi) _) = (P.ballDiagram q f (DiskReading.dotDegree j)
        y).evaluation
    rw [cap0 P]; exact G _ _ _ m x (show u.ReplaceLabel (P.ballDiagram q f (DiskReading.dotDegree j) y) (roundPort (a.lo + -a.hi)) x y from ⟨f.slots.map (P.transportSlot a (-a.hi) q),[], rfl, rfl, rfl⟩)
  have R (φ : ℝ→ Prop) (h : (hits r D φ).Finite) :
      (∑ v ∈ h.toFinset, a' (insertDot r a.hi v)) = sumDots P r d D φ u.evaluation := by
    classical
    rw [addHits_sum P r d D φ h, LinearMap.sum_apply]; apply Finset.sum_congr rfl; intro b t
    unfold a'; rw [Function.comp_apply]; change z (P.meridianChart (-a.hi) _) = _; rw [cap1 P]
    exact H' (P.embedding (Circle.exp r, b)) (mem_rimLink_support P _ _ ((h.mem_toFinset.mp t).1))
  have g := s.arcCover.source_sum_eq_sink_sum a' ink; rw [summed a.pos _ (first_pos P f i s) (last_neg P f i s) (Lpair P f i s),summed a.pos _ (first_neg P f i s) (last_pos P f i s) (Rpair P f i s)] at g -- Specify f/g/h finite.
  rw [L, L, R, R] at g
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, P.transportMap_homogeneous]; exact sub_eq_sub_iff_add_eq_add.mpr (g.trans (add_comm ..))
end MeridianDots
open MeridianDots
/-- Weighted dots on meridian intersections, counted separately by orientation. -/
def meridianOperator {H : BallOperations} (d : DotAction H) (E : BoundaryLink R) :=
  sumDots P r d E plus-sumDots P r d E minus
include w
theorem frequently_intertwines_dots :
    FrequentlyTransverse (fun r => (P.transportMap q p f).comp (P.meridianOperator r d E) =
        (P.meridianOperator r d D).comp (P.transportMap q p f)) :=
  (P.alwaysTransportMap q f p).mono fun r i a => by
    obtain ⟨g, v, k, s⟩ := a; rw [← v]
    exact DirectSum.linearMap_ext _ (fun j => LinearMap.ext
        (fun x => MeridianDots.flow P q p d w g i s k j x))

end

end OAI.Geometry.Skein.Sector.Meridian.Transport.AxisChart

/-! Use the *same rims and axis coordinates* in the empty and mark, not different cut models. -/

namespace OAI.Geometry.Skein.Sector.Meridian.Transport

open scoped _root_.Topology _root_.Manifold ContDiff Real Function DirectSum Matrix
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open Skein SeparatingCut Region Arc BoundaryLink DiskReading RadialCoordinates Region.Filling
  DiskReading.LevelCurve DiskReading.LevelCurve.Orientation AxisChart
open scoped Arc
variable {S : Ambient} {T : FramedTube S.X} {R : ℝ} {h : R < 1} {a : Arc}
variable (P : AxisChart) (d : DotAction S.ballData)

def forgetPhase (D : PhasedBoundaryLink R) : BoundaryLink R := ⟨D.link, D.support_subset, D.closed⟩

abbrev emptyBoundaryLink (R : ℝ) := forgetPhase (PhasedBoundaryLink.empty R)

abbrev corePair (e : OppositeFramings.outRadius < R) := forgetPhase (PhasedBoundaryLink.cores e)

variable (u : OppositeFramings.outRadius < R)

namespace AxisChart
open MeridianDots PhasedBoundaryLink

def corePoint (b : Bool) (x : Circle) := P.embedding (x, locus b)

-- Connected sets with known exact frame offsets.
lemma support_corePair :
    (P.rimLink (corePair u)).sheet.support = range (P.corePoint true) ∪
      range (P.corePoint false) := by
  rw [P.rimLink_support]; ext x; constructor
  · rintro ⟨⟨x, y⟩, p, rfl⟩; obtain ⟨i, j⟩ := (pair_mem (x, y)).1 p;
    obtain rfl : y=locus i := j; cases i <;> solve | right; exact ⟨_,rfl⟩ | left; exact ⟨_,rfl⟩
  rintro (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact ⟨_, (pair_mem _).2 ⟨true, rfl⟩, rfl⟩
  exact ⟨_, (pair_mem _).2 ⟨false, rfl⟩, rfl⟩

lemma core_subset (b : Bool) : range (P.corePoint b) ⊆ (P.rimLink (corePair u)).sheet.support := by
  rw [P.support_corePair]; cases b; exact subset_union_right; exact subset_union_left

lemma core_preconnected (b : Bool) : IsPreconnected (range (P.corePoint b)) :=
  isPreconnected_range ((continuousOn_univ.mp (fun v _ => P.embedding.continuousOn v
          ((P.total).symm ▸ Set.mem_univ v)|>.continuousAt (P.embedding.open_source.mem_nhds
    ((P.total).symm ▸ Set.mem_univ v)) |>.continuousWithinAt)).comp (Continuous.prodMk continuous_id continuous_const))

lemma corePoint_frame (z v) (t : SolidTorusModel) :
    (P.rimLink (corePair u)).sheet.frame (P.corePoint v z)
    (P.embedding.tangent (z, locus v) t) = basisOn v t.2 :=
      (P.rimLink_frame (corePair u) (z, locus v) t).trans (pair_frame t z v)

lemma corePoint_charge (x : Circle) (b) :
    determinant (corePair u) (x, locus b) = (basisOn b).toContinuousLinearMap.det :=
  congrArg ContinuousLinearMap.det (DFunLike.ext _ _ fun z => pair_frame (diskInclusion z) x b)

lemma corePoint_pos (r : ℝ) : hits r (corePair u) plus = {locus true} := by
  have i (b) := corePoint_charge u (Circle.exp r) b
  have e : plus (determinant (corePair u) (Circle.exp r, locus true)) :=
    i true ▸ (show 0 < _ from (show (basisOn true).toContinuousLinearMap.det =
          1 from LinearMap.det_id) ▸ (zero_lt_one (α := ℝ)))
  ext x; constructor
  · rintro ⟨y, p⟩; obtain ⟨b, j⟩ := (pair_mem _).1 y
    cases show x = locus b from j
    cases b; exact ((lt_trans p ((i false) ▸ basisOn_det)).false).elim; rfl
  rintro (m : x = locus true); subst x; exact ⟨(pair_mem _).2 ⟨true, rfl⟩, e⟩

lemma corePoint_neg (r : ℝ) : hits r (corePair u) minus = {locus false} := by
  have i (b) := corePoint_charge u (Circle.exp r) b
  have e : minus (determinant (corePair u) (Circle.exp r, locus false)) := i false ▸ basisOn_det
  ext x; constructor
  · rintro ⟨y, p⟩; obtain ⟨b, j⟩ := (pair_mem _).1 y; obtain rfl : x = locus b := j
    cases b; rfl
    exact ((lt_trans ((i true) ▸ (show (basisOn true).toContinuousLinearMap.det =
            1 from LinearMap.det_id) ▸ (zero_lt_one (α := ℝ))) p).false).elim
  rintro (m : x = locus false); subst x; exact ⟨(pair_mem _).2 ⟨false, rfl⟩, e⟩

variable {H : BallOperations}

def dotDifference (d : DotAction H) : Module.End ℂ (FiberSpace H P (corePair u)) :=
  d.onTotal _ (P.corePoint true 1)-d.onTotal _ (P.corePoint false 1)

lemma meridianOperator_dotDifference (d : DotAction H) (w : d.SlideLaws) (r : ℝ) :
    P.meridianOperator r d (corePair u) = P.dotDifference u d := by
  have p (b) :=
    w.equal_on_connected (P.rimLink (corePair u)) _ (P.core_subset u b) (P.core_preconnected b) _
      (mem_range_self (Circle.exp r)) _ (mem_range_self (1 : Circle))
  unfold meridianOperator dotDifference sumDots
  rw [corePoint_pos, corePoint_neg, finsum_mem_singleton, finsum_mem_singleton]; exact congrArg₂ _ (p true) (p false)

lemma meridianOperator_identity (d : DotAction H) (R r : ℝ) :
    P.meridianOperator r d (emptyBoundaryLink R) = 0 := by
  have e (φ : ℝ→ Prop) : hits r (emptyBoundaryLink R) φ=∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ q => q.1
  unfold meridianOperator sumDots; rw [e, e]; simp

lemma rimLink_empty (R : ℝ) : P.rimLink (emptyBoundaryLink R) = FramedLink.empty :=
  FramedLink.ext (FramedSubmanifold.pushforward_empty _)

-- A variant choice of planar coordinates allowed here.
def Planar (P : AxisChart) :=
  ∃ f : Manifold.SmoothPartialEquiv (ℂ × ℝ) (Euclidean 3) (ℂ × ℝ) ThreeSphere,
  f.source = univ ∧ (P.embedding : OpenSolidTorus→ ThreeSphere) = (radialCoordinates.trans f)

-- In particular these are *distinct* planar circles in f, ordered. prove inequality.
lemma core_radii_order :
    0 < Real.exp (ParallelTori.axis 0 false) ∧ Real.exp (ParallelTori.axis 0 false) <
      Real.exp (ParallelTori.axis 0 true) := by
  rw [Real.exp_lt_exp]; exact ⟨Real.exp_pos _, by norm_num [ParallelTori.axis]⟩

end AxisChart

namespace CorePair

abbrev MatTwo := Matrix (Fin 2) (Fin 2) ℂ

abbrev loweringMatrix : MatTwo := !![0, 0;1, 0]
-- Unit matrix coordinate (i,j) with q(i)-q(j).
def quantumWeight (i : Fin 2) : ℤ := -1 + 2 * (i.val : ℤ)

-- Elementary crossingless two-circle disk test.
structure MatrixModel (R : ℝ) (u : OppositeFramings.outRadius < R) (H : BallOperations)
    (d : DotAction H) (P : AxisChart) where
  coordinates : P.FiberSpace H (corePair u) ≃ₗ[ℂ] MatTwo
  homogeneous_units (i j : Fin 2) : coordinates.symm (Matrix.single i j 1) ∈ LinearMap.range (includeLabel H (P.rimLink (corePair u)) (0, quantumWeight i-quantumWeight j))
  left_dot (x) : coordinates (d.onTotal _ (P.corePoint true 1) x) = loweringMatrix * coordinates x
  right_dot (x) : coordinates (d.onTotal _ (P.corePoint false 1) x) = coordinates x * loweringMatrix

/-- Local disk group facts needed (hypotheses). -/
structure FiberModels (H : BallOperations) (d : DotAction H) where
  finite (L : FramedLink) : FiniteDimensional ℂ (Fiber H L)
  vacuumData : H.VacuumAxioms
  unit_ne_zero : vacuumData.unitLabel ≠ 0
  planarCorePair (R : ℝ) (u : OppositeFramings.outRadius < R) (P : AxisChart) : P.Planar → MatrixModel R u H d P

end CorePair

end

end OAI.Geometry.Skein.Sector.Meridian.Transport
