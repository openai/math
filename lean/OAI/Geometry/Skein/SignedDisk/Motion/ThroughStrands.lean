import OAI.Geometry.Skein.SignedDisk.Motion.Overpass

/-!
Separating the two factors reduces a closed overpass to transport past through strands.
-/

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-! Isolating a closed sector variable in front of another factor. -/
section

open OAI.Geometry.Skein.SignedDisk.WebSector (Base BoundaryDegree)
variable {a b c d g h i j k : WebSector.BoundaryDegree} {τ : Base}

abbrev ClosedComplexes (τ : Base) :=
  WebComplexes τ (MovieMap.boundaryDegree SignedDisk.emptyBoundary)
    (MovieMap.boundaryDegree SignedDisk.emptyBoundary)

variable (x : ClosedComplexes τ) (y : WebComplexes τ a b)

def insertUnitBelow :
    HomologyIso (closedBelow x y) (ResolutionCube.stack (closedBelow x (unitComplex τ a)) y) :=
  ((sideIsos (gl _) (gl _) (stackRightUnitIso x).symm (stackLeftUnitIso y).symm).trans
    (interchangeIso (gl _) (gl _) (gl _) ..)).trans
    (stackIsos (identityIso _) (sideLeftUnitIso y))

def insertUnitAbove :
    HomologyIso (closedAbove x y) (ResolutionCube.stack (closedAbove x (unitComplex τ a)) y) :=
  ((sideIsos (gr _) (gr _) (stackLeftUnitIso y).symm (stackRightUnitIso x).symm).trans
    (interchangeIso (gr _) (gr _) (gr _) ..)).trans
    (stackIsos (identityIso _) (sideRightUnitIso y))

variable {x y} {x' : ClosedComplexes τ} {y' : WebComplexes τ a b}
  (f : HomologyMap x x') (g : HomologyMap y y')

lemma center (x : WebComplexes τ a b) : HomogeneousInDegreeZero (identityMap x) :=
  ⟨0, (identityIso x).degree⟩

lemma insertUnitBelow_square :
    Square (insertUnitBelow x y) (insertUnitBelow x' y') (sideMaps (gl _) (gl _) f g)
      (stackMaps (sideMaps (gl _) (gl _) f (identityMap _)) g) :=
  ((sideMaps_square _ _ (xRight_square f).symm (xLeft_square g).symm).trans
    (crossXY_square (gl _) (gl _) (gl _) _ _ _ _ (.inl (center _)))).trans
    (stackMaps_square (.refl _) (yLeft_square g))

lemma insertUnitAbove_square (e : HomogeneousInDegreeZero f ∨ HomogeneousInDegreeZero g) :
    Square (insertUnitAbove x y) (insertUnitAbove x' y') (sideMaps (gr _) (gr _) g f)
      (stackMaps (sideMaps (gr _) (gr _) (identityMap _) f) g) :=
  ((sideMaps_square _ _ (xLeft_square g).symm (xRight_square f).symm).trans
    (crossXY_square (gr _) (gr _) (gr _) _ _ _ _ e.symm)).trans
    (stackMaps_square (.refl _) (yRight_square g))

lemma insertUnitBelow_cert (m : MarkedComplex x) (n : MarkedComplex y) :
    LiftsToMarkedLayout (m.side (gl _) (gl _) n)
      ((m.side (gl _) (gl _) (.wire τ a)).stack n)
      (insertUnitBelow x y) :=
  (((LiftsToMarkedLayout.xRight m).symm.side _ _ (LiftsToMarkedLayout.xLeft n).symm).trans
    (LiftsToMarkedLayout.crossXY (gl _) (gl _) (gl _) _ _ _ _)).trans
    (LiftsToMarkedLayout.stack (.identityIso _) (.yLeft n))

lemma insertUnitAbove_cert (m : MarkedComplex x) (n : MarkedComplex y) :
    LiftsToMarkedLayout (n.side (gr _) (gr _) m)
      (((MarkedComplex.wire τ a).side (gr _) (gr _) m).stack n)
      (insertUnitAbove x y) :=
  (((LiftsToMarkedLayout.xLeft n).symm.side _ _ (LiftsToMarkedLayout.xRight m).symm).trans
    (LiftsToMarkedLayout.crossXY (gr _) (gr _) (gr _) _ _ _ _)).trans
    (LiftsToMarkedLayout.stack (.identityIso _) (.yRight n))

abbrev UnitSlide (a : WebSector.BoundaryDegree) (x : ClosedComplexes τ) :=
  HomologyIso (closedBelow x (unitComplex τ a)) (closedAbove x (unitComplex τ a))

/-- Sweeping only against the left feet. -/
def extendSlide (p : UnitSlide a x) (y : WebComplexes τ a b) :
    HomologyIso (closedBelow x y) (closedAbove x y) :=
  ((insertUnitBelow x y).trans (stackIsos p (identityIso y))).trans (insertUnitAbove x y).symm

lemma extendSlide_square {p : UnitSlide a x} {q : UnitSlide a x'}
    (h : Square p q (sideMaps (gl _) (gl _) f (identityMap _)) (sideMaps (gr _) (gr _)
          (identityMap _) f))
    (e : HomogeneousInDegreeZero f ∨ HomogeneousInDegreeZero g) :
    Square (extendSlide p y) (extendSlide q y')
      (sideMaps (gl _) (gl _) f g) (sideMaps (gr _) (gr _) g f) :=
  ((insertUnitBelow_square f g).trans (stackMaps_square h (.refl g))).trans
    (insertUnitAbove_square f g e).symm

variable (τ) (u : Loop) (v : Tangle A B)

def slidePastUnit (p : Ends A) : UnitSlide (MovieMap.boundaryDegree A) (u.value τ) :=
  ((sideIsos (gl _) (gl _) (identityIso _) (BaseChange.strand τ p)).trans (overpassIso ..)).trans
    (sideIsos (gr _) (gr _) (BaseChange.strand τ p) (identityIso _)).symm

lemma surrounds {S : Morita.BundledCategory} {x y z w : S}
    (a : S.Iso x y) (b : S.Iso y z) (c : S.Iso w z) :
    Commutes a c ((a.trans b).trans c.symm) b := by
  unfold Commutes; rw [assoc, symm_trans, trans_refl]

lemma slidePastUnit_overpassIso (p : Ends A) :
    Commutes
      (sideIsos (gl _) (gl _) (identityIso (u.value τ)) (BaseChange.strand τ p))
      (sideIsos (gr _) (gr _) (BaseChange.strand τ p) (identityIso (u.value τ)))
      (slidePastUnit τ u p)
      (overpassIso τ u p.strand) :=
  surrounds ..

lemma Overpass.overpassIso_frame (h : Overpass u v) :
    Commutes (h.enter τ) (h.leave τ)
      (overpassIso τ u v) (h.family.familyTransport τ (-1) 1) := by
  rw [← h.transportIso_overpassIso]
  exact surrounds ..

end

section

lemma range_source (v : Tangle A B) :
    v.source.strand.range ⊆ v.range := by
  rintro _ ⟨p, m, rfl⟩
  refine ⟨(-1, p.2), support_restrict ?_, rfl⟩
  intro e
  apply m
  exact ContinuousLinearMap.ext fun _ => DFunLike.congr_fun e _

variable {u : Loop} {v : Tangle A B}

lemma splitfront (t : AdjacentIntervals) (u : Loop) (v : Tangle A B) (a : PlanarRescaling)
    (p : Ends A) (e : p.field = v.leftEnd) :
    ((u.fit t.left).place a).field + (v.fit t.right).field =
      t.join ((u.place a).field + p.strand.field) v.field := by
  rw [Tangle.fit_place]
  let z : Ends emptyBoundary := Ends.empty
  rw [← Tangle.stack_strand _ z (by exact east _) t, ← Tangle.strand_stack v p e t]
  change t.join _ _ + t.join _ _ = _
  rw [← t.join_add]
  have q : z.strand.field = 0 := by
    funext p; exact ContinuousLinearMap.ext fun _ => rfl
  rw [q, zero_add]

namespace Overpass

variable (h : Overpass u v)

def sub (u' : Loop) (v' : Tangle C D)
    (a : u'.range ⊆ u.range) (b : v'.range ⊆ v.range) :
    Overpass u' v' where
  path := h.path
  plot := h.plot
  «over» t := by
    have z := h.over t
    rw [Over, placed_range] at z ⊢
    exact fun _ m _ n => z (image_mono a m) (b n)
  start := by
    have z := h.start
    rw [lower, placed_range] at z ⊢
    exact fun _ m _ n => z (image_mono a m) (b n)
  finish := by
    have z := h.finish
    rw [lower, placed_range] at z ⊢
    exact fun _ m _ n => z (b m) (image_mono a n)

def front : Overpass u v.source.strand :=
  h.sub _ _ Subset.rfl (range_source v)

lemma joinable (s) : (h.front.atTime s).rightEnd = v.leftEnd :=
  (h.front.over s).east_eq

variable (t : AdjacentIntervals)

def fork : Overpass (u.fit t.left) (v.fit t.right) :=
  h.sub _ _ (u.range_fit _) (v.range_fit _)

lemma stack_atTime (s) :
    (h.front.atTime s).stack v (h.joinable s) t = (h.fork t).atTime s :=
  Tangle.ext (splitfront t u v (h.path s) v.source rfl).symm

variable (τ : WebSector.Base)

def comparisonAtCut (s : ℝ) :
    HomologyIso (stack ((h.front.atTime s).value τ) (v.value τ))
      (((h.fork t).atTime s).value τ) :=
  (BaseChange.stack τ _ _ (h.joinable s) t).trans (align τ (h.stack_atTime t s))

lemma comparisonAtCut_square (r s) :
    Commutes (h.comparisonAtCut t τ r) (h.comparisonAtCut t τ s)
      (stackIsos (h.front.family.familyTransport τ r s) (identityIso _))
      ((h.fork t).family.familyTransport τ r s) := by
  have f := h.front.family
  have g := f.stack v.plot_const (h.joinable) t.plot_const
  have a := (f.familyTransport_stack τ v.plot_const (h.joinable) t.plot_const r s).trans
    (g.familyTransport_congr τ (h.fork t).family (h.stack_atTime t) r s)
  rw [Tangle.IsFamily.familyTransport_const] at a
  exact a

end Overpass

end

section

lemma range_cover {v : Tangle A B} (j : Sharpening v) :
    ∃ T, Bornology.IsBounded T ∧ v.range ⊆ T ∧ ∀ r, (j.step r).range ⊆ T := by
  obtain ⟨T, c, s⟩ := j.isotopy.steps.tangleFamily.uniformlyBounded
  have g r : (j.step r).range ⊆ T := (s r).image_subset
  exact ⟨T, c.isBounded, j.start ▸ g (-1), g⟩

abbrev throughSharpening (p : Ends A) := Sharpening.wire p.strand p.edge.via

lemma through_events_empty (p : Ends A) : (throughSharpening p).sharpTangle.criticalLevels = ∅ :=
  via_criticalLevels _ p.edge.via

structure SeparatedPaths (u : Loop) (v : Tangle A B) where
  overpass : Overpass u v
  lowerRoute : Sharpening u
  upperRoute : Sharpening v
  left : ∀ r, ((lowerRoute.step r).place (overpass.path (-1))).lower (upperRoute.step r)
  right : ∀ r, (upperRoute.step r).lower ((lowerRoute.step r).place (overpass.path 1))

namespace SeparatedPaths

lemma nonempty (u : Loop) (v : Tangle A B) : Nonempty (SeparatedPaths u v) := by
  obtain ⟨i⟩ := Sharpening.some u
  obtain ⟨j⟩ := Sharpening.some v
  obtain ⟨_, s, a, c⟩ := range_cover i
  obtain ⟨_, t, b, d⟩ := range_cover j
  obtain ⟨l⟩ := OverpassPath.nonempty s t
  exact ⟨⟨l.overpass a b, i, j, fun r => (l.overpass (c r) (d r)).start,
    fun r => (l.overpass (c r) (d r)).finish⟩⟩

variable {u : Loop} {v : Tangle A B} (s : SeparatedPaths u v)

lemma contains_source (r) : v.source.strand.range ⊆ (s.upperRoute.step r).range := by
  have e : v.source = (s.upperRoute.step r).source := Ends.ext (s.upperRoute.posts r).1.symm
  rw [e]
  exact range_source _

lemma headL : (s.lowerRoute.place (s.overpass.path (-1))).Gap (throughSharpening v.source) := by
  constructor
  · intro r
    rw [Sharpening.step_place, Sharpening.step_wire, lower]
    exact fun _ m _ n => (lower _ _).mp (s.left r) m (s.contains_source r n)
  · rw [through_events_empty]; exact disjoint_empty _

lemma headR : (throughSharpening v.source).Gap (s.lowerRoute.place (s.overpass.path 1)) := by
  constructor
  · intro r
    rw [Sharpening.step_place, Sharpening.step_wire, lower]
    exact fun _ m _ n => (lower _ _).mp (s.right r) (s.contains_source r m) n
  · rw [through_events_empty]; exact empty_disjoint _

variable (t : AdjacentIntervals)

lemma separate (a : PlanarRescaling) :
    Disjoint ((s.lowerRoute.fit t.left).place a).sharpTangle.criticalLevels
      (s.upperRoute.fit t.right).sharpTangle.criticalLevels := by
  change Disjoint (((s.lowerRoute.sharpTangle.fit t.left).place a).criticalLevels)
    ((s.upperRoute.sharpTangle.fit t.right).criticalLevels)
  rw [Tangle.criticalLevels_place]
  exact Set.disjoint_left.mpr fun _ m n =>
    lt_asymm (Tangle.width_fit m).2 (t.gap.trans_lt (Tangle.width_fit n).1)

lemma aftL :
    ((s.lowerRoute.fit t.left).place (s.overpass.path (-1))).Gap (s.upperRoute.fit t.right) := by
  refine ⟨fun r => ?_, s.separate t _⟩
  rw [Sharpening.step_place, Sharpening.step_fit, Sharpening.step_fit, Tangle.fit_place, lower]
  exact fun _ m _ n => (lower _ _).mp (s.left r)
    (Tangle.range_fit _ _ m) (Tangle.range_fit _ _ n)

lemma aftR :
    (s.upperRoute.fit t.right).Gap ((s.lowerRoute.fit t.left).place (s.overpass.path 1)) := by
  refine ⟨fun r => ?_, (s.separate t _).symm⟩
  rw [Sharpening.step_place, Sharpening.step_fit, Sharpening.step_fit, Tangle.fit_place, lower]
  exact fun _ m _ n => (lower _ _).mp (s.right r)
    (Tangle.range_fit _ _ m) (Tangle.range_fit _ _ n)

end SeparatedPaths

end

/-! The two end comparisons in the compression argument. -/
section

open OAI.Geometry.Skein.SignedDisk.WebSector (Base)
variable {u : Loop} {v : Tangle A B}

namespace Overpass

variable (h : Overpass u v) (τ : Base)

def startPath :
    HomologyIso (closedBelow (u.value τ) (unitComplex τ (MovieMap.boundaryDegree A)))
      ((h.front.atTime (-1)).value τ) :=
  (sideIsos (gl _) (gl _) (identityIso _) (BaseChange.strand τ _)).trans (h.front.enter τ)

def endPath :
    HomologyIso (closedAbove (u.value τ) (unitComplex τ (MovieMap.boundaryDegree A)))
      ((h.front.atTime 1).value τ) :=
  (sideIsos (gr _) (gr _) (BaseChange.strand τ _) (identityIso _)).trans (h.front.leave τ)

lemma rising :
    Commutes (h.startPath τ) (h.endPath τ)
      (slidePastUnit τ u v.source)
      (h.front.family.familyTransport τ (-1) 1) :=
  (slidePastUnit_overpassIso ..).trans (Overpass.overpassIso_frame ..)

end Overpass

namespace SeparatedPaths

variable (s : SeparatedPaths u v) (t : AdjacentIntervals) (τ : Base)

attribute [local irreducible] Tangle.fit Tangle.place

lemma stepL (r : ℝ) :
    ((s.overpass.front.low.sharpening s.headL).stack s.upperRoute (s.overpass.joinable (-1)) t).step
      r =
      ((s.overpass.fork t).low.sharpening (s.aftL t)).step r := by
  rw [Sharpening.step_stack]
  apply Tangle.ext
  rw [((s.overpass.fork t).low.step (s.aftL t) r).conormalField, Sharpening.step_place,
    Sharpening.step_fit, Sharpening.step_fit]
  change t.join _ _ = _
  rw [(s.overpass.front.low.step s.headL r).conormalField, Sharpening.step_place,
      Sharpening.step_wire]
  exact (splitfront _ _ _ _ _ (s.upperRoute.posts r).1.symm).symm

lemma startPath_cert (f : EventLabels) :
    LiftsToMarkedLayout ((s.lowerRoute.label τ f).side (gl _) (gl _)
        (.wire τ (MovieMap.boundaryDegree A)))
      ((s.overpass.front.low.sharpening s.headL).label τ f) (s.overpass.startPath τ) :=
  (LiftsToMarkedLayout.side (gl _) (gl _) (.identityIso (s.lowerRoute.label τ f))
    (Sharpening.baseChange_wire τ _ v.source.edge.via f)).trans
    (((s.lowerRoute.baseChange_place τ (s.overpass.path (-1)) f).side (gl _) (gl _)
          (.identityIso _)).trans
      (s.overpass.front.low.cert τ s.headL f))

attribute [local irreducible] BaseChange.place BaseChange.stack BaseChange.fit

lemma compareL :
    ((insertUnitBelow (u.value τ) (v.value τ)).trans
        (stackIsos (s.overpass.startPath τ) (identityIso _))).trans (s.overpass.comparisonAtCut t τ (-1)) =
    (sideIsos (gl _) (gl _) (BaseChange.fit τ u t.left) (BaseChange.fit τ v t.right)).trans
        ((s.overpass.fork t).enter τ) := by
  unfold Overpass.comparisonAtCut
  rw [← assoc]
  exact Sharpening.compare _ _ _ (s.stepL t)
    (((insertUnitBelow_cert _ _).trans ((s.startPath_cert τ _).stack (.identityIso _))).trans
      (Sharpening.baseChange_stack τ _ _ _ _ _))
    (((s.lowerRoute.baseChange_fit τ _ _).side (gl _) (gl _) (s.upperRoute.baseChange_fit τ _ _)).trans
      (((Sharpening.baseChange_place τ _ _ _).side (gl _) (gl _) (.identityIso _)).trans
        ((s.overpass.fork t).low.cert τ (s.aftL t) _)))

lemma stepR (r : ℝ) :
    ((s.overpass.front.high.sharpening s.headR).stack s.upperRoute (s.overpass.joinable 1) t).step
      r =
      ((s.overpass.fork t).high.sharpening (s.aftR t)).step r := by
  rw [Sharpening.step_stack]
  apply Tangle.ext
  rw [((s.overpass.fork t).high.step (s.aftR t) r).conormalField, Sharpening.step_place,
    Sharpening.step_fit, Sharpening.step_fit, add_comm]
  change t.join _ _ = _
  rw [(s.overpass.front.high.step s.headR r).conormalField, Sharpening.step_place,
      Sharpening.step_wire, add_comm]
  exact (splitfront _ _ _ _ _ (s.upperRoute.posts r).1.symm).symm

lemma endPath_cert (f : EventLabels) :
    LiftsToMarkedLayout ((MarkedComplex.wire τ (MovieMap.boundaryDegree A)).side (gr _) (gr _)
        (s.lowerRoute.label τ f))
      ((s.overpass.front.high.sharpening s.headR).label τ f) (s.overpass.endPath τ) :=
  (LiftsToMarkedLayout.side (gr _) (gr _) (Sharpening.baseChange_wire τ _ v.source.edge.via f)
    (.identityIso (s.lowerRoute.label τ f))).trans
    ((LiftsToMarkedLayout.side (gr _) (gr _) (.identityIso _) (s.lowerRoute.baseChange_place τ
            (s.overpass.path 1) f)).trans
      (s.overpass.front.high.cert τ s.headR f))

lemma compareR :
    ((insertUnitAbove (u.value τ) (v.value τ)).trans
        (stackIsos (s.overpass.endPath τ) (identityIso _))).trans (s.overpass.comparisonAtCut t τ 1) =
    (sideIsos (gr _) (gr _) (BaseChange.fit τ v t.right) (BaseChange.fit τ u t.left)).trans
        ((s.overpass.fork t).leave τ) := by
  unfold Overpass.comparisonAtCut
  rw [← assoc]
  exact Sharpening.compare _ _ _ (s.stepR t)
    (((insertUnitAbove_cert _ _).trans ((s.endPath_cert τ _).stack (.identityIso _))).trans
      (Sharpening.baseChange_stack τ _ _ _ _ _))
    (((s.upperRoute.baseChange_fit τ _ _).side (gr _) (gr _) (s.lowerRoute.baseChange_fit τ _ _)).trans
      ((LiftsToMarkedLayout.side (gr _) (gr _) (.identityIso _) (Sharpening.baseChange_place τ _ _ _)).trans
        ((s.overpass.fork t).high.cert τ (s.aftR t) _)))

end SeparatedPaths

end

section

open OAI.Geometry.Skein.SignedDisk.WebSector (Base)
variable (τ : Base)

lemma align_rev {u v : Tangle A B} {r : HomologyIso (u.value τ) (v.value τ)}
    {e : v = u}
    (h : r.trans (align τ e) = identityIso _) :
    r = align τ e.symm := by
  subst v
  rw [align_self, trans_refl] at h
  exact h

lemma overpassIso_congr {u u' : Loop} {v v' : Tangle A B} (e : u = u') (d : v = v') :
    Commutes
      (sideIsos (gl _) (gl _) (align τ e) (align τ d))
      (sideIsos (gr _) (gr _) (align τ d) (align τ e))
      (overpassIso τ u v)
      (overpassIso τ u' v') := by
  subst e d
  rw [align_self, align_self, sideIsos_identityIso, sideIsos_identityIso]
  exact .refl _

variable (u : Loop) (v : Tangle A B)

private def RespectsRescaling (a b : Subinterval) : Prop :=
    Commutes
      (sideIsos (gl _) (gl _) (BaseChange.fit τ u a) (BaseChange.fit τ v b))
      (sideIsos (gr _) (gr _) (BaseChange.fit τ v b) (BaseChange.fit τ u a))
      (overpassIso τ u v)
      (overpassIso τ (u.fit a) (v.fit b))

private lemma fit_familyTransport {u : Tangle A B}
    {a : J → Subinterval} (x : Subinterval.plot a) (r s : J) :
    (BaseChange.fit τ u (a r)).trans ((u.plot_const.fit x).familyTransport τ r s) =
      BaseChange.fit τ u (a s) := by
  rw [← u.plot_const.familyTransport_fit τ x r s, Tangle.IsFamily.familyTransport_const, refl_trans]

private lemma fit_all (a b : Subinterval) : RespectsRescaling τ u v a b := by
  suffices g : ∀ {a b : ℝ → Subinterval}, Subinterval.plot a → Subinterval.plot b →
      RespectsRescaling τ u v (a (-1)) (b (-1)) → RespectsRescaling τ u v (a 1) (b 1) by
    have f := g (Subinterval.one.blend_plot a) (Subinterval.one.blend_plot b)
    rw [Subinterval.blend_left, Subinterval.blend_left, Subinterval.blend_right,
        Subinterval.blend_right] at f
    apply f
    unfold RespectsRescaling
    rw [align_rev τ (BaseChange.fit_one τ u), align_rev τ (BaseChange.fit_one τ v)]
    exact overpassIso_congr ..
  intro a b x y h
  have e :=
    Commutes.trans h (overpassIso_familyTransport τ (u.plot_const.fit x) (v.plot_const.fit y)
        (-1) 1)
  rw [← sideIsos_trans, ← sideIsos_trans, fit_familyTransport τ x, fit_familyTransport τ y] at e
  exact e

lemma overpassIso_extendSlide :
    overpassIso τ u v = extendSlide (slidePastUnit τ u v.source) (v.value τ) := by
  obtain ⟨s⟩ := SeparatedPaths.nonempty u v
  let t := AdjacentIntervals.mid
  have e := (((surrounds (insertUnitBelow ..) _ (insertUnitAbove ..)).trans
    ((s.overpass.rising τ).byX (.refl (identityIso (v.value τ))))).trans
    (s.overpass.comparisonAtCut_square t τ (-1) 1))
  rw [s.compareL, s.compareR] at e
  exact Commutes.unique
    ((fit_all τ u v t.left t.right : Commutes ..).trans
       (Overpass.overpassIso_frame τ _ _ (s.overpass.fork t))) e

end

section

open OAI.Geometry.Skein.SignedDisk.WebSector (Base BoundaryDegree)
variable {a b c d g h i j k : WebSector.BoundaryDegree} {τ : Base}

variable (τ)

abbrev emptyLoop : Loop := Ends.empty.strand

def emptySlide (a : WebSector.BoundaryDegree) :
    UnitSlide a (unitComplex τ (MovieMap.boundaryDegree SignedDisk.emptyBoundary)) :=
  (sideUnitIso (gl a) τ).trans (sideUnitIso (gr a) τ).symm

private lemma emptyLoop_none (b : PlanarRescaling) : (emptyLoop.place b).field = 0 := by
  funext _
  exact ContinuousLinearMap.ext fun _ => rfl

variable (p : Ends A) (h : Overpass emptyLoop p.strand)

lemma emptyLoops (t) : PreservesOrder (h.atTime t).field A := by
  change PreservesOrder ((emptyLoop.place _).field + p.strand.field) _
  rw [emptyLoop_none, zero_add]
  exact p.edge.via

private lemma inL :
    let k := BaseChange.wire τ _ (emptyLoops p h (-1))
    (sideIsos (gl _) (gl _) (BaseChange.strand τ Ends.empty) (BaseChange.strand τ p)).trans
      (h.enter τ) = (sideUnitIso (gl _) τ).trans k := by
  dsimp only [Overpass.enter, BaseChange.strand]
  rw [← assoc, ← sideIsos_trans, trans_refl, BaseChange.wire_place]
  exact Juxtaposed.baseChange_wire τ h.low _ _

private lemma inR :
    let k := BaseChange.wire τ _ (emptyLoops p h 1)
    (sideIsos (gr _) (gr _) (BaseChange.strand τ p) (BaseChange.strand τ Ends.empty)).trans
      (h.leave τ) = (sideUnitIso (gr _) τ).trans k := by
  dsimp only [Overpass.leave, BaseChange.strand]
  rw [← assoc, ← sideIsos_trans, trans_refl, BaseChange.wire_place]
  exact Juxtaposed.baseChange_wire τ h.high _ _

private lemma emptyLoop_overpassIso (p : Ends A) :
    Commutes
      (sideIsos (gl _) (gl _) (BaseChange.strand τ Ends.empty) (BaseChange.strand τ p))
      (sideIsos (gr _) (gr _) (BaseChange.strand τ p) (BaseChange.strand τ Ends.empty))
      (emptySlide τ (MovieMap.boundaryDegree A))
      (overpassIso τ emptyLoop p.strand) := by
  obtain ⟨h⟩ := overpass_nonempty emptyLoop p.strand
  have e : Commutes
      ((sideUnitIso (gl _) τ).trans (BaseChange.wire τ _ (emptyLoops p h (-1))))
      ((sideUnitIso (gr _) τ).trans (BaseChange.wire τ _ (emptyLoops p h 1)))
      (emptySlide τ (MovieMap.boundaryDegree A)) (h.family.familyTransport τ (-1) 1) := by
    unfold Commutes emptySlide
    rw [assoc, symm_trans_trans, assoc, h.family.familyTransport_wire τ (emptyLoops p h)]
  rw [← inL, ← inR] at e
  have f := e.trans (Overpass.overpassIso_frame ..).reverse
  rw [assoc, trans_symm, trans_refl, assoc, trans_symm, trans_refl] at f
  exact f

lemma slidePastUnit_emptyLoop :
    Commutes
      (sideIsos (gl _) (gl _) (BaseChange.strand τ Ends.empty) (identityIso _))
      (sideIsos (gr _) (gr _) (identityIso _) (BaseChange.strand τ Ends.empty))
      (emptySlide τ (MovieMap.boundaryDegree A))
      (slidePastUnit τ emptyLoop p) := by
  have g := (slidePastUnit_overpassIso τ emptyLoop p).reverse
  rw [← sideIsos_symm, ← sideIsos_symm] at g
  have e := (emptyLoop_overpassIso τ p).trans g
  rw [← sideIsos_trans, ← sideIsos_trans, symm_refl, trans_refl, trans_symm] at e
  exact e

end

/-! Suffices to sweep high closed *round rods* over through strands. -/
section

open OAI.Geometry.Skein.SignedDisk.WebSector (Base BoundaryDegree)
variable {a b c d g h i j k : WebSector.BoundaryDegree} {τ : Base}

structure NaturalUnitSlide (τ : Base) (a : WebSector.BoundaryDegree) where
  turn : ∀ x : ClosedComplexes τ, UnitSlide a x
  square : ∀ {x y : ClosedComplexes τ} (f : HomologyMap x y),
    Square (turn x) (turn y)
      (sideMaps (gl _) (gl _) f (identityMap _))
      (sideMaps (gr _) (gr _) (identityMap _) f)

lemma existsPlacement (u : Loop) :
    ∃ (v : BasedTangle .empty .empty) (a : PlanarRescaling), u.place a = v.toTangle := by
  obtain ⟨r, h⟩ := u.compact_range.bddAbove_image
    (show Continuous (fun p : TransversePlane => p.1^2+p.2^2) by fun_prop).continuousOn
  obtain ⟨s, t⟩ := exists_gt (max r 1)
  have t₁ := lt_of_le_of_lt (le_max_left ..) t
  have t₂ := lt_of_le_of_lt (le_max_right ..) t
  let b : Scale := ⟨s⁻¹, 0, by exact inv_pos.mpr (zero_lt_one.trans t₂)⟩
  let a : PlanarRescaling := ⟨b, b⟩
  have g : (u.place a).range ⊆ openDisk := by
    rw [placed_range]
    rintro _ ⟨p, m, rfl⟩
    change (0+s⁻¹*p.1)^2+(0+s⁻¹*p.2)^2 < 1
    have z := lt_of_le_of_lt (h (mem_image_of_mem _ m)) t₁
    change p.1^2+p.2^2 < s at z
    have s₀ := zero_lt_one.trans t₂
    field_simp
    nlinarith
  exact ⟨⟨u.place a, west _, east _, image_subset_iff.mp g⟩, a, rfl⟩

namespace NaturalUnitSlide
variable (p : Ends A) (w : NaturalUnitSlide τ (MovieMap.boundaryDegree A))

def AgreesOnTangle (u : Loop) : Prop := slidePastUnit τ u p = w.turn _

lemma familyTransport {u : J → Loop} (f : Tangle.IsFamily u) (r s : J) :
    w.AgreesOnTangle p (u s) → w.AgreesOnTangle p (u r) := by
  have d := overpassIso_familyTransport τ f p.strand.plot_const r s
  rw [Tangle.IsFamily.familyTransport_const] at d
  have e := (slidePastUnit_overpassIso τ (u s) p).reverse
  rw [← sideIsos_symm, ← sideIsos_symm, symm_refl] at e
  have g := ((slidePastUnit_overpassIso τ (u r) p).trans d).trans e
  rw [← sideIsos_trans, ← sideIsos_trans, ← sideIsos_trans, ← sideIsos_trans,
    refl_trans, trans_refl, trans_refl, trans_symm] at g
  intro h; unfold AgreesOnTangle at h ⊢
  rw [h] at g
  exact g.unique (Commutes.via (w.square _)).flip

def AgreesOnTangles : Prop :=
  ∀ (u : BasedTangle .empty .empty), w.AgreesOnTangle p u.toTangle

lemma agreesOnTangle (h : w.AgreesOnTangles p) (u : Loop) : w.AgreesOnTangle p u := by
  obtain ⟨v, a, e⟩ := existsPlacement u
  have g := w.familyTransport p (u.plot_const.place (PlanarRescaling.one.blend_plot a)) (-1) 1
  rw [PlanarRescaling.blend_left, PlanarRescaling.blend_right, Tangle.place_one, e] at g
  exact g (h v)

def closedSlide (w : (a : WebSector.BoundaryDegree) → NaturalUnitSlide .special a)
    (h : ∀ {A} (p : Ends A), (w (MovieMap.boundaryDegree A)).AgreesOnTangles p) : ClosedSlide where
  slideIso x y := extendSlide ((w _).turn x) y
  natural f g := extendSlide_square f g ((w _).square f)
  agrees := by
    intro A B u v j
    rw [j.transportIso_overpassIso, overpassIso_extendSlide, agreesOnTangle v.source (w _)
        (h v.source) u]

end NaturalUnitSlide

end

open OAI.Geometry.Skein.SignedDisk.WebSector (Base BoundaryDegree)
variable {a b c d g h i j k : WebSector.BoundaryDegree} {τ : Base}

local notation "Ω" => Base.formal
local notation "σ" => Base.special

lemma reduce_split {u : Tangle A B} {v : Tangle C D} {w : Tangle E F} (d : Juxtaposed u v w) :
    (reduceSideIso d.left d.right (u.value Ω) (v.value Ω)).trans
        (reduceIso (d.baseChange Ω)) = d.baseChange σ := by
  induction d using Juxtaposed.reduce
  rfl

lemma reduce_splice (l : i = a + c) (r : j = b + d)
    {x X : WebComplexes Ω a b} {y Y : WebComplexes Ω c d}
    {z : WebComplexes σ a b} {w : WebComplexes σ c d}
    (a₀ : HomologyIso z (ResolutionCube.reduce x)) (b₀ : HomologyIso w (ResolutionCube.reduce y))
    (a₁ : HomologyIso x X) (b₁ : HomologyIso y Y) :
    ((sideIsos l r a₀ b₀).trans (reduceSideIso l r x y)).trans (reduceIso (sideIsos l r a₁ b₁)) =
      (sideIsos l r (a₀.trans (reduceIso a₁)) (b₀.trans (reduceIso b₁))).trans
        (reduceSideIso l r X Y) := by
  rw [assoc, ← reduceY_homologyIso, ← assoc, ← sideIsos_trans]

lemma reduce_boundaryConnectors (x : WebComplexes Ω a b) :
    (identityIso _).trans (reduceIso (identityIso x)) = identityIso _ := by rw [refl_trans,reduceIso_identityIso]

variable (u : Loop) (v : Tangle A B)

lemma reduce_overpassIso :
    Commutes
      (reduceSideIso (gl _) (gl _) (u.value Ω) (v.value Ω))
      (reduceSideIso (gr _) (gr _) (v.value Ω) (u.value Ω))
      (overpassIso σ u v)
      (reduceIso (overpassIso Ω u v)) := by
  obtain ⟨h⟩ := overpass_nonempty u v
  have a : (reduceSideIso (gl _) (gl _) (u.value Ω) (v.value Ω)).trans
      (reduceIso (h.enter Ω)) = h.enter σ := by
    unfold Overpass.enter
    rw [reduceIso_trans, ← assoc, ← reduceY_homologyIso, reduceIso_identityIso, assoc, reduce_split]
    rfl
  have b : (reduceSideIso (gr _) (gr _) (v.value Ω) (u.value Ω)).trans
      (reduceIso (h.leave Ω)) = h.leave σ := by
    unfold Overpass.leave
    rw [reduceIso_trans, ← assoc, ← reduceY_homologyIso, reduceIso_identityIso, assoc, reduce_split]
    rfl
  have e := (Overpass.overpassIso_frame σ u v h)
  rw [← a, ← b] at e
  have g := e.trans ((Overpass.overpassIso_frame Ω u v h).reduce.reverse)
  rw [assoc, trans_symm, trans_refl, assoc, trans_symm, trans_refl] at g
  exact g

def reduceBelow (a : BoundaryDegree) (x : ClosedComplexes Ω) :
    HomologyIso (closedBelow (ResolutionCube.reduce x) (unitComplex σ a))
      (ResolutionCube.reduce (closedBelow x (unitComplex Ω a))) :=
  (sideIsos (gl _) (gl _) (identityIso _) (reduceUnitIso a)).trans (reduceSideIso _ _ _ _)

def reduceAbove (a : BoundaryDegree) (x : ClosedComplexes Ω) :
    HomologyIso (closedAbove (ResolutionCube.reduce x) (unitComplex σ a))
      (ResolutionCube.reduce (closedAbove x (unitComplex Ω a))) :=
  (sideIsos (gr _) (gr _) (reduceUnitIso a) (identityIso _)).trans (reduceSideIso _ _ _ _)

lemma reduce_strand (p : Ends A) :
    (reduceUnitIso _).trans (reduceIso (BaseChange.strand Ω p)) = BaseChange.strand σ p := rfl

lemma reduce_slidePastUnit (p : Ends A) :
    Commutes
      (reduceBelow (MovieMap.boundaryDegree A) (u.value Ω))
      (reduceAbove (MovieMap.boundaryDegree A) (u.value Ω))
      (slidePastUnit σ u p)
      (reduceIso (slidePastUnit Ω u p)) := by
  have g := (slidePastUnit_overpassIso σ u p).trans (reduce_overpassIso _ _)
  have a := reduce_splice (gl _) (gl _) (identityIso _) (reduceUnitIso _)
    (identityIso (u.value Ω)) (BaseChange.strand Ω p)
  have b := reduce_splice (gr _) (gr _) (reduceUnitIso _) (identityIso _)
    (BaseChange.strand Ω p) (identityIso (u.value Ω))
  rw [reduce_boundaryConnectors, reduce_strand] at a b
  have g := show Commutes _ _ _ _ from
    (congrArg₂ (fun x y => Commutes x y (slidePastUnit σ u p) (reduceIso (overpassIso Ω u p.strand))) a b).mpr g
  have e := g.trans ((slidePastUnit_overpassIso Ω u p).reduce.reverse)

  change Commutes
    (((reduceBelow (MovieMap.boundaryDegree A) (u.value Ω)).trans _).trans _) (((reduceAbove (MovieMap.boundaryDegree A) (u.value Ω)).trans _).trans _)
    _ _ at e

  rw [assoc, trans_symm, trans_refl, assoc, trans_symm, trans_refl] at e
  exact e

end

end OAI.Geometry.Skein.SignedDisk.Motion
