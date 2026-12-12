import OAI.Geometry.Skein.SignedDisk.Motion.MovingEnds

/-!
Boundary connectors carry a moving configuration past a fixed strand.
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

/-! ## Connector paths -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

namespace BoundaryPath

variable (a : BoundaryPath)

def trace (r s : ℝ) : ConormalField Space :=
  liftField (fun x => a.field (mix r s x))

lemma trace_plot {r s : J → ℝ}
    (h : ContDiff ℝ ∞ r) (k : ContDiff ℝ ∞ s) :
    TangleFamily (fun j => a.trace (r j) (s j)) := by
  have g := a.focus.comp
    (smooth_mix (h.comp contDiff_fst) (k.comp contDiff_fst) contDiff_snd)
  exact ⟨g.lift, g.regularFamily.lift_productEnds (fun i => (mix_orderedSlices i (E := ℝ)).mono
        fun _ f _ =>
    congrArg a.field (f _ _))⟩

lemma trace_w (r s) : restrict (a.trace r s) (-1) = a.field r :=
  (liftField.slice (a.focus.comp (mix_smooth r s)).regularFamily _).trans (congrArg a.field (mix_left ..))

lemma trace_e (r s) : restrict (a.trace r s) 1 = a.field s :=
  (liftField.slice (a.focus.comp (mix_smooth r s)).regularFamily _).trans (congrArg a.field (mix_right ..))

lemma trace_self (r) : a.trace r r = productRegion (a.field r) := by
  funext ⟨x, p⟩
  exact liftField.holds (a.focus.comp (mix_smooth r r)).regularFamily (x := x)
    (.of_forall fun _ => congrArg a.field (mix_self ..)) p

def raising : TanglePath a.home a where
  field := a.trace (-1)
  tangleFamily := a.trace_plot contDiff_const contDiff_id
  leftEnd _ := a.trace_w ..
  rightEnd _ := a.trace_e ..

def lowering : TanglePath a a.home where
  field t := a.trace t (-1)
  tangleFamily := a.trace_plot contDiff_id contDiff_const
  leftEnd _ := a.trace_w ..
  rightEnd _ := a.trace_e ..

lemma trace_mate (t r : ℝ) : Mate (a.trace t r) (a.trace r t) :=
  ⟨(a.trace_plot contDiff_const contDiff_const).productEnds,
    (a.trace_plot contDiff_const contDiff_const).productEnds,
    (a.trace_e ..).trans (a.trace_w ..).symm⟩

def thereBack (t r : ℝ) : ConormalField Space :=
  AdjacentIntervals.mid.join (a.trace t r) (a.trace r t)

lemma thereBack_plot {t r : J → ℝ}
    (h : ContDiff ℝ ∞ t) (k : ContDiff ℝ ∞ r) :
    TangleFamily (fun j => a.thereBack (t j) (r j)) :=
  (a.trace_plot h k).join (a.trace_plot k h) AdjacentIntervals.mid.plot_const
    (fun _ => (a.trace_mate ..).agree)

def loweringRaisingHomotopy (s : ℝ) : TanglePath a a where
  field t := a.thereBack t (mix (-1) t s)
  tangleFamily := a.thereBack_plot contDiff_id (smooth_mix contDiff_const contDiff_id contDiff_const)
  leftEnd _ := ((a.trace_mate ..).bot .mid).trans (a.trace_w ..)
  rightEnd _ := ((a.trace_mate ..).top .mid).trans (a.trace_e ..)

lemma loweringRaisingHomotopy_plot : TanglePath.plot a.loweringRaisingHomotopy :=
  a.thereBack_plot contDiff_snd (smooth_mix contDiff_const contDiff_snd contDiff_fst)

lemma loweringRaisingHomotopy_neg_one : a.loweringRaisingHomotopy (-1) = a.lowering.stack a.raising .mid := by
  refine TanglePath.ext (funext fun t => ?_)
  change a.thereBack t (mix (-1) t (-1)) = _
  rw [mix_left]
  rfl

lemma loweringRaisingHomotopy_one : a.loweringRaisingHomotopy 1 = .strand a := by
  refine TanglePath.ext (funext fun t => ?_)
  change a.thereBack t (mix (-1) t 1) = productRegion (a.field t)
  rw [mix_right, thereBack, trace_self, AdjacentIntervals.join_productRegion_l,
      Scale.send_productRegion]

lemma raising_start : a.raising.tip false = (a.foot false).strand :=
  Tangle.ext (a.trace_self _)

lemma lowering_start : a.lowering.tip false = (a.foot false).strand :=
  Tangle.ext (a.trace_self _)

end BoundaryPath

end

/-! Datum for cancellation along a connector. -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

def TanglePath.value (u : TanglePath a b) : EndpointComplexes a b :=
  fun i => (u.tip i).value .formal

def TanglePath.markedPath (u : TanglePath a b) : MarkedPath u.value :=
  ⟨u, fun _ => identityIso _⟩

lemma PathEquiv.exists_of_plot {x y : EndpointComplexes a b} {u : MarkedPath x} {v : MarkedPath y}
    {f : ℝ → TanglePath a b} (h : TanglePath.plot f) {r s} (l : f r = u.tanglePath)
      (d : f s = v.tanglePath) :
    ∃ j : EndpointIsos x y, PathEquiv u v j := by
  obtain ⟨u, t⟩ := u
  obtain ⟨v, t'⟩ := v
  change f r = u at l
  change f s = v at d
  subst u v
  refine ⟨fun i => ((t i).trans ((h.tip i).familyTransport .formal r s)).trans (t' i).symm,
    .lift (.ofPathPlot (r := r) (s := s) h fun i => ?_)⟩
  rw [Commutes, assoc, symm_trans, trans_refl]

structure BoundaryConnectors (a : BoundaryPath) where
  outward : EndpointComplexes a.home a
  inward : EndpointComplexes a a.home
  foreBase : HomologyIso (outward false) (EndpointComplexes.unit a false)
  aftBase : HomologyIso (inward false) (EndpointComplexes.unit a false)
  outwardPath : MarkedPath outward
  inwardPath : MarkedPath inward
  cancellation : EndpointIsos (inward.stack outward) (.unit a)
  erase : PathEquiv (inwardPath.stack outwardPath .mid) (.strand a) cancellation

lemma BoundaryPath.backtrack (a : BoundaryPath) :
    ∃ j, PathEquiv (a.lowering.markedPath.stack a.raising.markedPath .mid) (.strand a) j :=
  PathEquiv.exists_of_plot a.loweringRaisingHomotopy_plot a.loweringRaisingHomotopy_neg_one a.loweringRaisingHomotopy_one

namespace BoundaryConnectors

def circuit (a : BoundaryPath) : BoundaryConnectors a where
  outward := a.raising.value
  inward := a.lowering.value
  foreBase := (align .formal a.raising_start).trans (BaseChange.strand .formal _).symm
  aftBase := (align .formal a.lowering_start).trans (BaseChange.strand .formal _).symm
  outwardPath := a.raising.markedPath
  inwardPath := a.lowering.markedPath
  cancellation := a.backtrack.choose
  erase := a.backtrack.choose_spec

def quiet (p : Ends A) : BoundaryConnectors (anchor p) where
  outward := .unit (anchor p)
  inward := .unit (anchor p)
  foreBase := identityIso _
  aftBase := identityIso _
  outwardPath := .strand (anchor p)
  inwardPath := .strand (anchor p)
  cancellation _ := stackLeftUnitIso _
  erase := PathEquiv.left (.strand (anchor p)) _

end BoundaryConnectors

end

/-! ## Whiskering by connector flags -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

abbrev EndpointCategory (i : Bool) (a b : BoundaryPath) :=
  WebComplexes .formal (a.degree i) (b.degree i)

variable (s : BoundaryConnectors a) (t : BoundaryConnectors b) (u : BoundaryConnectors c)

def whisker (i : Bool) (x : EndpointCategory i a b) : EndpointCategory false a b :=
  stack (s.outward i) (stack x (t.inward i))

def whiskerMap (i : Bool) {x y : EndpointCategory i a b} (f : HomologyMap x y) :
    HomologyMap (whisker s t i x) (whisker s t i y) :=
  stackMaps (identityMap _) (stackMaps f (identityMap _))

def whiskerIso (i : Bool) {x y : EndpointCategory i a b} (f : HomologyIso x y) :
    HomologyIso (whisker s t i x) (whisker s t i y) :=
  stackIsos (identityIso _) (stackIsos f (identityIso _))

def EndpointComplexes.cover (x : EndpointComplexes a b) : EndpointComplexes a.home b.home :=
  fun i => whisker s t i (x i)

def MarkedPath.cover {x : EndpointComplexes a b} (m : MarkedPath x) : MarkedPath (x.cover s t) :=
  s.outwardPath.stack (m.stack t.inwardPath .mid) .mid

def MarkedPath.send {x : EndpointComplexes a b} (m : MarkedPath x) :
    HomologyIso (whisker s t false (x false)) (whisker s t true (x true)) :=
  (m.cover s t).transportIso

variable {x y : EndpointComplexes a b} {m : MarkedPath x} {n : MarkedPath y}

lemma PathEquiv.send {j} (h : PathEquiv m n j) :
    Commutes (whiskerIso s t false (j false)) (whiskerIso s t true (j true))
      (m.send s t) (n.send s t) :=
  ((h.first t.inwardPath .mid).second s.outwardPath .mid).transportIso

lemma RespectsMovie.send {j} (h : RespectsMovie m n j) :
    Square (m.send s t) (n.send s t)
      (whiskerMap s t false (j false)) (whiskerMap s t true (j true)) :=
  ((still s.outwardPath).stack (h.stack (.still t.inwardPath) .mid) .mid).transportIso

lemma FrameChange.send {j} (h : FrameChange m n j) :
    Commutes (whiskerIso s t false (j false)) (whiskerIso s t true (j true))
      (m.send s t) (n.send s t) :=
  ((FrameChange.refl s.outwardPath).stack (h.stack (.refl t.inwardPath) .mid) .mid).transportIso

/-- At the initial end, whiskering can always be removed. -/
def removeInitialConnectors (x : EndpointCategory false a b) :
    HomologyIso (whisker s t false x) x :=
  (stackIsos s.foreBase ((stackIsos (identityIso x) t.aftBase).trans (stackRightUnitIso x))).trans
    (stackLeftUnitIso x)

variable (p : Ends A) (q : Ends B)

def removeConnectors (i : Bool) (x : WebComplexes .formal (boundaryDegree A) (boundaryDegree B)) :
    HomologyIso (whisker (.quiet p) (.quiet q) i x) x :=
  (stackLeftUnitIso _).trans (stackRightUnitIso x)

lemma MarkedPath.send_quiet {x : EndpointComplexes (anchor p) (anchor q)} (m : MarkedPath x) :
    Commutes (removeConnectors p q false (x false)) (removeConnectors p q true (x true))
      (m.send (.quiet p) (.quiet q)) m.transportIso :=
  ((PathEquiv.left (m.stack (.strand _) .mid) .mid).trans
    (PathEquiv.right m .mid)).transportIso

end

/-! ## Through a seam -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

variable (s : BoundaryConnectors a) (t : BoundaryConnectors b) (u : BoundaryConnectors c)

def cancelConnector (i : Bool) (z : EndpointCategory i b c.home) :
    HomologyIso (stack (t.inward i) (stack (t.outward i) z)) z :=
  (stackAssocIso _ _ _).symm.trans ((stackIsos (t.cancellation i) (identityIso z)).trans
      (stackLeftUnitIso z))

lemma PathEquiv.cancelConnector {z : EndpointComplexes b c.home} (l : MarkedPath z) :
    PathEquiv (t.inwardPath.stack (t.outwardPath.stack l .mid) .mid) l
      (fun i => cancelConnector t i (z i)) :=
  (bracket t.inwardPath t.outwardPath l .mid .mid .mid .mid).symm.trans
    ((t.erase.first l .mid).trans (PathEquiv.left l .mid))

def associateConnector (i : Bool) (x : EndpointCategory i a b) (y : EndpointCategory i b c) :
    HomologyIso
      (stack (stack x (t.inward i)) (whisker t u i y))
      (stack (stack x y) (u.inward i)) :=
  (stackAssocIso x (t.inward i) (whisker t u i y)).trans
    ((stackIsos (identityIso x) (cancelConnector (c := c) t i (stack y (u.inward i)))).trans
      (stackAssocIso x y (u.inward i)).symm)

def composeWhiskers (i : Bool) (x : EndpointCategory i a b) (y : EndpointCategory i b c) :
    HomologyIso (stack (whisker s t i x) (whisker t u i y)) (whisker s u i (stack x y)) :=
  (stackAssocIso (s.outward i) (stack x (t.inward i)) (whisker t u i y)).trans
    (stackIsos (identityIso (s.outward i)) (associateConnector t u i x y))

variable {x : EndpointComplexes a b} {y : EndpointComplexes b c}

lemma PathEquiv.associateConnector (m : MarkedPath x) (n : MarkedPath y) :
    PathEquiv ((m.stack t.inwardPath .mid).stack (n.cover t u) .mid)
      ((m.stack n .mid).stack u.inwardPath .mid)
      (fun i => associateConnector t u i (x i) (y i)) :=
  (bracket m t.inwardPath (n.cover t u) .mid .mid .mid .mid).trans
    (((PathEquiv.cancelConnector t (n.stack u.inwardPath .mid)).second m .mid).trans
      (bracket m n u.inwardPath .mid .mid .mid .mid).symm)

lemma PathEquiv.composeWhiskers (m : MarkedPath x) (n : MarkedPath y) :
    PathEquiv ((m.cover s t).stack (n.cover t u) .mid)
      ((m.stack n .mid).cover s u)
      (fun i => composeWhiskers s t u i (x i) (y i)) :=
  (bracket s.outwardPath (m.stack t.inwardPath .mid) (n.cover t u) .mid .mid .mid .mid).trans
    ((PathEquiv.associateConnector t u m n).second s.outwardPath .mid)

lemma MarkedPath.send_stack (m : MarkedPath x) (n : MarkedPath y) :
    Commutes (composeWhiskers s t u false (x false) (y false)) (composeWhiskers s t u true (x true)
        (y true))
      (stackIsos (m.send s t) (n.send t u))
      ((m.stack n .mid).send s u) := by
  have e := (PathEquiv.composeWhiskers s t u m n).transportIso
  rw [transportIso_stack] at e
  exact e

end

section

variable {p q r : Boundary}
variable (s : Ends A)

def unitPath : OverpassPath openDisk s.strand.range :=
  (OverpassPath.nonempty (Metric.isBounded_closedBall.subset openDisk_ball)
    s.strand.compact_range.isBounded).some

abbrev unitPlacement (t : ℝ) := (unitPath s).path t

lemma unitPlacement_over (x : Tangle B C) (e : x.range ⊆ openDisk) (t : ℝ) :
    Over (x.place (unitPlacement s t)) s.strand := by
  rw [Over, placed_range]
  rintro _ ⟨_, m, rfl⟩ _ n
  exact (unitPath s).over t _ (e m) _ n

lemma unitPlacement_front (x : Tangle B C) (e : x.range ⊆ openDisk) :
    (x.place (unitPlacement s (-1))).lower s.strand := by
  rw [lower, placed_range]
  rintro _ ⟨_, m, rfl⟩ _ n
  exact (unitPath s).start _ (e m) _ n

lemma unitPlacement_rear (x : Tangle B C) (e : x.range ⊆ openDisk) :
    s.strand.lower (x.place (unitPlacement s 1)) := by
  rw [lower, placed_range]
  rintro _ n _ ⟨_, m, rfl⟩
  exact (unitPath s).finish _ (e m) _ n

def placedBoundary (p : Boundary) (t : ℝ) : ConormalField TransversePlane :=
  (unitPlacement s t).dot p.ends.field + s.field

def placedTangle (x : BasedTangle p q) (t : ℝ) : ConormalField Space :=
  (x.toTangle.place (unitPlacement s t)).field + s.strand.field

lemma placedTangle_tangleFamily (x : BasedTangle p q) : TangleFamily (placedTangle s x) :=
  (x.toTangle.plot_const.place (unitPath s).plot).tangleFamily.add s.strand.plot_const.tangleFamily
    (fun t => (unitPlacement_over s x.toTangle x.inDisk.image_subset t).apart)

lemma placedTangle_w (x : BasedTangle p q) (t) :
    restrict (placedTangle s x t) (-1) = placedBoundary s p t := by
  rw [placedBoundary, ← x.lhs]; rfl

lemma placedTangle_e (x : BasedTangle p q) (t) :
    restrict (placedTangle s x t) 1 = placedBoundary s q t := by
  rw [placedBoundary, ← x.rhs]; rfl

def placedBoundaryPath (p : Boundary) : BoundaryPath where
  field := placedBoundary s p
  focus := by
    rw [← funext (placedTangle_w s p.strand)]
    exact (placedTangle_tangleFamily s p.strand).edge false
  boundary i := match i with
    | false => both p.boundary A
    | true => both A p.boundary
  edge
    | false => by
      rw [← placedTangle_w s p.strand]
      exact ((p.ends.strand.place (unitPlacement s (-1))).pair s.strand
        (unitPlacement_front _ _ p.strand.inDisk.image_subset)).west
    | true => by
      rw [← placedTangle_w s p.strand, placedTangle, add_comm]
      exact (s.strand.pair (p.ends.strand.place (unitPlacement s 1))
        (unitPlacement_rear _ _ p.strand.inDisk.image_subset)).west

structure MovingBoundary (p : Boundary) where
  boundaryPath : BoundaryPath
  trace : boundaryPath.field = placedBoundary s p
  connectors : BoundaryConnectors boundaryPath

namespace MovingBoundary

def normal (p : Boundary) : MovingBoundary s p :=
  ⟨placedBoundaryPath s p, rfl, .circuit _⟩

def zero : MovingBoundary s .empty where
  boundaryPath := anchor s
  trace := by
    funext t
    change _ = 0 + s.field
    rw [zero_add]
    rfl
  connectors := .quiet s

variable {s} (b : MovingBoundary s p) (c : MovingBoundary s q)

def placedPath (x : BasedTangle p q) : TanglePath b.boundaryPath c.boundaryPath where
  field := placedTangle s x
  tangleFamily := placedTangle_tangleFamily s x
  leftEnd t := (placedTangle_w s x t).trans (congrFun b.trace t).symm
  rightEnd t := (placedTangle_e s x t).trans (congrFun c.trace t).symm

lemma front (x : BasedTangle p q) :
    Juxtaposed (x.toTangle.place (unitPlacement s (-1))) s.strand ((b.placedPath c x).tip false) :=
  ⟨unitPlacement_front s _ x.inDisk.image_subset, rfl⟩

lemma rear (x : BasedTangle p q) :
    Juxtaposed s.strand (x.toTangle.place (unitPlacement s 1)) ((b.placedPath c x).tip true) :=
  ⟨unitPlacement_rear s _ x.inDisk.image_subset, add_comm _ _⟩

lemma lo : b.boundaryPath.degree false = boundaryDegree p.boundary + boundaryDegree A :=
  (b.front b p.strand).left

lemma hi : b.boundaryPath.degree true = boundaryDegree A + boundaryDegree p.boundary :=
  (b.rear b p.strand).left

end MovingBoundary

end

section

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

abbrev SectorAt (p q : Boundary) :=
  WebComplexes .formal (boundaryDegree p.boundary) (boundaryDegree q.boundary)

abbrev tangleComplex (x : BasedTangle p q) : SectorAt p q := x.value .formal

namespace MovingBoundary

def endpoints (x : SectorAt p q) : EndpointComplexes b.boundaryPath c.boundaryPath
  | false => juxtapose b.lo c.lo x (unitComplex _ _)
  | true => juxtapose b.hi c.hi (unitComplex _ _) x

def endpointMaps {x y : SectorAt p q} (f : HomologyMap x y) :
    EndpointMaps (b.endpoints c x) (b.endpoints c y)
  | false => sideMaps b.lo c.lo f (identityMap (unitComplex _ _))
  | true => sideMaps b.hi c.hi (identityMap (unitComplex _ _)) f

def endpointIsos {x y : SectorAt p q} (f : HomologyIso x y) :
    EndpointIsos (b.endpoints c x) (b.endpoints c y)
  | false => sideIsos b.lo c.lo f (identityIso (unitComplex _ _))
  | true => sideIsos b.hi c.hi (identityIso (unitComplex _ _)) f

def markedPlacement (x : BasedTangle p q) : MarkedPath (b.endpoints c (tangleComplex x)) where
  tanglePath := b.placedPath c x
  endpointLabels
    | false => (sideIsos b.lo c.lo (BaseChange.place .formal x.toTangle (unitPlacement s (-1)))
        (BaseChange.strand .formal s)).trans ((b.front c x).baseChange .formal)
    | true => (sideIsos b.hi c.hi (BaseChange.strand .formal s)
        (BaseChange.place .formal x.toTangle (unitPlacement s 1))).trans ((b.rear c x).baseChange .formal)

/-- Outward with connectors. -/
def whiskered (i : Bool) (x : SectorAt p q) :
    EndpointCategory false b.boundaryPath c.boundaryPath :=
  whisker b.connectors c.connectors i (b.endpoints c x i)

def whiskeredMap (i) {x y : SectorAt p q} (f : HomologyMap x y) :
    HomologyMap (b.whiskered c i x) (b.whiskered c i y) :=
  whiskerMap b.connectors c.connectors i (b.endpointMaps c f i)

def whiskeredIso (i) {x y : SectorAt p q} (f : HomologyIso x y) :
    HomologyIso (b.whiskered c i x) (b.whiskered c i y) :=
  whiskerIso b.connectors c.connectors i (b.endpointIsos c f i)

def transport (x : BasedTangle p q) :
    HomologyIso (b.whiskered c false (tangleComplex x)) (b.whiskered c true (tangleComplex x)) :=
  (b.markedPlacement c x).send b.connectors c.connectors

end MovingBoundary

end

section

section
open _root_.OAI.Geometry.Skein.SignedDisk.WebSector (Base BoundaryDegree)
variable {a b c d i j : WebSector.BoundaryDegree} {τ : Base}
  {x x' : WebComplexes τ a b} {y y' : WebComplexes τ c d} {z : WebComplexes τ i j}

lemma unitPlacementFuseL (l : i = a+c) (r : j = b+d)
    (p : HomologyIso x x') (q : HomologyIso y y') (s : HomologyIso (juxtapose l r x' y') z) :
    (sideIsos l r (identityIso x) q).trans ((sideIsos l r p (identityIso y')).trans s) =
      (sideIsos l r p q).trans s := by
  rw [← assoc, ← sideIsos_trans]
  exact congrArg (trans · s) (congrArg₂ (sideIsos _ _) (refl_trans p) (trans_refl q))

lemma unitPlacementFuseR (l : i = a+c) (r : j = b+d)
    (p : HomologyIso x x') (q : HomologyIso y y') (s : HomologyIso (juxtapose l r x' y') z) :
    (sideIsos l r p (identityIso y)).trans ((sideIsos l r (identityIso x') q).trans s) =
      (sideIsos l r p q).trans s := by
  rw [← assoc, ← sideIsos_trans]
  exact congrArg (trans · s) (congrArg₂ (sideIsos _ _) (trans_refl p) (refl_trans q))

end

namespace MovingBoundary

variable (s : Ends A)

def removeEmptyConnectors (x : ClosedComplexes .formal) (i : Bool) :
    HomologyIso ((zero s).whiskered (zero s) i x) ((zero s).endpoints (zero s) x i) :=
  removeConnectors s s i _

variable (x : BasedTangle .empty .empty)

lemma transportIso_zero :
    MarkedPath.transportIso (p := s) (q := s) ((zero s).markedPlacement (zero s) x) =
      slidePastUnit .formal x.toTangle s := by
  let h : Overpass x.toTangle s.strand :=
    (unitPath s).overpass x.inDisk.image_subset Subset.rfl
  have e :=
    (slidePastUnit_overpassIso .formal x.toTangle s).trans (Overpass.overpassIso_frame _ _ _ h)
  rw [Overpass.enter, Overpass.leave, unitPlacementFuseL, unitPlacementFuseR] at e
  exact (MarkedPath.transportFamily (p := s) (q := s) ((zero s).markedPlacement (zero s) x)).unique
    e

lemma transport_slidePastUnit :
    Commutes (removeEmptyConnectors s (tangleComplex x) false) (removeEmptyConnectors s
        (tangleComplex x) true)
      ((zero s).transport (zero s) x) (slidePastUnit .formal x.toTangle s) := by
  rw [← transportIso_zero]
  exact MarkedPath.send_quiet s s ((zero s).markedPlacement (zero s) x)

end MovingBoundary

end

section

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

namespace MovingBoundary

variable {x y : BasedTangle p q}

lemma frameChange (h : ReframedTangle x.toTangle y.toTangle) :
    FrameChange (b.markedPlacement c x) (b.markedPlacement c y)
      (b.endpointIsos c (h.isoAtBase .formal)) := by
  have moving (t : ℝ) : Commutes
      (BaseChange.place .formal x.toTangle (unitPlacement s t))
      (BaseChange.place .formal y.toTangle (unitPlacement s t))
      (h.isoAtBase .formal) ((h.place _).isoAtBase .formal) :=
    (h.isoAtBase_place .formal _).symm
  have fixed : Commutes (BaseChange.strand .formal s) (BaseChange.strand .formal s)
      (identityIso _) ((ReframedTangle.refl _).isoAtBase .formal) := by
    rw [ReframedTangle.isoAtBase_refl]; exact (Commutes.refl _).flip
  refine ⟨fun t => (h.place _).add (.refl _)
    (unitPlacement_over s _ x.inDisk.image_subset t).apart, ?_⟩
  intro i
  cases i with
  | false =>
    exact (Commutes.byY b.lo c.lo (moving (-1)) fixed).trans
      ((b.front c x).reframeIso .formal (b.front c y) (h.place _) (.refl _)).symm
  | true =>
    exact (Commutes.byY b.hi c.hi fixed (moving 1)).trans
      ((b.rear c x).reframeIso .formal (b.rear c y) (.refl _) (h.place _)).symm

lemma transport_frameChange (h : ReframedTangle x.toTangle y.toTangle) :
    Commutes (b.transport c x) (b.transport c y)
      (b.whiskeredIso c false (h.isoAtBase .formal))
      (b.whiskeredIso c true (h.isoAtBase .formal)) :=
  ((b.frameChange c h).send b.connectors c.connectors).flip

end MovingBoundary

end

section

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

variable {x y : BasedTangle p q}

/-- Moving copy of the movie. -/
abbrev placedMovie (s : Ends A) (m : BasedMovie x y) (t : ℝ) :=
  m.toMovie.place (unitPlacement s t)

variable (m : BasedMovie x y)

lemma placed_inDisk (s : Ends A) (t : ℝ) {z} (h : z ∈ MovieMap.support (placedMovie s m t).field) :
    z.2.2 ∈ (unitPlacement s t).atQ '' openDisk :=
  ⟨_, m.inDisk ((unitPlacement s t).support_movieField.mp h), PlanarRescaling.at_read ..⟩

lemma stationary_range {z} (h : z ∈ MovieMap.support s.strand.still.field) :
    z.2.2 ∈ s.strand.range :=
  ⟨z.2, (productRegion_holds s.strand.field z.1).mem.mp h, rfl⟩

lemma placed_apart (s : Ends A) (t : ℝ) : Apart (placedMovie s m t).field s.strand.still.field := by
  intro z h g
  obtain ⟨_, w, e⟩ := placed_inDisk m s t h
  have r := (unitPath s).over t _ w _ (stationary_range g)
  unfold unitPlacement at e
  rw [e] at r
  exact lt_irrefl _ r

lemma placed_first (s : Ends A) : SeparatedAtEachTime (placedMovie s m (-1)) s.strand.still := by
  intro t v h w g
  obtain ⟨_, d, e⟩ := placed_inDisk m s (-1) h
  change (v.2).1 < _
  rw [show v.2 = _ from e.symm]
  exact (unitPath s).start _ d _ (stationary_range g)

lemma placed_last (s : Ends A) : SeparatedAtEachTime s.strand.still (placedMovie s m 1) := by
  intro t v h w g
  obtain ⟨_, d, e⟩ := placed_inDisk m s 1 g
  change _ < (w.2).1
  rw [show w.2 = _ from e.symm]
  exact (unitPath s).finish _ d _ (stationary_range h)

namespace MovingBoundary

def moviePath :
    MoviePath (b.markedPlacement c x).tanglePath (b.markedPlacement c y).tanglePath where
  field t := (placedMovie s m t).field + s.strand.still.field
  squares := (m.toMovie.plot_const.place (unitPath s).plot).movieFamily.add
    s.strand.still.plot_const.movieFamily (placed_apart m s)
  leftEdge t := by
    rw [b.trace]
    exact congrArg (fun v => (unitPlacement s t).strand v + productRegion s.field) m.lhs
  rightEdge t := by
    rw [c.trace]
    exact congrArg (fun v => (unitPlacement s t).strand v + productRegion s.field) m.rhs
  bottom t := congrArg₂ (· + ·) (placedMovie s m t).bottom s.strand.still.bottom
  top t := congrArg₂ (· + ·) (placedMovie s m t).top_eq s.strand.still.top_eq

lemma parades (i) :
    Square ((b.markedPlacement c x).endpointLabels i) ((b.markedPlacement c y).endpointLabels i)
      (b.endpointMaps c (m.mapAtBase .formal) i) (((b.moviePath c m).tip i).mapAtBase .formal) := by
  have fixed : Square (BaseChange.strand .formal s) (BaseChange.strand .formal s)
      (identityMap _) (s.strand.still.mapAtBase .formal) := by
    rw [Tangle.mapAtBase_still]
    exact .one _
  cases i with
  | false =>
    exact (sideMaps_square b.lo c.lo (m.mapAtBase_place .formal (unitPlacement s (-1))) fixed).trans
      ((b.front c x).mapAtBase .formal (b.front c y) _ _ _
        (placed_first m s) rfl)
  | true =>
    exact (sideMaps_square b.hi c.hi fixed (m.mapAtBase_place .formal (unitPlacement s 1))).trans
      ((b.rear c x).mapAtBase .formal (b.rear c y) _ _ _
        (placed_last m s) (add_comm ..))

lemma transport_square :
    Square (b.transport c x) (b.transport c y)
      (b.whiskeredMap c false (m.mapAtBase .formal)) (b.whiskeredMap c true
          (m.mapAtBase .formal)) :=
  RespectsMovie.send b.connectors c.connectors
    (show RespectsMovie (b.markedPlacement c x) (b.markedPlacement c y)
        (b.endpointMaps c (m.mapAtBase .formal)) from
      ⟨_, b.parades c m⟩)

end MovingBoundary

end

section

lemma boundaryDetermined_emit {x y : Tangle A B} (m : Movie x y) (h : m.BoundaryDetermined) :
    m.mapAtBase .formal ≠ 0 := by
  intro e
  change m.formalMap = 0 at e
  have v := m.pivot h
  rw [e, map_zero] at v
  exact zero_ne_one v

lemma boundaryDetermined_place {x y : Tangle A B} (m : Movie x y) (h : m.BoundaryDetermined)
    (a : PlanarRescaling) :
    (m.place a).BoundaryDetermined := by
  have e := (m.plot_const.place (PlanarRescaling.one.blend_plot a)).degreeAndBoundary (-1) 1
  change (m.place (PlanarRescaling.one.blend a (-1))).degreeAndBoundary =
    (m.place (PlanarRescaling.one.blend a 1)).degreeAndBoundary at e
  rw [PlanarRescaling.blend_left, PlanarRescaling.blend_right] at e
  change (m.place a).degreeAndBoundary.2
  rw [← e]
  change BoundaryDetermined (surfaceData (m.place .one).field) full
  rw [m.place_one]
  exact h

lemma boundaryDetermined_add {v w : ConormalField SpaceTime} (a : Apart v w)
    (h : BoundaryDetermined (surfaceData v) full) (k : BoundaryDetermined (surfaceData w) full) :
    BoundaryDetermined (surfaceData (v + w)) full := by
  have e :
      area (surfaceData (v+w)) full = area (surfaceData v) full ∪ area (surfaceData w) full := by
    ext p
    simp only [area, FramedSurface.rectangle, FramedSurface.slab, mem_inter_iff, mem_union,
        mem_ofPred_eq, a.union]
    tauto
  have sub := union_subset_iff.mp (subset_of_eq e.symm)
  intro f g c d j p m
  rw [e] at m
  rcases m with l|l
  · exact h f g (c.mono sub.1) (d.mono sub.1) (fun _ x => j ⟨sub.1 x.1, x.2⟩) l
  · exact k f g (c.mono sub.2) (d.mono sub.2) (fun _ x => j ⟨sub.2 x.1, x.2⟩) l

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

lemma MovingBoundary.boundaryDetermined {x y : BasedTangle p q} (m : BasedMovie x y)
    (h : m.BoundaryDetermined) (i : Bool) :
    b.endpointMaps c (m.mapAtBase .formal) i ≠ 0 := by
  have v : ((b.moviePath c m).tip i).BoundaryDetermined :=
    boundaryDetermined_add (placed_apart m s (endpt i))
      (boundaryDetermined_place m.toMovie h _) s.strand.boundaryDetermined
  exact (b.parades c m i).zero_iff.not.mpr (boundaryDetermined_emit _ v)

end

section

abbrev TangleComplexes (A B : OrientedBoundary) :=
  WebComplexes .formal (boundaryDegree A) (boundaryDegree B)

abbrev TangleIdentification {A B : OrientedBoundary} (x : TangleComplexes A B) (u : Tangle A B) :=
  HomologyIso x (u.value .formal)

variable {x : TangleComplexes A B} {y : TangleComplexes B C} {z : TangleComplexes A C}
  {u : Tangle A B} {v : Tangle B C} {w : Tangle A C}

structure RespectsStack (t : AdjacentIntervals) (p : TangleIdentification x u)
    (q : TangleIdentification y v) (r : TangleIdentification z w)
    (j : HomologyIso (stack x y) z) : Prop where
  seam : u.rightEnd = v.leftEnd
  equal : u.stack v seam t = w
  transportIso : Commutes ((stackIsos p q).trans (BaseChange.stack .formal u v seam t)) r j
    (align .formal equal)

namespace RespectsStack

lemma adjust {t : AdjacentIntervals} {p : TangleIdentification x u} {q : TangleIdentification y v}
    {r : TangleIdentification z w}
    {j k : HomologyIso (stack x y) z}
    (h : RespectsStack t p q r j) (e : j = k) : RespectsStack t p q r k :=
  e ▸ h

lemma exact_iff (t : AdjacentIntervals) (e : u.rightEnd = v.leftEnd)
    (p : TangleIdentification x u) (q : TangleIdentification y v) (r : TangleIdentification z
        (u.stack v e t))
    (j : HomologyIso (stack x y) z) :
    RespectsStack t p q r j ↔ Commutes (stackIsos p q) r j (BaseChange.stack .formal u v e t) := by
  constructor
  · intro h
    exact h.transportIso.eqn.trans (trans_refl _)
  · intro h
    exact ⟨e, rfl, h.eqn.trans (trans_refl _).symm⟩

lemma place (t : AdjacentIntervals) (u : Tangle A B) (v : Tangle B C) (e : u.rightEnd = v.leftEnd)
    (a : PlanarRescaling) :
    RespectsStack t (BaseChange.place .formal u a) (BaseChange.place .formal v a)
      (BaseChange.place .formal (u.stack v e t) a) (BaseChange.stack .formal u v e t) := by
  refine ⟨congrArg a.dot e, (u.stack_place v e t a).symm, ?_⟩
  rw [Commutes, ← BaseChange.stack_place .formal u v e t a, assoc, align_trans, align_self]
  exact (trans_refl _).symm

lemma strand (t : AdjacentIntervals) (s : Ends A) :
    RespectsStack t (BaseChange.strand .formal s) (BaseChange.strand .formal s)
      (BaseChange.strand .formal s) (stackLeftUnitIso _) := by
  have e : s.strand.rightEnd = s.strand.leftEnd := rfl
  have d : s.strand.stack s.strand e t = s.strand :=
    Tangle.ext ((t.join_productRegion_l s.field s.strand.field).trans (Scale.send_productRegion _ _))
  refine ⟨e, d, ?_⟩
  rw [Commutes, BaseChange.strand, BaseChange.wire_stack, assoc,
    BaseChange.wire_align .formal d _ s.edge.via]

lemma split {t : AdjacentIntervals} {N : OrientedBoundary}
    {u' : Tangle D E} {v' : Tangle E F} {w' : Tangle D F}
    {U : Tangle L N} {V : Tangle N R} {W : Tangle L R}
    {x' : TangleComplexes D E} {y' : TangleComplexes E F} {z' : TangleComplexes D F}
    {p : TangleIdentification x u} {q : TangleIdentification y v} {r : TangleIdentification z w} {j}
    {p' : TangleIdentification x' u'} {q' : TangleIdentification y' v'}
      {r' : TangleIdentification z' w'} {j'}
    (h : RespectsStack t p q r j) (k : RespectsStack t p' q' r' j')
    (a : Juxtaposed u u' U) (b : Juxtaposed v v' V) (c : Juxtaposed w w' W) :
    RespectsStack t ((sideIsos a.left a.right p p').trans (a.baseChange .formal))
      ((sideIsos b.left b.right q q').trans (b.baseChange .formal))
      ((sideIsos c.left c.right r r').trans (c.baseChange .formal))
      ((interchangeIso a.left a.right b.right x y x' y').symm.trans
        (sideIsos a.left b.right j j')) := by
  obtain ⟨e, rfl⟩ : ∃ e, u.stack v e t = w := ⟨_, h.equal⟩
  obtain ⟨d, rfl⟩ : ∃ d, u'.stack v' d t = w' := ⟨_, k.equal⟩
  have g := c.gap
  obtain rfl := (a.stack b e d t g).unique c
  rw [exact_iff] at h k ⊢
  rw [stackIsos_trans]
  have corner :=
    (show Commutes _ _ _ _ from crossXY_homologyIso a.left a.right b.right p q p' q').flip.over
  refine (corner.cat (Commutes.byY a.left b.right h k)).trans ?_
  rw [Commutes, assoc, a.baseChange_stack .formal b e d t g, symm_trans_trans]

end RespectsStack

end

section

lemma PathEquiv.of_respectsStack {a b c : BoundaryPath} {t : AdjacentIntervals}
    {x : EndpointComplexes a b} {y : EndpointComplexes b c} {z : EndpointComplexes a c}
    {u : MarkedPath x} {v : MarkedPath y} {w : MarkedPath z}
    {j : EndpointIsos (x.stack y) z}
    (e : ∀ r, t.join (u.tanglePath.field r) (v.tanglePath.field r) = w.tanglePath.field r)
    (h : ∀ i, RespectsStack t (u.endpointLabels i) (v.endpointLabels i) (w.endpointLabels i)
        (j i)) :
    PathEquiv (u.stack v t) w j :=
  .byAlign (TanglePath.ext (funext e)) (fun i => (h i).transportIso)

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

def spliceRod (x : BasedTangle p q) (y : BasedTangle q r) :
    HomologyIso (stack (tangleComplex x) (tangleComplex y)) (tangleComplex (x.stack y .mid)) :=
  BaseChange.stack .formal x.toTangle y.toTangle (x.rhs.trans y.lhs.symm) .mid

namespace MovingBoundary

def endpointsStackIso (x : SectorAt p q) (y : SectorAt q r) :
    EndpointIsos ((b.endpoints c x).stack (c.endpoints d y)) (b.endpoints d (stack x y))
  | false => (interchangeIso b.lo c.lo d.lo x y (unitComplex _ _) (unitComplex _ _)).symm.trans
      (sideIsos b.lo d.lo (identityIso _) (stackLeftUnitIso (unitComplex _ _)))
  | true => (interchangeIso b.hi c.hi d.hi (unitComplex _ _) (unitComplex _ _) x y).symm.trans
      (sideIsos b.hi d.hi (stackLeftUnitIso (unitComplex _ _)) (identityIso _))

variable (x : BasedTangle p q) (y : BasedTangle q r)

def tie : EndpointIsos ((b.endpoints c (tangleComplex x)).stack (c.endpoints d (tangleComplex y)))
    (b.endpoints d (tangleComplex (x.stack y .mid))) :=
  fun i => (b.endpointsStackIso c d _ _ i).trans (b.endpointIsos d (spliceRod x y) i)

set_option maxHeartbeats 200000 in
lemma paired (i) :
    RespectsStack .mid ((b.markedPlacement c x).endpointLabels i)
      ((c.markedPlacement d y).endpointLabels i)
      ((b.markedPlacement d (x.stack y .mid)).endpointLabels i)
      (b.tie c d x y i) := by
  have move (t : ℝ) :=
    RespectsStack.place .mid x.toTangle y.toTangle (x.rhs.trans y.lhs.symm) (unitPlacement s t)
  have park := RespectsStack.strand .mid s
  cases i with
  | false =>
    refine ((move (-1)).split park (b.front c x) (c.front d y)
      (b.front d (x.stack y .mid))).adjust ?_
    rw [tie, endpointsStackIso, endpointIsos, assoc, ← sideIsos_trans]
    unfold identityIso
    rw [refl_trans, trans_refl]
    rfl
  | true =>
    refine (park.split (move 1) (b.rear c x) (c.rear d y)
      (b.rear d (x.stack y .mid))).adjust ?_
    rw [tie, endpointsStackIso, endpointIsos, assoc, ← sideIsos_trans]
    unfold identityIso
    rw [refl_trans, trans_refl]
    rfl

lemma pathEquiv :
    PathEquiv ((b.markedPlacement c x).stack (c.markedPlacement d y) .mid)
      (b.markedPlacement d (x.stack y .mid))
      (b.tie c d x y) := by
  refine .of_respectsStack ?_ (b.paired c d x y)
  intro t
  change AdjacentIntervals.mid.join (placedTangle s x t) (placedTangle s y t) =
    placedTangle s (x.stack y .mid) t
  rw [placedTangle, placedTangle, placedTangle, AdjacentIntervals.join_add]
  exact congrArg₂ (· + ·)
    (congrArg Tangle.field
      (x.toTangle.stack_place y.toTangle (x.rhs.trans y.lhs.symm) .mid (unitPlacement s t)).symm)
    ((AdjacentIntervals.mid.join_productRegion_l s.field s.strand.field).trans (Scale.send_productRegion _ _))

end MovingBoundary

end

lemma whiskerIso_trans {a b : BoundaryPath} (s : BoundaryConnectors a) (t : BoundaryConnectors b)
    (i : Bool) {x y z : EndpointCategory i a b} (p : HomologyIso x y) (q : HomologyIso y z) :
    whiskerIso s t i (p.trans q) = (whiskerIso s t i p).trans (whiskerIso s t i q) := by
  unfold whiskerIso identityIso
  rw [← stackIsos_trans, ← stackIsos_trans, refl_trans, refl_trans]

variable {p q r : Boundary} {s : Ends A}
variable (b : MovingBoundary s p) (c : MovingBoundary s q) (d : MovingBoundary s r)

namespace MovingBoundary

def whiskeredStackIso (i : Bool) (x : SectorAt p q) (y : SectorAt q r) :
    HomologyIso (stack (b.whiskered c i x) (c.whiskered d i y)) (b.whiskered d i (stack x y)) :=
  (composeWhiskers b.connectors c.connectors d.connectors i (b.endpoints c x i)
      (c.endpoints d y i)).trans
    (whiskerIso b.connectors d.connectors i (b.endpointsStackIso c d x y i))

variable (x : BasedTangle p q) (y : BasedTangle q r)

def tangleStackIso (i : Bool) :
    HomologyIso (stack (b.whiskered c i (tangleComplex x)) (c.whiskered d i (tangleComplex y)))
      (b.whiskered d i (tangleComplex (x.stack y .mid))) :=
  (b.whiskeredStackIso c d i _ _).trans (b.whiskeredIso d i (spliceRod x y))

lemma tangleStackIso_eq (i) :
    b.tangleStackIso c d x y i =
      (composeWhiskers b.connectors c.connectors d.connectors i
        (b.endpoints c (tangleComplex x) i) (c.endpoints d (tangleComplex y) i)).trans
        (whiskerIso b.connectors d.connectors i (b.tie c d x y i)) := by
  rw [tangleStackIso, whiskeredStackIso, assoc, tie, whiskeredIso, whiskerIso_trans]

lemma transport_stack :
    Commutes (b.tangleStackIso c d x y false) (b.tangleStackIso c d x y true)
      (stackIsos (b.transport c x) (c.transport d y))
      (b.transport d (x.stack y .mid)) := by
  rw [tangleStackIso_eq, tangleStackIso_eq]
  exact (MarkedPath.send_stack b.connectors c.connectors d.connectors
    (b.markedPlacement c x) (c.markedPlacement d y)).trans
    ((b.pathEquiv c d x y).send b.connectors d.connectors)

end MovingBoundary

end

end OAI.Geometry.Skein.SignedDisk.Motion
