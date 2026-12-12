import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.InsertedArrows
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.LocalTransport

/-!
Resolving several crossings yields comparison arrows in commuting squares. The induced transport
respects pullback.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} {d : CrossingChart M}
    {x : Term X g t s} {l m : List (CrossingChart M)}

open Classical in
def resolveOne (x : Term X g t s) (d : CrossingChart M) : Term X g t s :=
  if h : Fits x d then makePositive h else x

open Classical in
def resolutionStep (f : CrossingTransport D) (x : ClosedTerm X True s) (d : CrossingChart M) :
    Arrow C s :=
  if h : Fits x d then insertedArrow f h else C.idArrow x

lemma resolveOne_eq (h : Fits x d) : resolveOne x d = makePositive h := dite_eq_left h

lemma resolutionStep_eq (f : CrossingTransport D) {x : ClosedTerm X True s} (h : Fits x d) :
    resolutionStep f x d = insertedArrow f h := dite_eq_left h

def resolveAll (x : Term X g t s) (l : List (CrossingChart M)) : Term X g t s :=
  l.foldl resolveOne x

lemma resolveAll_nil : resolveAll x [] = x := rfl

lemma resolveAll_cons : resolveAll x (d :: l) = resolveAll (resolveOne x d) l := rfl

lemma resolveAll_append : resolveAll x (l ++ m) = resolveAll (resolveAll x l) m :=
  List.foldl_append

def resolutionArrow (f : CrossingTransport D) (x : ClosedTerm X True s) :
    List (CrossingChart M) → Arrow C s
  | [] => C.idArrow x
  | d :: l => resolutionArrow f (resolveOne x d) l * resolutionStep f x d

lemma resolutionArrow_isoBetween (f : CrossingTransport D) (x : ClosedTerm X True s) (l) :
    IsoBetween x (resolveAll x l) (resolutionArrow f x l) := by
  induction l generalizing x with
  | nil => exact IsoBetween.point ..
  | cons d l ih =>
    rw [resolveAll_cons, resolutionArrow]
    refine (ih _).mul ?_
    rw [resolutionStep, resolveOne]
    split
    · exact insertedArrow_isoBetween ..
    exact IsoBetween.point ..

lemma resolutionArrow_append (f : CrossingTransport D) (x : ClosedTerm X True s) (l m) :
    resolutionArrow f x (l ++ m) = resolutionArrow f (resolveAll x l) m *
      resolutionArrow f x l := by
  induction l generalizing x with
  | nil => exact (resolutionArrow_isoBetween f x m).right.symm
  | cons d l ih => rw [List.cons_append,resolutionArrow,ih,mul_assoc,resolveAll_cons,resolutionArrow]

lemma Admits.first (a : Admits x (d :: l)) : Fits x d := a.fits d (.head _)

lemma Admits.rest (a : Admits x (d :: l)) : Admits (resolveOne x d) l := by
  obtain ⟨b, c⟩ := List.pairwise_cons.mp a.separate
  rw [resolveOne_eq a.first]
  exact ⟨fun _ m => (a.fits _ (.tail _ m)).persist _ (b _ m), c⟩

lemma Admits.right (a : Admits x (l ++ m)) : Admits (resolveAll x l) m := by
  induction l generalizing x with
  | nil => exact a
  | cons _ _ ih =>
    rw [List.cons_append] at a
    exact ih a.rest

lemma Admits.wrap {g' : Prop} (a : Admits x l) (v : g' → DisjointWeights x.profile) :
    Admits (x.changeConstraint v) l := ⟨fun _ h => (a.fits _ h).wrap v, a.separate⟩

lemma resolveAll_allowCollisions (a : Admits x l) :
    (resolveAll x l).allowCollisions = resolveAll x.allowCollisions l := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    rw [resolveAll_cons,ih a.rest,resolveAll_cons,resolveOne_eq a.first,makePositive_allowCollisions,
      resolveOne_eq a.first.allowCollisions]

lemma resolveAll_clean (a : Admits x l) (c : Covered x l) :
    DisjointWeights (resolveAll x l).profile := by
  induction l generalizing x with
  | nil => exact disjointWeights_iff.mpr (fun z h => by obtain ⟨_,i,_⟩ := c z h; cases i)
  | cons d l ih =>
    refine ih a.rest ?_
    rw [resolveOne_eq a.first]
    intro z h
    obtain ⟨g,n⟩ := makePositive_collision a.first h
    obtain ⟨_, m, i⟩ := c z g
    rcases List.mem_cons.mp m with rfl | m
    · exact (n i).elim
    · exact ⟨_, m, i⟩

lemma resolveAll_slots : (resolveAll x l).placements = x.placements := by
  induction l generalizing x with
  | nil => rfl
  | cons _ _ ih =>
    rw [resolveAll_cons, ih, resolveOne]
    split
    · exact makePositive_slots _
    · rfl

lemma Admits.perm (a : Admits x l) (e : l.Perm m) : Admits x m :=
  ⟨fun _ i => a.fits _ (e.mem_iff.mpr i), e.pairwise a.separate (fun j => j.symm)⟩

lemma resolveOne_resolveOne {b} (h : Fits x d) (k : Fits x b)
    (j : Disjoint (chartImage d) (chartImage b)) :
    resolveOne (resolveOne x d) b = resolveOne (resolveOne x b) d := by
  rw [resolveOne_eq h, resolveOne_eq k, resolveOne_eq (k.persist h j),
      resolveOne_eq (h.persist k j.symm)]
  exact makePositive_comm h k j

lemma resolutionStep_resolutionStep (f : CrossingTransport D) {x : ClosedTerm X True s} {b}
    (h : Fits x d) (k : Fits x b) (j : Disjoint (chartImage d) (chartImage b)) :
    resolutionStep f (resolveOne x d) b * resolutionStep f x d = resolutionStep f
      (resolveOne x b) d * resolutionStep f x b := by
  rw [resolveOne_eq h, resolveOne_eq k, resolutionStep_eq f h, resolutionStep_eq f k,
      resolutionStep_eq f (k.persist h j),
    resolutionStep_eq f (h.persist k j.symm)]
  exact insertedArrow_swap_adj f h k j

lemma resolveAll_perm (a : Admits x l) (e : l.Perm m) :
    resolveAll x l = resolveAll x m := by
  induction e generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih a.rest
  | swap c d l =>
    simp only [resolveAll_cons]
    rw [resolveOne_resolveOne a.first (a.fits _ (by simp))
      ((List.pairwise_cons.mp a.separate).1 _ (by simp))]
  | trans e _ u v => exact (u a).trans (v (a.perm e))

lemma resolutionArrow_perm (f : CrossingTransport D) {x : ClosedTerm X True s} (a : Admits x l)
    (e : l.Perm m) :
    resolutionArrow f x l = resolutionArrow f x m := by
  induction e generalizing x with
  | nil => rfl
  | cons _ _ ih => rw [resolutionArrow,resolutionArrow,ih a.rest]
  | swap c d l =>
    simp only [resolutionArrow, mul_assoc]
    have j : Disjoint (chartImage d) (chartImage c) :=
      (List.pairwise_cons.mp a.separate).1 _ (by simp)
    have t := a.fits c (by simp)
    rw [resolveOne_resolveOne a.first t j,resolutionStep_resolutionStep _ a.first t j]
  | trans e _ u v => exact (u a).trans (v (a.perm e))

end

section
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} {l : List (P → CrossingChart M)}

lemma resolveOne_plot {d : P → CrossingChart M} (a : TermPlot x) (b : CrossingChartPlot d)
    (h : ∀ p, Fits (x p) (d p)) :
    TermPlot (fun p => resolveOne (x p) (d p)) := by
  rw [show (fun p => resolveOne (x p) (d p)) = _ from funext fun p => resolveOne_eq (h p)]
  exact makePositive_plot a b h

lemma resolveAll_plot (a : TermPlot x) (b : ∀ d ∈ l, CrossingChartPlot d)
    (h : ∀ p, Admits (x p) (readList l p)) :
    TermPlot (fun p => resolveAll (x p) (readList l p)) := by
  induction l generalizing x with
  | nil => exact a
  | cons d l ih =>
    exact ih (resolveOne_plot a (b d (by simp))
      (fun p => (h p).first)) (fun _ m => b _ (.tail _ m)) (fun p => (h p).rest)

lemma resolutionStep_para (f : CrossingTransport D) {x : ∀ p, ClosedTerm X True (s p)}
    {d : P → CrossingChart M}
    (a : TermPlot x) (b : CrossingChartPlot d) (h : ∀ p, Fits (x p) (d p)) (p q) :
    Parallel D x (fun p => resolveOne (x p) (d p)) p q
      (resolutionStep f (x p) (d p)) (resolutionStep f (x q) (d q)) := by
  rw [show (fun p => resolveOne (x p) (d p)) = _ from funext fun p => resolveOne_eq (h p),
    resolutionStep_eq _ (h p), resolutionStep_eq _ (h q)]
  exact insertedArrow_para _ a b h p q

lemma resolutionArrow_para (f : CrossingTransport D) {x : ∀ p, ClosedTerm X True (s p)}
    (a : TermPlot x) (b : ∀ d ∈ l, CrossingChartPlot d)
    (h : ∀ p, Admits (x p) (readList l p)) (p q) :
    Parallel D x (fun p => resolveAll (x p) (readList l p)) p q
      (resolutionArrow f (x p) (readList l p)) (resolutionArrow f (x q) (readList l q)) := by
  induction l generalizing x with
  | nil => exact Parallel.point a
  | cons d l ih =>
    have m p := (h p).first
    have t := b d (by simp)
    exact (ih (resolveOne_plot a t m) (fun _ n => b _ (.tail _ n))
      (fun p => (h p).rest)).mul (resolutionStep_para _ a t m p q)

end

section
variable {s : WeightedTangle.Site M} {t : WeightedTangle.Site N} {A : Context X g t s}
  {l : List (CrossingChart M)}

lemma resolveAll_outer (a : Admits A l) (x : ClosedTerm X g t) :
    resolveAll (A.fill x) l = Context.fill (resolveAll A l) x := by
  induction l generalizing A with
  | nil => rfl
  | cons d l ih =>
    rw [resolveAll_cons, resolveAll_cons, ← ih a.rest, resolveOne_eq (a.first.outer x),
      resolveOne_eq a.first, makePositive_outer]

lemma resolveAll_inner (A : Context X g t s) {x : ClosedTerm X g t} {m}
    (a : Admits x m) :
    resolveAll (A.fill x) (m.map (nonzeroOffsetCrossingChart plain (A.placements ()))) =
      A.fill (resolveAll x m) := by
  induction m generalizing x with
  | nil => rfl
  | cons d m ih =>
    rw [List.map_cons, resolveAll_cons, resolveAll_cons, ← ih a.rest,
      resolveOne_eq (a.first.inner A),resolveOne_eq a.first,makePositive_inner]

lemma resolveAll_fill (a : Admits A l) {m} {x : ClosedTerm X g t} (b : Admits x m) :
    resolveAll (A.fill x) (l ++ m.map (nonzeroOffsetCrossingChart plain (A.placements ()))) =
      Context.fill (resolveAll A l) (resolveAll x m) := by
  rw [resolveAll_append, resolveAll_outer a, ← resolveAll_inner (resolveAll A l) b,
      resolveAll_slots]

lemma resolutionArrow_outer (f : CrossingTransport D) {A : Context X True t s} (a : Admits A l)
    {x y} {v : Arrow C t} (e : Ends x y v) {g} (gv : v.grade g) :
    resolutionArrow f (A.fill y) l * W.applyContext A v =
      W.applyContext (resolveAll A l) v * resolutionArrow f (A.fill x) l := by
  induction l generalizing A with
  | nil =>
    rw [resolutionArrow, resolutionArrow, resolveAll_nil, (e.applyContext W A).left,
        (e.applyContext W A).right]
  | cons d l ih =>
    rw [resolutionArrow,resolutionArrow, resolveAll_cons, mul_assoc, resolutionStep_eq _ (a.first.outer y),
      insertedArrow_swap f a.first e gv, ← mul_assoc, resolveOne_eq (a.first.outer y), makePositive_outer a.first,
      ← resolveOne_eq a.first, ih a.rest, mul_assoc, resolveOne_eq (a.first.outer x),
      makePositive_outer a.first,resolutionStep_eq _ (a.first.outer x),resolveOne_eq a.first]

lemma resolutionArrow_inner (f : CrossingTransport D) (A : Context X True t s)
    {x : ClosedTerm X True t} {m}
    (b : Admits x m) :
    resolutionArrow f (A.fill x) (m.map (nonzeroOffsetCrossingChart plain (A.placements ()))) =
      W.applyContext A (resolutionArrow f x m) := by
  induction m generalizing x with
  | nil => exact (W.applyContext_idArrow ..).symm
  | cons d m ih =>
    rw [List.map_cons,resolutionArrow,resolutionArrow, resolutionStep_eq _ (b.first.inner A),
      insertedArrow_inner f b.first, resolveOne_eq (b.first.inner A), makePositive_inner b.first,← resolveOne_eq b.first,
      ih b.rest, resolutionStep_eq _ b.first,W.applyContext_mul]
    rw [(resolutionArrow_isoBetween ..).src,resolveOne_eq b.first,(insertedArrow_isoBetween ..).tgt]

lemma resolutionArrow_fill (f : CrossingTransport D) {A : Context X True t s} (a : Admits A l)
    {x : ClosedTerm X True t} {m} (b : Admits x m) :
    resolutionArrow f (A.fill x) (l ++ m.map (nonzeroOffsetCrossingChart plain (A.placements ()))) =
      W.applyContext (resolveAll A l) (resolutionArrow f x m) * resolutionArrow f (A.fill x) l := by
  rw [resolutionArrow_append, resolveAll_outer a, ← resolutionArrow_inner f (resolveAll A l) b,
      resolveAll_slots]

end

namespace CompatibleReweighting
variable {f : CrossingTransport D} {f' : CrossingTransport D'} (J : CompatibleReweighting f f')
  {s : WeightedTangle.Site M}

lemma mark_resolveAll {x : ClosedTerm X False s} {l} (a : Admits x l) :
    J.mark (resolveAll x l) = resolveAll (J.mark x) (l.map J.spot) := by
  induction l generalizing x with
  | nil => rfl
  | cons d l ih =>
    rw [resolveAll_cons, ih a.rest, List.map_cons, resolveAll_cons,
      resolveOne_eq (J.markFits a.first),resolveOne_eq a.first,J.mark_makePositive a.first]

lemma over_resolutionArrow {x : ClosedTerm X True s} {l} (a : Admits x l) :
    J.over (resolutionArrow f x l) = resolutionArrow f' (J.mapRegularTerm x) (l.map J.spot) := by
  induction l generalizing x with
  | nil => exact over_point J.map.toInterpretationMap x
  | cons d l ih =>
    have h : Ends x (resolveOne x d) (resolutionStep f x d) := by
      rw [resolveOne_eq a.first,resolutionStep_eq _ a.first]; exact (insertedArrow_isoBetween ..).toEnds
    refine Eq.trans (over_mul J.map.toInterpretationMap
      (resolutionArrow_isoBetween f (resolveOne x d) l).toEnds h) ?_
    change J.over _ * J.over _ = _
    rw [ih a.rest, List.map_cons, resolutionArrow, resolveOne_eq a.first,
        resolutionStep_eq _ a.first, J.over_insertedArrow a.first, J.mapRegularTerm_makePositive a.first, resolveOne_eq (J.fits_mapRegularTerm a.first),
        resolutionStep_eq _ (J.fits_mapRegularTerm a.first)]

end CompatibleReweighting

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
variable {C : Interpretation X} {W : FunctorialAction C} {D : Transport W True}
  {E : Interpretation Y} {V : FunctorialAction E} {D' : Transport V True}

section
variable {s : WeightedTangle.Site M} {x x' y y' : ClosedTerm X True s} {U V' V'' u v : Arrow C s}

structure CommutingSquare (U V u v : Arrow C s) : Prop where
  bottom : Ends U.src V.src u
  top : Ends U.tgt V.tgt v
  comm : V * u = v * U

lemma CommutingSquare.make (l : Ends x x' U) (r : Ends y y' V')
    (h : Ends x y u) (g : Ends x' y' v)
    (e : V' * u = v * U) : CommutingSquare U V' u v :=
  ⟨by rwa [l.src, r.src], by rwa [l.tgt, r.tgt], e⟩

lemma CommutingSquare.mul {i j} (h : CommutingSquare V' V'' i j) (g : CommutingSquare U V' u v) :
    CommutingSquare U V'' (i * u) (j * v) :=
  ⟨h.bottom.mul g.bottom, h.top.mul g.top,
   by rw [← mul_assoc,h.comm,mul_assoc,g.comm,mul_assoc]⟩

lemma CommutingSquare.trans {U' w} (h : CommutingSquare U V' u v) (g : CommutingSquare U' V'' v w) :
    CommutingSquare (U' * U) (V'' * V') u w :=
  ⟨h.bottom, g.top, by rw [mul_assoc, h.comm, ← mul_assoc, g.comm, mul_assoc]⟩

lemma CommutingSquare.point (l : Ends x x' U) :
    CommutingSquare U U (C.idArrow x) (C.idArrow x') :=
  .make l l (.line _) (.line _) (l.right.trans l.left.symm)

lemma CommutingSquare.unique (l : IsoBetween x x' U) (h : CommutingSquare U V' u v)
    {w} (g : CommutingSquare U V' u w) : v = w :=
  l.cancel (l.tgt ▸ h.top) (l.tgt ▸ g.top) (h.comm.symm.trans g.comm)

lemma CommutingSquare.monic (r : IsoBetween y y' V') (h : CommutingSquare U V' u v)
    {w} (g : CommutingSquare U V' w v) : u = w :=
  r.cancelL (r.src ▸ h.bottom) (r.src ▸ g.bottom) (h.comm.trans g.comm.symm)

lemma shape : Ends U.src U.tgt U := ⟨rfl, rfl⟩

lemma CommutingSquare.applyContext (W : FunctorialAction C) (h : CommutingSquare U V' u v)
    {t : WeightedTangle.Site N} (A : Context X True s t) :
    CommutingSquare (W.applyContext A U) (W.applyContext A V') (W.applyContext A u)
      (W.applyContext A v) :=
  ⟨h.bottom.applyContext W A, h.top.applyContext W A, by
    rw [← W.applyContext_mul _ _ _ h.bottom.tgt.symm, h.comm, W.applyContext_mul _ _ _ h.top.src]⟩

lemma CommutingSquare.map {F : TermMap X Y g} (R : InterpretationMap C E F)
    (h : CommutingSquare U V' u v) :
    CommutingSquare (R.mapArrow U) (R.mapArrow V') (R.mapArrow u) (R.mapArrow v) :=
  ⟨h.bottom.map R, h.top.map R, by
    rw [← over_mul R shape h.bottom, h.comm, over_mul R h.top shape]⟩

lemma flank (l : Ends x' x U) (r : Ends y y' V') (hl : U.grade 0) (hr : V'.grade 0) :
    ∃ f : Morita.CohomologyMap (C.complex x y) (C.complex x' y'), ∀ i,
      C.arrow _ _ (f i) = V' * (C.arrow _ _ i * U) := by
  obtain ⟨a, rfl⟩ := l.rep
  obtain ⟨b, rfl⟩ := r.rep
  refine ⟨(Morita.CohomologyMap.atLeft ((C.category s).underlying.compPair (C.eval x') _ _)
        (x := b) hr).comp
    (Morita.CohomologyMap.atRight ((C.category s).underlying.compPair _ _ (C.eval y)) (y := a) hl), fun i => ?_⟩
  rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul]
  rfl

lemma CommutingSquare.up (l : IsoBetween x x' U) (r : IsoBetween y y' V') :
    ∃ f : Morita.CohomologyMap (C.complex x y) (C.complex x' y'),
      ∀ i, CommutingSquare U V' (C.arrow _ _ i) (C.arrow _ _ (f i)) := by
  obtain ⟨a, h, g, _, k⟩ := l.dual
  obtain ⟨f, j⟩ := flank h r.toEnds g r.grade
  refine ⟨f, fun i => .make l.toEnds r.toEnds (.line _) (.line _) ?_⟩
  rw [j, mul_assoc, mul_assoc, k, (Ends.line i).right]

lemma CommutingSquare.down (l : IsoBetween x x' U) (r : IsoBetween y y' V') :
    ∃ f : Morita.CohomologyMap (C.complex x' y') (C.complex x y),
      ∀ i, CommutingSquare U V' (C.arrow _ _ (f i)) (C.arrow _ _ i) := by
  obtain ⟨b, h, g, k, _⟩ := r.dual
  obtain ⟨f, j⟩ := flank l.toEnds h l.grade g
  refine ⟨f, fun i => .make l.toEnds r.toEnds (.line _) (.line _) ?_⟩
  rw [j, ← mul_assoc, k, ((Ends.line i).mul l.toEnds).left]

end

lemma allowCollisions_ext {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x y : Term X True t s} (e : x.allowCollisions = y.allowCollisions) : x = y :=
  by
    have ew := congrArg Term.profile e
    have em := congrArg Term.marks e
    have ee := congrFun (congrArg Term.placements e)
    exact Term.ext ew em ee

variable {s : P → WeightedTangle.Site M}

section
variable {t : P → ∀ i, WeightedTangle.Site (L i)} {x : ∀ p, Term X False (t p) (s p)}

structure Resolution (x : ∀ p, Term X False (t p) (s p)) where
  charts : ChartFamilies P M
  smooth : TermPlot x
  resolves : CoversByCharts bounds x charts

lemma patchable (h : Plot x) {p} (e : TransverseDoublePoints (x p).profile) :
    ∀ᶠ u in LocalReparam.net p, Nonempty (Resolution (fun q => x (u.map q))) := by
  filter_upwards [h p, resolvable bounds h e] with u g h
  obtain ⟨l, h⟩ := h
  exact ⟨⟨l, g, h⟩⟩

namespace Resolution
variable (a : Resolution x)

lemma ext {a b : Resolution x} (e : a.charts = b.charts) : a = b := by
  cases a; cases b; cases e; rfl

def pull (j : Q ⟶ P) : Resolution (fun p => x (j p)) :=
  ⟨pullCharts j a.charts, a.smooth.reindex j, a.resolves.reindex j⟩

def null (h : TermPlot x) (g : ∀ p, DisjointWeights (x p).profile) : Resolution x :=
  ⟨[], h, resolve (by simp) (by simp [Split])
    (fun p _ hz => (disjointWeights_iff.mp (g p) _ hz).elim)⟩

abbrev read (p) := chartsAt x a.charts p

lemma pull_read (j : Q ⟶ P) (p) : (a.pull j).read p = a.read (j p) :=
  collisionExtension_pullCharts j p

lemma admits (p) : Admits (x p) (a.read p) :=
  (a.resolves.admits (plot a.smooth) p).1

lemma valid {p} (h : DisjointWeights (x p).profile) :
    Admits ((x p).valid h) (a.read p) :=
  (a.admits _).wrap _

def resolved (p) :=
  (resolveAll (x p) (a.read p)).valid
    (resolveAll_clean (a.admits p) (a.resolves.admits (plot a.smooth) p).2)

lemma resolved_plot : TermPlot a.resolved :=
  (resolveAll_plot a.smooth (a.resolves.crossingChartPlot (plot a.smooth)) a.admits).valid _

lemma resolved_allowCollisions (p) :
    (a.resolved p).allowCollisions = resolveAll (x p) (a.read p) := rfl

lemma resolveAll_eq {p} (h : DisjointWeights (x p).profile) :
    resolveAll ((x p).valid h) (a.read p) = a.resolved p :=
  allowCollisions_ext (resolveAll_allowCollisions (a.valid h))

lemma pull_resolved (j : Q ⟶ P) : (a.pull j).resolved = (fun p => a.resolved (j p)) := by
  funext p
  apply allowCollisions_ext
  rw [resolved_allowCollisions, resolved_allowCollisions, pull_read]

end Resolution
end
variable {x y z : ∀ p, ClosedTerm X False (s p)}
variable (f : CrossingTransport D) (a : Resolution x) (b : Resolution y) {p q r : P}

abbrev endpointsFamily (x y : ∀ p, ClosedTerm X False (s p)) (p) :=
  endpointsOf (x p) (y p)

def Resolution.resolutionArrow (a : Resolution x) (f : CrossingTransport D) {p}
    (h : DisjointWeights (x p).profile) :=
  CollisionExtension.resolutionArrow f ((x p).valid h) (a.read p)

lemma Resolution.isoBetween (a : Resolution x) (f : CrossingTransport D) {p}
    (h : DisjointWeights (x p).profile) :
    IsoBetween ((x p).valid h) (a.resolved p) (a.resolutionArrow f h) := by
  rw [← a.resolveAll_eq h]
  exact resolutionArrow_isoBetween ..

lemma pull_rise (j : Q ⟶ P) {p} (h : DisjointWeights (x (j p)).profile) :
    (a.pull j).resolutionArrow f h = a.resolutionArrow f h := by
  unfold Resolution.resolutionArrow
  rw [Resolution.pull_read]

def ThroughResolution (p q : P) (u : Arrow C (s p)) (v : Arrow C (s q)) :=
  ∃ (i : (endpointsFamily x y p).Regular) (j : (endpointsFamily x y q).Regular), ∃ u' v',
    CommutingSquare (a.resolutionArrow f i.1) (b.resolutionArrow f i.2) u u' ∧
    CommutingSquare (a.resolutionArrow f j.1) (b.resolutionArrow f j.2) v v' ∧
    Parallel D a.resolved b.resolved p q u' v'

def resolutionRelation (p q : P) : ArrowRelation C M := bundleRelation (ThroughResolution f a b p q)

lemma cross_throughResolution {f : CrossingTransport D} {a : Resolution x} {b : Resolution y}
    {u v} :
    relates (resolutionRelation f a b p q) u v ↔ ThroughResolution f a b p q u v :=
  smoothNormalization

lemma cross_transportRelation (p q) :
    TransportRelation (endpointsFamily x y p) (endpointsFamily x y q)
      (resolutionRelation f a b p q) := by
  refine bundleRelation_transportRelation (a := endpointsFamily x y p) (b := endpointsFamily x y q)
    (ThroughResolution f a b p q) ?_ ?_ ?_
  · rintro _ _ ⟨i, j, _, _, l, r, _⟩
    have el := l.bottom
    have er := r.bottom
    rw [(a.isoBetween ..).src, (b.isoBetween ..).src] at el er
    exact ⟨bundled_at_endpoints i el, bundled_at_endpoints j er⟩
  · rintro _ _ _ ⟨_, _, _, _, l, r, h⟩ ⟨_, _, _, _, l', r', h'⟩
    cases l.unique (a.isoBetween ..) l'
    cases h.unique h'
    exact r.monic (b.isoBetween ..) r'
  · intro i j
    obtain ⟨g, l⟩ := CommutingSquare.up (a.isoBetween f i.1) (b.isoBetween f i.2)
    obtain ⟨k, r⟩ := CommutingSquare.down (a.isoBetween f j.1) (b.isoBetween f j.2)
    exact ⟨k.comp ((send D p q a.resolved_plot b.resolved_plot).comp g),
      fun u => ⟨i, j, _, _, l u, r _, .line _ _ _⟩⟩

lemma cross_transportSystem :
    TransportSystem (endpointsFamily x y) (resolutionRelation f a b) where
  transportRelation := cross_transportRelation f a b
  self p := by
    symm
    apply (identityRelation_transportRelation ..).equal (cross_transportRelation ..)
    rintro _ _ ⟨⟨i, u, rfl⟩, rfl⟩
    obtain ⟨g, l⟩ := CommutingSquare.up (a.isoBetween f i.1) (b.isoBetween f i.2)
    exact smoothNormalization.mpr ⟨i, i, _, _, l u, l u,
      .self a.resolved_plot b.resolved_plot (.line _)⟩
  split p q r e := by
    apply ((cross_transportRelation f a b p q).compose (cross_transportRelation f a b q r)
        e).equalRelates
      (cross_transportRelation ..)
    intro _ _ u v h
    obtain ⟨_, k, k'⟩ := (cross_transportRelation ..).factor h
    obtain ⟨i, _, _, _, l, m, j⟩ := cross_throughResolution.mp k
    obtain ⟨_, w, _, _, m', n, t⟩ := cross_throughResolution.mp k'
    cases m.unique (a.isoBetween ..) m'
    exact cross_throughResolution.mpr ⟨i, w, _, _, l, n, j.trans t⟩

lemma cross_pull (j : Q ⟶ P) (p q) :
    resolutionRelation f (a.pull j) (b.pull j) p q = resolutionRelation f a b (j p) (j q) := by
  symm
  apply (cross_transportRelation f a b (j p) (j q)).equalRelates (cross_transportRelation _
      (a.pull j) (b.pull j) p q)
  intro i k u v h
  obtain ⟨_, _, u', v', l, r, t⟩ := cross_throughResolution.mp h
  exact cross_throughResolution.mpr ⟨i,k,u',v',by rw [pull_rise,pull_rise]; exact l,
    by rw [pull_rise,pull_rise]; exact r,
    by rw [Resolution.pull_resolved,Resolution.pull_resolved]; exact t.pull⟩

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
