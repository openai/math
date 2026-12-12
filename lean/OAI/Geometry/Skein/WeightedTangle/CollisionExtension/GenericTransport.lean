import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.SimultaneousResolution

/-!
Families in general position carry a transport relation between generic endpoints. Compatible
reweightings preserve the relation.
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
variable {s : P → WeightedTangle.Site M}
variable {x y z : ∀ p, ClosedTerm X False (s p)}
variable (f : CrossingTransport D) (a : Resolution x) (b : Resolution y) {p q r : P}

section
variable {x y x' y' : ∀ p, ClosedTerm X True (s p)} {p q : P}

lemma Parallel.raise {U U' V V' u u'}
    (l : Parallel D x x' p q U U') (r : Parallel D y y' p q V V')
    (lu : IsoBetween (x p) (x' p) U) (rv : IsoBetween (y p) (y' p) V)
    (h : Parallel D x y p q u u') :
    ∃ v v', CommutingSquare U V u v ∧ CommutingSquare U' V' u' v' ∧ Parallel D x' y' p q v v' := by
  obtain ⟨i, rfl⟩ := h.start.rep
  obtain ⟨f, k⟩ := CommutingSquare.up lu rv
  obtain ⟨_, xl, _⟩ := id l
  obtain ⟨_, yr, _⟩ := id r
  obtain ⟨w, t⟩ := some D xl yr (.line (f i)) q
  refine ⟨_, w, k i,
    .make l.finish r.finish h.finish t.finish ?_, t⟩
  have g := r.mul h
  rw [(k i).comm] at g
  exact g.unique (t.mul l)

end

lemma exists_parallel_comparison {a' : Resolution x} (m : a.charts ⊆ a'.charts) :
    ∃ U : ∀ p, Arrow C (s p),
      (∀ p q, Parallel D a.resolved a'.resolved p q (U p) (U q)) ∧
      (∀ p, IsoBetween (a.resolved p) (a'.resolved p) (U p)) ∧
      (∀ p (h : DisjointWeights (x p).profile), a'.resolutionArrow f h = U p *
          a.resolutionArrow f h) := by
  obtain ⟨r, e⟩ : ∃ r, a'.charts.Perm (a.charts ++ r) := by
    classical
    exact ⟨_, (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp
      (List.subperm_of_subset a.resolves.nodup m))).symm⟩
  let l := crossingCharts x r
  have perm p : (a'.read p).Perm (a.read p ++ readList l p) := by
    dsimp only [Resolution.read, chartsAt, crossingCharts, readList, l]
    rw [← List.map_append, ← List.map_append]
    exact (e.map _).map _
  have ppd d (h : d ∈ l) : CrossingChartPlot d :=
    a'.resolves.crossingChartPlot (plot a'.smooth) d (by
      obtain ⟨_, i, rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨_, e.mem_iff.mpr (List.mem_append_right _ i), rfl⟩)
  have g p : Admits (a.resolved p) (readList l p) :=
    ((a'.admits p).perm (perm p)).right.wrap _
  have eq : a'.resolved = (fun p => resolveAll (a.resolved p) (readList l p)) := by
    funext p
    apply allowCollisions_ext
    rw [Resolution.resolved_allowCollisions, resolveAll_perm (a'.admits _) (perm p),
        resolveAll_append,
      resolveAll_allowCollisions (g _), Resolution.resolved_allowCollisions]
  refine ⟨fun p => resolutionArrow f (a.resolved p) (readList l p),
    by rw [eq]; exact resolutionArrow_para f a.resolved_plot ppd g,
    by rw [eq]; exact fun _ => resolutionArrow_isoBetween ..,
    fun p h => ?_⟩
  rw [Resolution.resolutionArrow, resolutionArrow_perm f (a'.valid h) (perm _),
      resolutionArrow_append, a.resolveAll_eq]
  rfl

lemma cross_incl {a' : Resolution x} {b' : Resolution y}
    (m : a.charts ⊆ a'.charts) (n : b.charts ⊆ b'.charts) :
    resolutionRelation f a b = resolutionRelation f a' b' := by
  obtain ⟨_, xl, xs, xe⟩ := exists_parallel_comparison f a m
  obtain ⟨_, yl, ys, ye⟩ := exists_parallel_comparison f b n
  funext p q
  apply (cross_transportRelation ..).equalRelates (cross_transportRelation ..)
  intro i j u v h
  obtain ⟨_, _, _, _, l, r, t⟩ := cross_throughResolution.mp h
  obtain ⟨_, _, g, k, w⟩ := Parallel.raise (xl p q) (yl p q) (xs _) (ys _) t
  exact cross_throughResolution.mpr ⟨i,j,_,_,by rw [xe,ye]; exact l.trans g,
    by rw [xe,ye]; exact r.trans k,w⟩

lemma commutingSquare_point {s : WeightedTangle.Site M} {x y : ClosedTerm X True s}
    {u} (h : Ends x y u) :
    CommutingSquare (C.idArrow x) (C.idArrow y) u u :=
  ⟨h, h, h.left.trans h.right.symm⟩

lemma cross_para {x y : ∀ p, ClosedTerm X True (s p)}
    (a : Resolution (fun p => (x p).allowCollisions)) (b : Resolution
        (fun p => (y p).allowCollisions)) {u v}
    (h : Parallel D x y p q u v) :
    relates (resolutionRelation f a b p q) u v := by
  rw [← cross_incl f (.null a.smooth (fun p => (x p).disjointWeights))
    (.null b.smooth (fun p => (y p).disjointWeights)) (List.nil_subset a.charts) (List.nil_subset b.charts)]
  exact cross_throughResolution.mpr ⟨⟨(x p).disjointWeights, (y p).disjointWeights⟩,
      ⟨(x q).disjointWeights, (y q).disjointWeights⟩,
    _, _, commutingSquare_point h.start, commutingSquare_point h.finish, h⟩

lemma cross_const {s : WeightedTangle.Site M} {x y : ClosedTerm X False s}
    (a : Resolution (fun _ : P => x)) (b : Resolution (fun _ : P => y)) (p q) :
    resolutionRelation f a b p q = identityRelation C (endpointsOf x y) := by
  symm
  apply (identityRelation_transportRelation C (endpointsOf x y)).equal
    (cross_transportRelation f a b p q)
  rintro _ _ ⟨⟨i, u, rfl⟩, rfl⟩
  exact cross_para (x := fun _ => x.valid i.1) (y := fun _ => y.valid i.2)
    f a b (.const (.line u))

lemma TransportRelation.ifRegular {a b : Endpoints X M} {R S : ArrowRelation C M}
    (j : TransportRelation a b R) (k : TransportRelation a b S) (h : a.Regular → b.Regular → R =
        S) :
    R = S :=
  j.equal k fun _ _ g =>
    let ⟨i, _⟩ := j.start g
    let ⟨r, _⟩ := j.finish g
    (h i r) ▸ g

lemma TransportSystem.lock {B : Type} {a : B → Endpoints X M} {T : B → B → ArrowRelation C M}
    (h : TransportSystem a T) (p q r t : B) (u : a p = a r) (v : a q = a t)
    (l : T p r = identityRelation C (a p)) (g : T q t = identityRelation C (a q)) : T p q =
      T r t := by
  apply (h.transportRelation p q).ifRegular (by rw [u, v]; exact h.transportRelation r t)
  intro i j
  rw [u] at i l
  exact ((h.transportRelation p q).right.symm.trans (by rw [← g,h.split p q t j,← h.split p r t i,l,
    (h.transportRelation r t).left]))

lemma cross_cylinder (a : Resolution (fun t : CollisionExtension.cylinder P => x
        (baseProjection t)))
    (b : Resolution (fun t : CollisionExtension.cylinder P => y (baseProjection t))) :
    resolutionRelation f (a.pull (timeSlice P 0)) (b.pull (timeSlice P 0)) =
    resolutionRelation f (a.pull (timeSlice P 1)) (b.pull (timeSlice P 1)) := by
  have g p := (cross_pull f a b (Topology.Prism.onRight p Time) 0 1).symm.trans
    (cross_const (x := x p) (y := y p) f _ _ _ _)
  funext p q
  rw [cross_pull, cross_pull]
  exact (cross_transportSystem ..).lock _ _ _ _ rfl rfl (g p) (g q)

lemma Resolution.cylinder (u : Time) : (a.pull baseProjection).pull (timeSlice P u) = a := by
  apply Resolution.ext
  change pullCharts _ (pullCharts _ a.charts) = _
  simp only [pullCharts, List.map_map, comp_def]
  exact List.map_id ..

lemma link_indep {H : Type*} {F : Resolution x → H}
    (i : ∀ a b : Resolution x, a.charts ⊆ b.charts → F a = F b)
    (j : ∀ c : Resolution (fun t : CollisionExtension.cylinder P => x (baseProjection t)),
      F (c.pull (timeSlice P 0)) = F (c.pull (timeSlice P 1)))
    {l k} (h : CommonRefinement bounds x l k) :
    ∀ a b : Resolution x, a.charts = l → b.charts = k → F a = F b := by
  induction h with
  | sub _ _ m =>
    exact fun a b u v => (i b a (by rwa [u, v])).symm
  | path r =>
    intro a b u v
    let c : Resolution _ := ⟨_, a.smooth.reindex baseProjection, r⟩
    exact (congrArg F (show a = c.pull (timeSlice P 0) from Resolution.ext u)).trans
      ((j c).trans (congrArg F (Resolution.ext v.symm)))
  | symm _ ih => exact fun _ _ u v => (ih _ _ v u).symm
  | trans h _ ih k =>
    intro a b u v
    exact (ih a ⟨_, a.smooth, h.ends.2⟩ u rfl).trans (k _ b rfl v)

lemma cross_links (a' : Resolution x) (b' : Resolution y)
    (h : CommonRefinement bounds x a.charts a'.charts) (k : CommonRefinement bounds y b.charts
        b'.charts) :
    resolutionRelation f a b = resolutionRelation f a' b' := by
  refine (link_indep (F := fun c => resolutionRelation f c b)
    (fun _ _ g => cross_incl f _ _ g (fun _ => id)) ?_ h a a' rfl rfl).trans
    (link_indep (F := fun c => resolutionRelation f a' c)
      (fun _ _ g => cross_incl f _ _ (fun _ => id) g) ?_ k b b' rfl rfl)
  · intro c
    have e := cross_cylinder f c (b.pull baseProjection)
    rwa [Resolution.cylinder, Resolution.cylinder] at e
  · intro c
    have e := cross_cylinder f (a'.pull baseProjection) c
    rwa [Resolution.cylinder, Resolution.cylinder] at e

lemma cross_overlap (a' : Resolution x) (b' : Resolution y) {r}
    (g : TransverseDoublePoints (x r).profile) (h : TransverseDoublePoints (y r).profile) :
    ∀ᶠ t in 𝓝 (r, r), resolutionRelation f a b t.1 t.2 = resolutionRelation f a' b' t.1 t.2 := by
  obtain ⟨u, i, j⟩ := ((overlap (plot a.smooth) g a.resolves a'.resolves).and
    (overlap (plot b.smooth) h b.resolves b'.resolves)).exists
  filter_upwards [(continuous_fst.continuousAt (x := (r, r))).eventually u.fix,
    (continuous_snd.continuousAt (x := (r, r))).eventually u.fix] with t hp hq
  rw [← hp, ← hq, ← cross_pull, ← cross_pull,
    cross_links f _ _ (a'.pull u.map) (b'.pull u.map) i j]

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

/-! Horizontal and vertical operations on patch transport. -/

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
variable {s : P → WeightedTangle.Site M}
variable {x y z : ∀ p, ClosedTerm X False (s p)}
variable (f : CrossingTransport D) (a : Resolution x) (b : Resolution y) {p q r : P}

lemma cross_point {i j} :
    relates (resolutionRelation f a a p q)
      (C.idArrow ((x p).valid i)) (C.idArrow ((x q).valid j)) :=
  cross_throughResolution.mpr ⟨⟨i, i⟩, ⟨j, j⟩, _, _,
    .point (a.isoBetween ..).toEnds, .point (a.isoBetween ..).toEnds,
    .point a.resolved_plot⟩

lemma cross_respectsComposition (c : Resolution z) (p q : P) :
    RespectsComposition (s p) (s q) (resolutionRelation f b c p q) (resolutionRelation f a b p q)
      (resolutionRelation f a c p q) := by
  intro _ _ _ _ h k
  obtain ⟨i, j, _, _, l, r, w⟩ := cross_throughResolution.mp h
  obtain ⟨i', j', _, _, l', r', w'⟩ := cross_throughResolution.mp k
  exact cross_throughResolution.mpr ⟨⟨i'.1, i.2⟩, ⟨j'.1, j.2⟩, _, _, l.mul l', r.mul r', w.mul w'⟩

variable {t : P → WeightedTangle.Site N} {A : ∀ p, Context X False (s p) (t p)}

abbrev fillFamily (A : ∀ p, Context X False (s p) (t p)) (x : ∀ p, ClosedTerm X False (s p)) (p) :=
  (A p).fill (x p)

lemma regular_fill {p} (k : DisjointWeights (A p).profile) (i : DisjointWeights (x p).profile) :
    DisjointWeights (fillFamily A x p).profile :=
  (A p).fill_disjointWeights _ k i

def Resolution.into (c : Resolution A) (a : Resolution x) : Resolution (fillFamily A x) :=
  ⟨_, c.smooth.fill a.smooth, c.resolves.fill a.resolves (plot c.smooth)⟩

lemma into_positiveInsertion (c : Resolution A) :
    (c.into a).resolved = (fun p => Context.fill (c.resolved p) (a.resolved p)) := by
  funext p
  apply allowCollisions_ext
  rw [Resolution.resolved_allowCollisions]
  change resolveAll _ (chartsAt _ (c.charts ++ insertedCharts A a.charts) p) = _
  rw [collisionExtension_fill c.resolves a.resolves, resolveAll_fill (c.admits p) (a.admits p)]
  rfl

lemma into_rise (c : Resolution A) {p} (k : DisjointWeights (A p).profile)
    (i : DisjointWeights (x p).profile) :
    (c.into a).resolutionArrow f (regular_fill k i) =
      W.applyContext (c.resolved p) (a.resolutionArrow f i) *
        resolutionArrow f (Context.fill ((A p).valid k) ((x p).valid i)) (c.read p) := by
  have e : (c.into a).read p = _ := collisionExtension_fill c.resolves a.resolves p
  rw [Resolution.resolutionArrow, e]
  exact (resolutionArrow_fill f (c.valid k) (a.valid i)).trans (by rw [c.resolveAll_eq]; rfl)

lemma into_commutingSquare (c : Resolution A) {p} (k : DisjointWeights (A p).profile) {i j u v d}
    (h : CommutingSquare (a.resolutionArrow f i) (b.resolutionArrow f j) u v) (g : u.grade d) :
    CommutingSquare ((c.into a).resolutionArrow f (regular_fill k i))
      ((c.into b).resolutionArrow f (regular_fill k j))
      (W.applyContext ((A p).valid k) u) (W.applyContext (c.resolved p) v) := by
  rw [into_rise f a c k i, into_rise f b c k j]
  refine CommutingSquare.trans ?_ (h.applyContext W _)
  have e := h.bottom
  rw [(a.isoBetween ..).src, (b.isoBetween ..).src] at e
  refine .make (resolutionArrow_isoBetween ..).toEnds (resolutionArrow_isoBetween ..).toEnds
    (e.applyContext W _) ?_ ?_
  · rw [resolveAll_outer (c.valid k), resolveAll_outer (c.valid k), c.resolveAll_eq]
    exact e.applyContext W _
  rw [resolutionArrow_outer f (c.valid k) e g, c.resolveAll_eq]

lemma cross_acts (c : Resolution A) {p q} (k : DisjointWeights (A p).profile)
    (m : DisjointWeights (A q).profile) :
    Acts W ((A p).valid k) ((A q).valid m) (resolutionRelation f a b p q)
      (resolutionRelation f (c.into a) (c.into b) p q) := by
  intro u v d h g
  obtain ⟨i, j, _, _, l, r, w⟩ := cross_throughResolution.mp h
  exact cross_throughResolution.mpr ⟨⟨regular_fill k i.1, regular_fill k i.2⟩,
      ⟨regular_fill m j.1, regular_fill m j.2⟩, _, _,
    into_commutingSquare f a b c k l g,
    into_commutingSquare f a b c m r ((cross_transportRelation ..).grade h g),
    by rw [into_positiveInsertion,into_positiveInsertion]; exact w.applyContext c.resolved_plot⟩

namespace CompatibleReweighting
variable {f : CrossingTransport D} {f' : CrossingTransport D'} (J : CompatibleReweighting f f')

abbrev imageOf (x : ∀ p, ClosedTerm X False (s p)) (p) := J.mark (x p)

def imageResolution (a : Resolution x) : Resolution (J.imageOf x) :=
  ⟨_, J.action.termMap.plot a.smooth, a.resolves.relabel J.action J.preservesOrder _ _⟩

lemma image_read (a : Resolution x) (p) :
    (J.imageResolution a).read p = (a.read p).map J.spot :=
  collisionExtension_carry (e := fun _ => identityPlacement M) a.resolves p (J.project _)

lemma image_positiveInsertion (a : Resolution x) :
    (J.imageResolution a).resolved = (fun p => J.mapRegularTerm (a.resolved p)) := by
  funext p
  apply allowCollisions_ext
  rw [Resolution.resolved_allowCollisions, image_read]
  exact (J.mark_resolveAll (a.admits _)).symm

lemma image_disjointWeights {p} (i : DisjointWeights (x p).profile) :
    DisjointWeights (J.imageOf x p).profile :=
  J.action.termMap.disjointWeights _ i

lemma image_rise (a : Resolution x) {p} (i : DisjointWeights (x p).profile) :
    J.over (a.resolutionArrow f i) = (J.imageResolution a).resolutionArrow f'
      (J.image_disjointWeights i) := by
  rw [Resolution.resolutionArrow, Resolution.resolutionArrow, image_read]
  exact J.over_resolutionArrow (a.valid i)

lemma image_mapsRelation (a : Resolution x) (b : Resolution y) (p q : P) :
    MapsRelation J.map.toInterpretationMap (s p) (s q) (resolutionRelation f a b p q)
      (resolutionRelation f' (J.imageResolution a) (J.imageResolution b) p q) := by
  intro u v h
  obtain ⟨i, j, u', v', l, r, w⟩ := cross_throughResolution.mp h
  exact cross_throughResolution.mpr
    ⟨⟨J.image_disjointWeights i.1, J.image_disjointWeights i.2⟩, ⟨J.image_disjointWeights j.1, J.image_disjointWeights j.2⟩,
      J.over u', J.over v',
      by rw [← J.image_rise a i.1,← J.image_rise b i.2]; exact l.map J.map.toInterpretationMap,
      by rw [← J.image_rise a j.1,← J.image_rise b j.2]; exact r.map J.map.toInterpretationMap,
      by rw [J.image_positiveInsertion,J.image_positiveInsertion]; exact w.map J.map⟩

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
variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {x : ∀ p, Term X False (t p) (s p)}

def regularLocus (x : ∀ p, Term X False (t p) (s p)) : Set P :=
  {p | DisjointWeights (x p).profile}

structure GenericFamily (x : ∀ p, Term X False (t p) (s p)) : Prop where
  plot : Plot x
  transverseDoublePoints (p) : TransverseDoublePoints (x p).profile
  dense : Dense (regularLocus x)

lemma GenericFamily.resolveAll (h : GenericFamily x) : IsOpen (regularLocus x) :=
  isOpen_iff_mem_nhds.mpr fun _ m => h.plot.disjointWeights_near m

lemma GenericFamily.resolution (h : GenericFamily x) (p) :
    ∀ᶠ u in LocalReparam.net p, Nonempty (Resolution (fun q => x (u.map q))) :=
  patchable h.plot (h.transverseDoublePoints p)

lemma genericFamily (h : Plot x) (m : ∀ p, DisjointWeights (x p).profile) : GenericFamily x :=
  ⟨h, fun p => transverseDoublePoints (m p), fun p => subset_closure (m p)⟩

end

def lhs (a : P → Endpoints X M) (p) := (a p).sourceTerm

def rhs (a : P → Endpoints X M) (p) := (a p).targetTerm

def Plotted (a : P → Endpoints X M) :=
  Plot (lhs a) ∧ Plot (rhs a)

def GenericEndpoints (a : P → Endpoints X M) :=
  GenericFamily (lhs a) ∧ GenericFamily (rhs a)

variable {a b c : P → Endpoints X M} {f : CrossingTransport D}
    {T S : P → P → ArrowRelation C M}

lemma Plotted.reindex (h : Plotted a) (j : Q ⟶ P) : Plotted (a ∘ j) :=
  ⟨h.1.reindex j, h.2.reindex j⟩

lemma GenericEndpoints.denseRegularLocus (h : GenericEndpoints a) : DenseRegularLocus a :=
  h.1.dense.inter_of_isOpen_left h.2.dense h.1.resolveAll

def Transverse (a : Endpoints X M) :=
  TransverseDoublePoints a.sourceTerm.profile ∧ TransverseDoublePoints a.targetTerm.profile

lemma GenericEndpoints.transverse (h : GenericEndpoints a) (p) : Transverse (a p) :=
  ⟨h.1.transverseDoublePoints p, h.2.transverseDoublePoints p⟩

def PresentedByCharts (f : CrossingTransport D) (a : P → Endpoints X M)
    (T : P → P → ArrowRelation C M) :=
  ∃ (m : Resolution (lhs a)) (n : Resolution (rhs a)), resolutionRelation f m n = T

lemma PresentedByCharts.transportSystem (g : PresentedByCharts f a T) : TransportSystem a T := by
  obtain ⟨_, _, rfl⟩ := g
  exact cross_transportSystem ..

lemma PresentedByCharts.pull (g : PresentedByCharts f a T) (j : Q ⟶ P) :
    PresentedByCharts f (a ∘ j) (fun p q => T (j p) (j q)) := by
  obtain ⟨m, n, rfl⟩ := g
  exact ⟨m.pull j, n.pull j, funext fun p => funext fun q => cross_pull ..⟩

def LocallyPresented (f : CrossingTransport D) (a : P → Endpoints X M)
    (T : P → P → ArrowRelation C M) (p) :=
  ∃ b, a =ᶠ[𝓝 p] b ∧ PresentedByCharts f b T

lemma LocallyPresented.pull (j : Q ⟶ P) {q} (h : LocallyPresented f a T (j q)) :
    LocallyPresented f (a ∘ j) (fun r s => T (j r) (j s)) q :=
  let ⟨_, e, g⟩ := h
  ⟨_, e.comp_tendsto (tendsto_prismMap j q), g.pull j⟩

lemma GenericEndpoints.presentedByCharts (h : GenericEndpoints a) (f : CrossingTransport D) (p) :
    ∃ T, LocallyPresented f a T p := by
  obtain ⟨u, ⟨m⟩, ⟨n⟩⟩ := ((h.1.resolution p).and (h.2.resolution p)).exists
  exact ⟨_, a ∘ u.map, u.fix.mono (fun _ e => congrArg a e.symm), m, n, rfl⟩

lemma LocallyPresented.agree {p} (h : LocallyPresented f a T p)
    (k : LocallyPresented f a S p) (w : Transverse (a p)) :
    ∀ᶠ x in 𝓝 (p, p), T x.1 x.2 = S x.1 x.2 := by
  obtain ⟨b, e, g⟩ := h
  obtain ⟨c, d, l⟩ := k
  obtain ⟨u, q⟩ := (LocalReparam.soon (e.symm.trans d)).exists
  have gl := l.pull u.map
  rw [← show b ∘ u.map = c ∘ u.map from funext q] at gl
  rw [e.self_of_nhds, ← u.fix.self_of_nhds] at w
  obtain ⟨m, n, i⟩ := g.pull u.map
  obtain ⟨m', n', j⟩ := gl
  have t := cross_overlap f m n m' n' (r := p) w.1 w.2
  rw [i, j] at t
  filter_upwards [t, continuous_fst.continuousAt.eventually u.fix,
    continuous_snd.continuousAt.eventually u.fix] with x r v y
  rwa [← v, ← y]

structure GenericTransport (f : CrossingTransport D) (a : P → Endpoints X M)
    (T : P → P → ArrowRelation C M) : Prop extends TransportSystem a T where
  germ {p S} : LocallyPresented f a S p →
    ∀ᶠ x in 𝓝 (p, p), T x.1 x.2 = S x.1 x.2

lemma exists_genericTransport (f : CrossingTransport D) (h : GenericEndpoints a) :
    ∃ T, GenericTransport f a T := by
  choose F k using h.presentedByCharts f
  have seed p : ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ T, LocalTransport a F U T := by
    obtain ⟨b, e, d⟩ := k p
    obtain ⟨U, i, o, m⟩ := mem_nhds_iff.mp e
    refine ⟨U, o, m, F p, ?_, ?_, ?_, ?_⟩
    · intro q r v w
      rw [show a q = _ from i v, show a r = _ from i w]
      exact d.transportSystem.transportRelation ..
    · intro q v
      rw [show a q = _ from i v]
      exact d.transportSystem.self ..
    · intro _ q _ _ v _
      rw [show a q = _ from i v]
      exact d.transportSystem.split _ _ _
    · intro q v
      exact LocallyPresented.agree ⟨_, mem_of_superset (o.mem_nhds v) i, d⟩ (k q) (h.transverse _)
  obtain ⟨T, l, g⟩ := exists_global_transport h.denseRegularLocus seed
  refine ⟨_, l, fun {p S} w => ?_⟩
  filter_upwards [g p, (k p).agree w (h.transverse _)] with _ i j
  exact i.trans j

open Classical in
def genericRelation (f : CrossingTransport D) (a : P → Endpoints X M) :=
  if h : GenericEndpoints a then (exists_genericTransport f h).choose else fun _ _ _ _ => False

lemma GenericEndpoints.genericRelation_bounds (h : GenericEndpoints a) (f : CrossingTransport D) :
    GenericTransport f a (genericRelation f a) := by
  rw [genericRelation, dite_eq_left h]
  exact (exists_genericTransport f h).choose_spec

lemma genericRelation_presentedByCharts (h : GenericEndpoints a) (g : PresentedByCharts f a T) :
    genericRelation f a = T := by
  funext p q
  refine propagate (fun p q => genericRelation f a p q = T p q) h.denseRegularLocus
    (fun p q r k i j => ?_)
    (fun _ => (h.genericRelation_bounds f).germ ⟨_, .refl .., g⟩)
    p q
  rw [← (h.genericRelation_bounds f).split p q r k, i, j, g.transportSystem.split _ _ _ k]

lemma genericRelation_pull (f : CrossingTransport D) (j : Q ⟶ P)
    (h : GenericEndpoints a) (g : GenericEndpoints (a ∘ j)) (p q) :
    genericRelation f a (j p) (j q) = genericRelation f (a ∘ j) p q := by
  refine propagate (fun p q => genericRelation f a (j p) (j q) = genericRelation f (a ∘ j) p q)
    g.denseRegularLocus (fun x y z m l r => ?_) (fun s => ?_) p q
  · rw [← (h.genericRelation_bounds f).split (j x) (j y) (j z) m, l, r,
        (g.genericRelation_bounds f).split x y z m]
  · obtain ⟨_, d⟩ := h.presentedByCharts f (j s)
    filter_upwards [
      ((tendsto_prismMap j s).prodMap_nhds (tendsto_prismMap j s)).eventually ((h.genericRelation_bounds f).germ d),
      (g.genericRelation_bounds f).germ (d.pull j)] with _ i k
    exact i.trans k.symm

lemma genericRelation_resolution (f : CrossingTransport D) (h : GenericEndpoints a)
    (m : Resolution (lhs a)) (n : Resolution (rhs a)) :
    genericRelation f a = resolutionRelation f m n :=
  genericRelation_presentedByCharts h ⟨m, n, rfl⟩

lemma genericFamily_reg {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (h : TermPlot x) :
    GenericFamily (fun p => (x p).allowCollisions) :=
  genericFamily (plot h.allowCollisions) fun p => (x p).disjointWeights

lemma genericRelation_para (f : CrossingTransport D) {s : P → WeightedTangle.Site M}
    {x y : ∀ p, ClosedTerm X True (s p)}
    {p q u v} (h : Parallel D x y p q u v) :
    relates (genericRelation f (fun p => endpointsOf (x p).allowCollisions (y p).allowCollisions) p
        q) u v := by
  obtain ⟨hx, hy, _⟩ := id h
  rw [genericRelation_resolution f (a := fun p => endpointsOf (x p).allowCollisions
        (y p).allowCollisions) ⟨genericFamily_reg hx, genericFamily_reg hy⟩
    (.null hx.allowCollisions (fun p => (x p).disjointWeights)) (.null hy.allowCollisions (fun p => (y p).disjointWeights))]
  exact cross_para _ _ _ h

lemma genericRelation_const (f : CrossingTransport D) {a : Endpoints X M}
    (h : GenericEndpoints (fun _ : P => a)) (p q : P) :
    genericRelation f (fun _ => a) p q = identityRelation C a :=
  (genericRelation_pull f (Topology.Prism.const P p) h h p q).symm.trans
    ((h.genericRelation_bounds f).self p)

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
variable {s : P → WeightedTangle.Site M}
variable {x y z : ∀ p, ClosedTerm X False (s p)}
variable (f : CrossingTransport D) (hx : GenericFamily x) (hy : GenericFamily y)
  (hz : GenericFamily z)
variable {p q r : P}

include hx hy in
lemma genericFamily_inverseChart : GenericEndpoints (endpointsFamily x y) := ⟨hx, hy⟩

abbrev genericTransport (f : CrossingTransport D) (x y : ∀ p, ClosedTerm X False (s p)) :=
  genericRelation f (endpointsFamily x y)

include hx hy in
lemma genericTransport_transportSystem :
    TransportSystem (endpointsFamily x y) (genericTransport f x y) :=
  ((genericFamily_inverseChart hx hy).genericRelation_bounds f).toTransportSystem

lemma locally_fixed_pair (u : LocalReparam r) :
    ∀ᶠ t in 𝓝 (r, r), u.map t.1 = t.1 ∧ u.map t.2 = t.2 :=
  ((continuous_fst.continuousAt (x := (r, r))).eventually u.fix).and
    ((continuous_snd.continuousAt (x := (r, r))).eventually u.fix)

include hx hy in
lemma genericTransport_resolution (u : LocalReparam r)
    (a : Resolution (fun p => x (u.map p))) (b : Resolution (fun p => y (u.map p))) :
    ∀ᶠ t in 𝓝 (r, r), genericTransport f x y (u.map t.1) (u.map t.2) =
      resolutionRelation f a b t.1 t.2 := by
  have d : LocallyPresented f (endpointsFamily x y) (resolutionRelation f a b) r :=
    ⟨endpointsFamily x y ∘ u.map, u.fix.mono (fun _ e => congrArg _ e.symm), a, b, rfl⟩
  filter_upwards [((genericFamily_inverseChart hx hy).genericRelation_bounds f).germ d,
      locally_fixed_pair u]
    with t g i
  rwa [i.1, i.2]

include hx in
lemma genericTransport_point :
    ∀ p q i j, relates (genericTransport f x x p q)
      (C.idArrow ((x p).valid i)) (C.idArrow ((x q).valid j)) := by
  refine propagate _ hx.dense ?_ ?_
  · intro p q r m g h i j
    rw [← (genericTransport_transportSystem f hx hx).split p q r ⟨m, m⟩]
    exact ⟨_, g i m, h m j⟩
  · intro r
    obtain ⟨u, ⟨a⟩⟩ := (hx.resolution r).exists
    filter_upwards [genericTransport_resolution f hx hx u a a, locally_fixed_pair u] with t g e
    rw [← e.1, ← e.2, g]
    exact fun _ _ => cross_point f a

lemma dense_triple_inter (hx : GenericFamily x) (hy : GenericFamily y)
    {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {t : P → WeightedTangle.Site N} {s : P → ∀ i, WeightedTangle.Site (L i)}
    {u : ∀ p, Term X False (s p) (t p)} (hu : GenericFamily u) :
    Dense (regularLocus x ∩ regularLocus y ∩ regularLocus u) :=
  Dense.inter_of_isOpen_right
    (hx.dense.inter_of_isOpen_left hy.dense hx.resolveAll) hu.dense hu.resolveAll

include hx hy hz in
lemma genericTransport_comp :
    ∀ p q, RespectsComposition (s p) (s q) (genericTransport f y z p q) (genericTransport f x y p q)
      (genericTransport f x z p q) := by
  refine propagate _ (dense_triple_inter hx hy hz) ?_ ?_
  · rintro p q r ⟨⟨i, j⟩, k⟩ g h
    rw [← (genericTransport_transportSystem f hy hz).split p q r ⟨j, k⟩,
      ← (genericTransport_transportSystem f hx hy).split p q r ⟨i, j⟩,
      ← (genericTransport_transportSystem f hx hz).split p q r ⟨i, k⟩]
    exact g.compose h ((genericTransport_transportSystem f hy hz).transportRelation ..)
      ((genericTransport_transportSystem f hx hy).transportRelation ..)
  · intro r
    obtain ⟨u, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ :=
      ((hx.resolution r).and ((hy.resolution r).and (hz.resolution r))).exists
    filter_upwards [genericTransport_resolution f hy hz u b c,
        genericTransport_resolution f hx hy u a b,
      genericTransport_resolution f hx hz u a c, locally_fixed_pair u] with t i j k e
    rw [← e.1, ← e.2, i, j, k]
    exact cross_respectsComposition f a b c _ _

variable {t : P → WeightedTangle.Site N} {A : ∀ p, Context X False (s p) (t p)}

lemma GenericFamily.into (g : GenericFamily A) (h : GenericFamily x) :
    GenericFamily (fillFamily A x) where
  plot := g.plot.fill h.plot
  transverseDoublePoints p := (g.transverseDoublePoints p).fill (h.transverseDoublePoints p)
  dense := (g.dense.inter_of_isOpen_left h.dense g.resolveAll).mono
    (fun _ m => regular_fill m.1 m.2)

include hx hy in
lemma genericTransport_acts (g : GenericFamily A) :
    ∀ p q i j, Acts W ((A p).valid i) ((A q).valid j)
      (genericTransport f x y p q) (genericTransport f (fillFamily A x) (fillFamily A y) p q) := by
  refine propagate _ (dense_triple_inter hx hy g) ?_ ?_
  · rintro p q r ⟨⟨u, v⟩, k⟩ h l i j
    rw [← (genericTransport_transportSystem f hx hy).split p q r ⟨u, v⟩,
      ← (genericTransport_transportSystem f (g.into hx) (g.into hy)).split p q r
        ⟨regular_fill k u, regular_fill k v⟩]
    exact Acts.compose (a := endpointsFamily x y p) (b := endpointsFamily x y q)
      (h i k) (l k j) ((genericTransport_transportSystem f hx hy).transportRelation ..)
  · intro r
    obtain ⟨u, ⟨a⟩, ⟨b⟩, ⟨c⟩⟩ :=
      ((hx.resolution r).and ((hy.resolution r).and (g.resolution r))).exists
    filter_upwards [genericTransport_resolution f hx hy u a b,
      genericTransport_resolution f (g.into hx) (g.into hy) u (c.into a) (c.into b),
      locally_fixed_pair u] with t i j e
    rw [← e.1, ← e.2, i, j]
    exact fun k l => cross_acts f a b c k l

namespace CompatibleReweighting
variable {f : CrossingTransport D} {f' : CrossingTransport D'} (J : CompatibleReweighting f f')

lemma imagePlot (h : Plot x) : Plot (J.imageOf x) := h.reweight J.action.termMap

lemma imageGenericFamily (h : GenericFamily x) : GenericFamily (J.imageOf x) where
  plot := J.imagePlot h.plot
  transverseDoublePoints p := (h.transverseDoublePoints p).recolor J.weightChange (J.mark_profile (x p))
  dense := h.dense.mono fun _ m => J.image_disjointWeights m

lemma genericTransport_mapsRelation (J : CompatibleReweighting f f') (hx : GenericFamily x)
    (hy : GenericFamily y) :
    ∀ p q, MapsRelation J.map.toInterpretationMap (s p) (s q)
      (genericTransport f x y p q) (genericTransport f' (J.imageOf x) (J.imageOf y) p q) := by
  have g := J.imageGenericFamily hx
  have h := J.imageGenericFamily hy
  refine propagate _ (genericFamily_inverseChart hx hy).denseRegularLocus ?_ ?_
  · intro p q r m k l
    rw [← (genericTransport_transportSystem f hx hy).split p q r m,
      ← (genericTransport_transportSystem f' g h).split p q r ⟨J.image_disjointWeights m.1, J.image_disjointWeights m.2⟩]
    exact MapsRelation.compose (b := endpointsFamily x y q) k l
      ((genericTransport_transportSystem f hx hy).transportRelation p q)
  · intro r
    obtain ⟨u, ⟨a⟩, ⟨b⟩⟩ := ((hx.resolution r).and (hy.resolution r)).exists
    filter_upwards [genericTransport_resolution f hx hy u a b,
      genericTransport_resolution f' g h u (J.imageResolution a) (J.imageResolution b),
      locally_fixed_pair u] with t i j e
    rw [← e.1, ← e.2, i, j]
    exact J.image_mapsRelation a b _ _

end CompatibleReweighting

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
