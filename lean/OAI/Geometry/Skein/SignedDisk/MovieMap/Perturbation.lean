import OAI.Geometry.Manifold.SupportedIsotopy
import OAI.Geometry.Skein.SignedDisk.MovieMap.Concatenation
import OAI.Geometry.Skein.SignedDisk.MovieMap.Juxtaposition
import OAI.Geometry.Skein.SignedDisk.MovieMap.NearbySheets

/-!
An ambient isotopy supported away from the boundary makes a tangle diagram regular.
-/

namespace OAI.Geometry.Skein.Projection.Fiber

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Classical
open Function Set Filter Manifold.PartialDiffeomorph
open Projection Manifold.SupportedIsotopy
noncomputable section

variable {L : FramedCurve} {U : Set ℝ} {a b : ℝ}
open GenericProjection

lemma regularFiber_pullback {L : FramedCurve} {f : Space → Space} (i : ∀ x : TransversePlane,
      f (a, x) = (a, x))
    (c : ∀ x : TransversePlane, DifferentiableAt ℝ f (a, x)) (v : RegularFiber L.curve a) :
    RegularFiber (L.pullback f).curve a := by
 have r (x : TransversePlane) (w : TransversePlane) :
     (L.pullback f).conormal (a, x) (0, w) = L.conormal (a, x) (0, w) := by
    let j : TransversePlane→Space := fun p => (a, p)
    have m : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ TransversePlane) x :=
       (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id x)
    have t : f ∘ j = j := funext i
    have q := (c x).hasFDerivAt.comp x (g := f) m
    rw [t] at q
    change L.conormal (f (a, x)) _ = _
    rw [i]
    exact congrArg _ (DFunLike.congr_fun (q.unique m) w)
 have r' (x : TransversePlane) : vx ((L.pullback f).conormal (a, x)) = vx (L.conormal (a, x)) :=
    congrArg₂ det (r x (1, 0)) (r x (0, 1))
 rcases v with ⟨A, p, f'⟩
 refine ⟨A, p, ⟨(?_ : (L.pullback f).curve.fiber a = L.curve.fiber a).trans f'.range_eq_fiber,
       f'.strictMono_y,
                 fun j => (congrArg signOption (r' (p j))).trans (f'.directions j)⟩⟩
 ext x : 1
 change f (a, x) ∈ L.support ↔ _
 rw [i]; rfl

end

end OAI.Geometry.Skein.Projection.Fiber

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

abbrev Tangle.criticalLevels (X : MovieMap.Tangle A B) := eventSet X.leaf (-1) 1

lemma Tangle.clear_off (X : MovieMap.Tangle A B) (h : u ∉ Ioo (-1) 1) :
    RegularFiber X.leaf.curve u := by
  rw [← show X.still.wall.slice _ = X.leaf from (X.still.collaredAt.bot _ le_rfl).leaf]
  rcases not_and_or.mp h with h|h
  · exact ⟨_, X.still.west.sorted (X.still.collaredAt.west _ (not_lt.mp h)) _⟩
  · exact ⟨_, X.still.east.sorted (X.still.collaredAt.east _ (not_lt.mp h)) _⟩

lemma Tangle.edge (h : u ∈ X.criticalLevels) : u ∈ Ioo (-1) 1 :=
  by_contra fun n => h.2 (X.clear_off n)

lemma Tangle.event (X : MovieMap.Tangle A B) :
    u ∈ X.criticalLevels ↔ ¬RegularFiber X.leaf.curve u :=
  ⟨And.right, fun n => ⟨Ioo_subset_Icc_self (by_contra fun h => n (X.clear_off h)), n⟩⟩

lemma Tangle.Sharp.finite (p : X.Sharp) : X.criticalLevels.Finite :=
  eventSet_finite p.readsWord.choose_spec.reads

lemma Tangle.criticalLevels_place (X : MovieMap.Tangle A B) (b : PlanarRescaling) :
    (X.place b).criticalLevels = X.criticalLevels := by
  ext u
  rw [Tangle.event, Tangle.event]
  exact not_congr (((region_place X b u).clear_iff).trans (by rw [Scale.one_at]))

lemma Tangle.event_fit (X : MovieMap.Tangle A B) (a : Subinterval) :
    u ∈ (X.fit a).criticalLevels ↔ a.read u ∈ X.criticalLevels := by
  rw [Tangle.event, Tangle.event]
  exact not_congr (region_fit ..).clear_iff

lemma Tangle.criticalLevels_fit (X : MovieMap.Tangle A B) (a : Subinterval) :
    (X.fit a).criticalLevels = a.atX '' X.criticalLevels := by
  ext u
  rw [Tangle.event_fit]
  exact ⟨fun h => ⟨_, h, a.at_read _⟩, by rintro ⟨v, h, rfl⟩; rwa [a.read_at]⟩

lemma Tangle.width_fit {a : Subinterval} (h : u ∈ (X.fit a).criticalLevels) :
    u ∈ Ioo a.lo a.hi := by
  rw [Tangle.criticalLevels_fit] at h
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨a.mono (Tangle.edge h).1, a.mono (Tangle.edge h).2⟩

variable {A' B' : OrientedBoundary} {U W : MovieMap.Tangle A' B'}

lemma Tangle.clear_copy (e : ∀ q, X.field (u, q) = U.field (u, q))
    (h : RegularFiber X.leaf.curve u) :
    RegularFiber U.leaf.curve u := by
  obtain ⟨D, p, m, g, d⟩ := h
  refine ⟨D, p, ?_, g, ?_⟩
  · rw [← m]; ext q
    change U.field (u, q) ≠ 0 ↔ X.field (u, q) ≠ 0
    rw [e]
  intro i; change signOption (vx (U.field _)) = _
  rw [← e]; exact d i

lemma Tangle.event_copy (e : ∀ q, X.field (u, q) = U.field (u, q)) :
    u ∈ X.criticalLevels ↔ u ∈ U.criticalLevels := by
  rw [Tangle.event, Tangle.event]
  exact not_congr ⟨Tangle.clear_copy e, Tangle.clear_copy (fun _ => (e _).symm)⟩

lemma Tangle.criticalLevels_stack {U : MovieMap.Tangle B C} (e : X.rightEnd = U.leftEnd)
    (a : AdjacentIntervals) :
    (X.stack U e a).criticalLevels = (X.fit a.left).criticalLevels ∪
      (U.fit a.right).criticalLevels := by
  ext u; rw [mem_union]
  rcases le_total u a.left.hi with f|f
  · rw [or_iff_left (fun h => (Tangle.width_fit h).1.not_ge (f.trans a.gap))]
    exact Tangle.event_copy ((tangle_mate X U e).left (f.trans a.gap))
  rw [or_iff_right (fun h => (Tangle.width_fit h).2.not_ge f)]
  exact Tangle.event_copy ((tangle_mate X U e).right f)

lemma Tangle.lower.still (d : X.lower U) : X.still.lower U.still :=
  fun p h q k => d ((productRegion_holds X.field p.1).mem.mp h)
    ((productRegion_holds U.field q.1).mem.mp k)

lemma Tangle.lower.side (d : X.lower U) :
    VerticalJuxtaposition.SeparatedUnion (X.pair U d).leaf X.leaf U.leaf :=
  ⟨d.apart.union, fun _ => d.apart.fst, fun _ => d.apart.snd,
    fun _ h => U.regularFamily.closed.isOpen_compl.mem_nhds (d.apart h),
    fun _ h => X.regularFamily.closed.isOpen_compl.mem_nhds (d.apart.symm h),
    fun _ _ _ h k => (d h k).ne⟩

lemma Tangle.Sharp.pair (p : X.Sharp) (q : U.Sharp) (d : X.lower U)
    (k : Disjoint X.criticalLevels U.criticalLevels) : (X.pair U d).Sharp := by
  intro u
  by_cases h : RegularFiber U.leaf.curve u
  · exact d.side.generic_of_left (p u) (regularFiber_params h)
  have m : u ∉ X.criticalLevels := fun g => Set.disjoint_left.mp k g (U.event.mpr h)
  rw [X.event, not_not] at m
  exact d.side.symm.generic_of_left (q u) (regularFiber_params m)

variable {m : MovieMap.Movie X Y} {n : MovieMap.Movie U W}

/-- Throughout each time-slice, entire first support lies strictly lower in y. -/
def SeparatedAtEachTime (m : MovieMap.Movie X Y) (n : MovieMap.Movie U W) : Prop :=
  ∀ ⦃t v⦄, (t, v) ∈ support m.field → ∀ ⦃w⦄, (t, w) ∈ support n.field → y₁ v < y₁ w

lemma Movie.lower.separatedAtEachTime (d : m.lower n) : SeparatedAtEachTime m n :=
  fun _ _ i _ j => d i j

lemma SeparatedAtEachTime.apart (d : SeparatedAtEachTime m n) : Apart m.field n.field :=
  fun _ i j => lt_irrefl _ (d i j)

lemma SeparatedAtEachTime.bot (d : SeparatedAtEachTime m n) : X.lower U :=
  fun _ i _ j => d ((m.collaredAt.bot _ le_rfl).mem.mpr i) ((n.collaredAt.bot _ le_rfl).mem.mpr j)

lemma SeparatedAtEachTime.top (d : SeparatedAtEachTime m n) : Y.lower W :=
  fun _ i _ j => d ((m.collaredAt.top _ le_rfl).mem.mpr i) ((n.collaredAt.top _ le_rfl).mem.mpr j)

lemma SeparatedAtEachTime.side (d : SeparatedAtEachTime m n) (x t) :
    Below y₀ (MovieMap.restrict (MovieMap.restrict (transpose m.field) x) t)
      (MovieMap.restrict (MovieMap.restrict (transpose n.field) x) t) :=
  fun p i q j => @d t (x, p) (support_transpose.mp (support_restrict (support_restrict i)))
                        (x, q) (support_transpose.mp (support_restrict (support_restrict j)))

def Movie.with (m : MovieMap.Movie X Y) (n : MovieMap.Movie U W) (d : SeparatedAtEachTime m n) :
    MovieMap.Movie (X.pair U d.bot) (Y.pair W d.top) :=
  ⟨m.field + n.field, m.movieFamily.add n.movieFamily (fun _ => d.apart),
    m.west.add n.west (d.apart.transpose.edge (-1)) (d.side (-1)),
    m.east.add n.east (d.apart.transpose.edge 1) (d.side 1),
    congrArg₂ (fun a b : ConormalField Space => a+b) m.bottom n.bottom,
    congrArg₂ (fun a b : ConormalField Space => a+b) m.top_eq n.top_eq⟩

lemma SeparatedAtEachTime.orderedUnion (d : SeparatedAtEachTime m n) (s : Box) :
    OrderedUnion m.wall n.wall (m.with n d).wall s := by
  have cov : area (m.with n d).wall s = area m.wall s ∪ area n.wall s := by
    ext p
    change ((p.1 ∈ times s ∧ p ∈ support (m.field+n.field)) ∧ p.2.1 ∈ width s) ↔ _
    rw [d.apart.union, mem_union, and_or_left, or_and_right]
    rfl
  refine ⟨⟨cov.symm ▸ subset_union_left, ?_⟩, ⟨cov.symm ▸ subset_union_right, ?_⟩, cov, ?_⟩
  · exact fun _ h => ⟨.id,by rw [LinearMap.det_id]; exact zero_lt_one,
                        DFunLike.congr_fun (d.apart.fst h.1.2)⟩
  · exact fun _ h => ⟨.id,by rw [LinearMap.det_id]; exact zero_lt_one,
                        DFunLike.congr_fun (d.apart.snd h.1.2)⟩
  rintro ⟨t, v⟩ ⟨u, w⟩ g h
  by_cases e : t = u
  · subst u; exact Or.inr (d g.1.2 h.1.2)
  exact Or.inl fun k => e (congrArg Prod.fst k)

lemma Tangle.lower.orderedSlices (d : X.lower U) :
    ∀ u ∈ Icc (-1) 1, OrderedSlices X.leaf U.leaf (X.pair U d).leaf u := by
  intro u
  have r := (d.still.separatedAtEachTime.orderedUnion full).orderedSlices (t := full.a) (u := u)
    (left_mem_Icc.mpr (by norm_num [full] : full.a ≤ full.b))
  rw [(X.still.collaredAt.bot _ le_rfl).leaf, (U.still.collaredAt.bot _ le_rfl).leaf,
      ((X.still.with U.still d.still.separatedAtEachTime).collaredAt.bot _ le_rfl).leaf] at r
  exact r

lemma Tangle.Sharp.pins (p : X.Sharp) :
    ∀ u ∈ Icc (-1) 1, GenericFiberAt (fun _ : ℝ × ℝ => X.leaf) (0, full.a) u := by
  have f := bottomPins (X.still.collaredAt.regularWithEnds p p).validDiagram
  rw [show framedSlices (fun _ : ℝ => X.still.wall) = (fun _ => X.leaf) from
    funext fun _ => (productRegion_holds X.field _).leaf] at f
  exact f

lemma Tangle.criticalLevels_pair (p : X.Sharp) (q : U.Sharp) (d : X.lower U) :
    (X.pair U d).criticalLevels = X.criticalLevels ∪ U.criticalLevels :=
  eventSet_union p.pins q.pins d.orderedSlices

lemma Tangle.Sharp.separate (p : X.Sharp) (q : U.Sharp) {d : X.lower U}
    (r : (X.pair U d).Sharp) : Disjoint X.criticalLevels U.criticalLevels :=
  eventSet_disjoint p.pins q.pins d.orderedSlices (fun u _ => r u)

abbrev shuffleOrder (X : MovieMap.Tangle A B) (U : MovieMap.Tangle A' B') :=
  interlace X.criticalLevels U.criticalLevels

variable {x' y' : Word A' B'} {v w : Word (both A A') (both B B')}

lemma ReadsWord.shuffle (p : ReadsWord X x) (q : ReadsWord U x') {d : X.lower U}
    (r : ReadsWord (X.pair U d) v) : Shuffle x x' v (shuffleOrder X U) :=
  MovieMap.shuffle p.sharp.pins q.sharp.pins r.sharp.pins d.orderedSlices p.reads q.reads r.reads

variable {D}

private lemma ycongr (H : Coherence D) (j : CubeHom D x y) (k : CubeHom D x' y')
    {l l' r r' : List Bool}
    {p : Shuffle x x' v l} {q : Shuffle y y' w r}
    {p' : Shuffle x x' v l'} {q' : Shuffle y y' w r'}
    (e : l = l') (f : r = r') :
    H.sideLayoutIso p q j k = H.sideLayoutIso p' q' j k := by
  subst l' r'; rfl

lemma RepresentsMap.pair (H : Coherence D) {j : CubeHom D x y} {k : CubeHom D x' y'}
    (p : RepresentsMap D m j) (q : RepresentsMap D n k) (d : SeparatedAtEachTime m n)
    (r : ReadsWord (X.pair U d.bot) v) (z : ReadsWord (Y.pair W d.top) w) :
    RepresentsMap D (m.with n d) (H.sideLayoutIso (p.bot.shuffle q.bot r) (p.top.shuffle q.top z) j k) := by
  obtain ⟨_, h⟩ := RepresentsMap.some D r z (m.with n d)
  rw [(d.orderedUnion full).respectsJuxtaposition H p.representsLocalMap q.representsLocalMap
      h.representsLocalMap] at h
  refine Eq.mp (congrArg (RepresentsMap D _) (ycongr H j k ?_ ?_)) h
  · unfold movieShuffle; rw [(m.collaredAt.bot _ le_rfl).leaf, (n.collaredAt.bot _ le_rfl).leaf]
  unfold movieShuffle; rw [(m.collaredAt.top _ le_rfl).leaf, (n.collaredAt.top _ le_rfl).leaf]

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

/-! Euler and non-closed tests for arbitrary takes. -/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

open NormalDisplacement (Ω HasProjection)
open OAI.Topology.AlexanderSpanier

abbrev Movie.degree (m : MovieMap.Movie X Y) := MovieMap.degree m.wall full A B

abbrev Movie.BoundaryDetermined (m : MovieMap.Movie X Y) := MovieMap.BoundaryDetermined m.wall full

abbrev Movie.degreeAndBoundary (m : MovieMap.Movie X Y) : ℤ × Prop :=
  (m.degree, m.BoundaryDetermined)

private lemma preserve {v w : ConormalField SpaceTime} {ε} (h : HasProjection v w ε)
    (k : HasProjection w v ε)
    (b : BoundaryDetermined (surfaceData v) full) : BoundaryDetermined (surfaceData w) full := by
  intro f g c d e p m
  have r := b _ _ (c.comp h.cont h.maps) (d.comp h.cont h.maps)
    (fun _ j => e (h.edge j)) (k.maps m)
  simpa only [Function.comp_apply, k.cancel h m] using r

lemma Movie.IsFamily.degreeAndBoundaryR {X Y : ℝ → MovieMap.Tangle A B}
    {m : ∀ i, MovieMap.Movie (X i) (Y i)}
    (h : Movie.IsFamily m) (u v : ℝ) : (m u).degreeAndBoundary = (m v).degreeAndBoundary := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun i => (m i).degreeAndBoundary) ?_
    u v
  intro S
  refine isOpen_iff_mem_nhds.mpr fun i t => ?_
  obtain ⟨ε, g⟩ := NormalDisplacement.hasProjection_near h.movieFamily i
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually g,
    (continuousAt_id.prodMk continuousAt_const).eventually g] with j f k
  change (m j).degreeAndBoundary ∈ S
  have e : χ (Ω (m i).field) = χ (Ω (m j).field) :=
    Complex.euler_equiv (homeomorphEquiv (f.equiv k))
  have d : (m i).degreeAndBoundary = (m j).degreeAndBoundary :=
    Prod.ext (congrArg (_ - ·) e) (propext ⟨preserve f k, preserve k f⟩)
  rwa [← d]

lemma Movie.IsFamily.degreeAndBoundary {X Y : J → MovieMap.Tangle A B}
    {m : ∀ i, MovieMap.Movie (X i) (Y i)}
    (h : Movie.IsFamily m) (u v : J) : (m u).degreeAndBoundary = (m v).degreeAndBoundary := by
  have g := (h.comp (mix_smooth u v)).degreeAndBoundaryR (-1) 1
  rwa [mix_left, mix_right] at g

lemma Deform.degreeAndBoundary {m n : MovieMap.Movie X Y} (p : Deform m n) :
    m.degreeAndBoundary = n.degreeAndBoundary := by
  induction p with
  | path h _ _ => exact h.degreeAndBoundaryR ..
  | trans _ _ f g => exact f.trans g

private lemma degreeAndBoundary_prepend_isotopy {C : J → MovieMap.Tangle A B} (h : Tangle.IsFamily C)
    (u v : J) (n : MovieMap.Movie (C v) Y) (a : AdjacentIntervals) :
    ((h.segmentIsotopy u v).toMovie.cat n a).degreeAndBoundary = n.degreeAndBoundary := by
  have e := (Movie.IsFamily.cat (h.plot_segmentIsotopy contDiff_id contDiff_const)
    n.plot_const a.plot_const).degreeAndBoundary u v
  simp only [id, h.segmentIsotopy_self] at e
  exact e.trans (Deform.unit_l n a).degreeAndBoundary

private lemma degreeAndBoundary_append_isotopy {C : J → MovieMap.Tangle A B} (h : Tangle.IsFamily C)
    (u v : J) (m : MovieMap.Movie X (C u)) (a : AdjacentIntervals) :
    (m.cat (h.segmentIsotopy u v).toMovie a).degreeAndBoundary = m.degreeAndBoundary := by
  have e := (Movie.IsFamily.cat m.plot_const (h.plot_segmentIsotopy contDiff_const contDiff_id)
    a.plot_const).degreeAndBoundary v u
  simp only [id, h.segmentIsotopy_self] at e
  exact e.trans (Deform.unit_r m a).degreeAndBoundary

lemma Isotopy.degreeAndBoundary_right (m : MovieMap.Isotopy X Y) (n : MovieMap.Movie Y Z)
    (a : AdjacentIntervals) :
    (m.toMovie.cat n a).degreeAndBoundary = n.degreeAndBoundary :=
  ((Deform.full m).cat_const_right n a).degreeAndBoundary.trans
    (degreeAndBoundary_prepend_isotopy m.steps (-1) 1 (n.retype m.finish.symm rfl) a)

lemma Isotopy.degreeAndBoundary_left (n : MovieMap.Isotopy Y Z) (m : MovieMap.Movie X Y)
    (a : AdjacentIntervals) :
    (m.cat n.toMovie a).degreeAndBoundary = m.degreeAndBoundary :=
  ((Deform.full n).cat_const_left m a).degreeAndBoundary.trans
    (degreeAndBoundary_append_isotopy n.steps (-1) 1 (m.retype rfl n.start.symm) a)

lemma Isotopy.degreeAndBoundary (m : MovieMap.Isotopy X Y) :
    m.toMovie.degreeAndBoundary = X.still.degreeAndBoundary :=
  (Deform.unit_l _ _).degreeAndBoundary.symm.trans (m.degreeAndBoundary_left _ .mid)

lemma Tangle.Sharp.degree_still (p : X.Sharp) : X.still.degree = 0 := by
  have h := sharp_id (X.still.collaredAt.regularWithEnds p p).validDiagram
    (fun t _ u _ => (productRegion_holds X.field t).leaf.symm ▸ p u)
    (p.readsWord.choose_spec.bottom _)
  exact h.quantumDegree_eq.symm

lemma Tangle.boundaryDetermined (X : MovieMap.Tangle A B) : X.still.BoundaryDetermined := by
  intro f g c d e p hp
  have maps : MapsTo (fun t => (t, p.2)) (Icc (-1) 1) (Ω X.still.field) :=
    fun _ h => ⟨⟨h, hp.1.2⟩, hp.2⟩
  have h := left_mem_Icc.mpr (show (-1 : ℝ) ≤ 1 by norm_num)
  have k := e ⟨maps h, fun u => left_notMem_Ioo u.1⟩
  have r : ContinuousOn (fun t : ℝ => (t, p.2)) (Icc (-1) 1) :=
    continuousOn_id.prodMk continuousOn_const
  exact (isPreconnected_Icc.constant (c.comp r maps) hp.1.1 h).trans
    (k.trans (isPreconnected_Icc.constant (d.comp r maps) h hp.1.1))

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

noncomputable section

set_option maxRecDepth 2000
set_option maxHeartbeats 800000

open Function
open Projection
open Lee.Diagram (OrientedBoundary)
open Set Filter
open scoped Classical _root_.Topology ContDiff

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Lee Lee.Diagram
open OAI.Topology.AlexanderSpanier (χ b0)
open SignedDisk TangleMovie TangleMovie.RegularEnds
open ResolutionCube
variable {F : Sectors} (D : WordModel F)
variable {s : Box}  {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {X Y Z : MovieMap.Tangle A B}

/-- Uniformly compactly supported ambient diffeo path rel collars. -/
structure AmbientIsotopy where
  deformation : ℝ → Space → Space
  ambientMotion : DiffeomorphismFamily deformation
  pause : Still deformation
  start : deformation (-1) = id
  rel : ∃ d : ℝ, d < 1 ∧ ∀ t v, d < |v.1| → deformation t v = v
  compact : ∃ K : Set Space, IsCompact K ∧ ∀ t v, v ∉ K → deformation t v = v

namespace AmbientIsotopy

variable (g : AmbientIsotopy) (X : MovieMap.Tangle A B)

def within (U : Set Space) := ∀ t v, v ∉ U → g.deformation t v = v

lemma support_iff {p : Space} :
    p ∈ support (MovieMap.pullback (g.deformation t) X.field) ↔ g.deformation t p ∈
      support X.field :=
  ⟨fun h => follow_support rfl h, fun h =>
    surj_ne ((X.regularFamily.rank h).comp ((g.ambientMotion.invertible t).surjective_fderiv _))⟩

lemma collars :
    ∃ d : ℝ, d < 1 ∧
    (∀ t x, x < -d → IsProductAt (MovieMap.pullback (g.deformation t) X.field) x X.leftEnd) ∧
     ∀ t x, d < x → IsProductAt (MovieMap.pullback (g.deformation t) X.field) x X.rightEnd := by
  obtain ⟨c, l, r⟩ := g.rel
  obtain ⟨d, k, p, q⟩ := X.tangleFamily.productEnds
  have w (t : ℝ) (v : Space) (h : c < |v.1|) : MovieMap.pullback (g.deformation t) X.field v = X.field v := by
    have e : g.deformation t =ᶠ[𝓝 v] id :=
      (continuousAt_fst.abs.eventually (lt_mem_nhds h)).mono fun _ => r _ _
    unfold MovieMap.pullback
    rw [r _ _ h, e.fderiv_eq, fderiv_id]
    rfl
  refine ⟨max c d, max_lt l k, fun t x h y => ?_, fun t x h y => ?_⟩
  · have e := max_lt_iff.mp (lt_neg.mp h)
    rw [w t (x, y) (e.1.trans_le (neg_le_abs x))]
    exact p 0 _ (lt_neg.mp e.2) y
  · have e := max_lt_iff.mp h
    rw [w t (x, y) (e.1.trans_le (le_abs_self x))]
    exact q 0 _ e.2 y

lemma ends_w (t : ℝ) :
    MovieMap.restrict (MovieMap.pullback (g.deformation t) X.field) (-1) = X.leftEnd := by
  obtain ⟨_, h, p, _⟩ := g.collars X
  exact (p t _ (neg_lt_neg h)).eq

lemma ends_e (t : ℝ) :
    MovieMap.restrict (MovieMap.pullback (g.deformation t) X.field) 1 = X.rightEnd := by
  obtain ⟨_, h, _, q⟩ := g.collars X
  exact (q t _ h).eq

lemma tangleFamily : TangleFamily (fun t => MovieMap.pullback (g.deformation t) X.field) := by
  refine ⟨⟨X.tangleFamily.regularFamily.submersion g.deformation
        (fun t => fderiv ℝ (g.deformation t))
    g.ambientMotion.smooth (fun t _ => ((g.ambientMotion.invertible t).smooth.differentiable (by simp) _).hasFDerivAt)
    (fun t => (g.ambientMotion.invertible t).surjective_fderiv) (fun _ _ => rfl), ?_⟩, ?_⟩
  · obtain ⟨S, k, m⟩ := X.tangleFamily.uniformlyBounded
    obtain ⟨K, l, r⟩ := g.compact
    refine ⟨_, k.union (l.image continuous_snd), ?_⟩
    intro t p h
    by_cases e : p ∈ K
    · exact .inr ⟨p, e, rfl⟩
    rw [support_iff, r _ _ e] at h
    exact .inl (m 0 h)
  · obtain ⟨d, k, p, q⟩ := g.collars X
    refine ⟨d, k, fun t x h => ?_, fun t x h => ?_⟩
    · rw [ends_w]; exact p _ _ h
    · rw [ends_e]; exact q _ _ h

def tangle (t : ℝ) : MovieMap.Tangle A B :=
  ⟨_, (g.tangleFamily X).point t,
    (g.ends_w X t).symm ▸ X.west,
    (g.ends_e X t).symm ▸ X.east⟩

lemma leaf (t : ℝ) :
    (g.tangle X t).leaf = X.leaf.pullback (g.deformation t) :=
  congrArg₂ FramedCurve.mk (Set.ext fun _ => support_iff ..) rfl

lemma field_pullback (t : ℝ) :
    (g.tangle X t).field = MovieMap.pullback (g.deformation t) X.field := rfl

def isotopy : MovieMap.Isotopy X (g.tangle X 1) :=
  Isotopy.trace (p := g.tangle X) (g.tangleFamily X)
    (fun b => (g.pause b).mono fun _ h => Tangle.ext (by rw [field_pullback, field_pullback, h]))
    (Tangle.ext (by rw [field_pullback, start]; funext p; rw [MovieMap.pullback, fderiv_id]; rfl))
    rfl

lemma step (t : ℝ) : (g.isotopy X).step t = g.tangle X t :=
  Isotopy.step_trace ..

end AmbientIsotopy

namespace ColorExtension

open Projection.GenericProjection
local notation "Ψ" s:max => (Prod.fst ⁻¹' s : Set Space)
variable {L : FramedCurve} {U : Set Space}

lemma colorExtension_window (o : IsOpen U) (vU : L.support ⊆ U)
    (r : IsCompact (L.support ∩ (Prod.fst ⁻¹' Icc a b))) (t : ∀ x, FramedLocus.RegularAt
      (fun _ : ℝ => framedSurface L) 0 x) :
   ∃ (Θ : Type) (_ : NormedAddCommGroup Θ) (_ : NormedSpace ℝ Θ) (_ : FiniteDimensional ℝ Θ),
   ∃ f : Θ → Space → Space, ContDiff ℝ ∞ (uncurry f) ∧ (f 0 = id) ∧
       (∀ᶠ t in 𝓝 (0 : Θ), SmoothInvertible (f t)) ∧
       (∃ K : Set Space, IsCompact K ∧ ∀ t x, x ∉ (Ψ (Ioo a b) ∩ U) ∩ K → f t x = x) ∧
       LowerDimensional {t | ∃ x ∈ (Ioo a b), ¬(L.pullback (f t)).GenericAt x} := by
 let D : Set (ℝ × Space) := univ ×ˢ (Ψ (Ioo a b) ∩ U)
 obtain ⟨g, i, w, p, H, _⟩ := cutoff ((isCompact_singleton (x := (0 : ℝ))).prod r)
    (show IsOpen D from isOpen_univ.prod ((isOpen_Ioo.preimage continuous_fst).inter o))
 obtain ⟨Θ, _, _, _, q, c⟩ :=
   GenericProjection.InterpolatesPolynomials.exists_polynomial_family Space Space 23
 let B : SliceEmbedding Space ℝ :=
   ⟨id, fun _ => id, fun _ x => g (0, x), fun _ => L.support, fun _ => L.conormal⟩
 have sle : B.SmoothEmbedding :=
   ⟨contDiff_id, contDiff_snd, i.comp (f := fun z : ℝ×Space => (0, z.2))
      (contDiff_const.prodMk contDiff_snd), fun _ => injective_id,
      fun j p=>show Injective (fderiv ℝ id p) by rw [fderiv_id];exact injective_id⟩
 have m := (sle.incidenceBounds c).nongeneric_small (by simp)
 refine ⟨Θ, _, _, inferInstance, perturb q g 0, (smooth_perturb c i).comp
     ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd), perturb_zero ..,
     (eventually_invertible_perturb (isCompact_singleton (x := 0)) c i H).mono fun _ n => n _ rfl,
     ⟨Prod.snd '' (closure (_root_.Function.support g)), H.image continuous_snd, ?_⟩, m.mono ?_⟩
 · intro t x d
   exact perturb_eq_self q (by_contra (fun b => d ⟨(p (_root_.Function.mem_support.mpr b)).2,
           mem_image_of_mem _ (subset_closure (_root_.Function.mem_support.mpr b))⟩)) t
 rintro θ ⟨x, n, v⟩
 refine ⟨x, ?_, v⟩
 intro y z
 change perturb q g 0 θ (x, y) ∈ L.support at z
 refine ⟨fun b => by
     have o := perturb_eq_self q b θ
     change perturb q g 0 θ (x, y) = (x, y) at o
     rw [o] at z
     exact (w (show (0, x, y) ∈ _ from ⟨⟨rfl, z, Ioo_subset_Icc_self n⟩, trivial, n, vU z⟩)) b, ?_⟩
 exact FramedLocus.opens B ((t _).pull (r := fun _ : ℝ => 0) (p := x)
     (Eventually.of_forall fun _ => contDiffAt_const)) z

end ColorExtension

lemma Tangle.slab (X : MovieMap.Tangle A B) (a b : ℝ) :
    IsCompact (support X.field ∩ Prod.fst ⁻¹' Icc a b) := by
  obtain ⟨S, k, m⟩ := X.tangleFamily.uniformlyBounded
  exact ((isCompact_Icc (a := a) (b := b)).prod k).of_isClosed_subset
    (X.regularFamily.closed.inter (isClosed_Icc.preimage continuous_fst))
    (fun _ h => ⟨h.2, m 0 h.1⟩)

lemma IsProductAt.clear {v : ConormalField TransversePlane} (h : IsProductAt X.field u v)
    (r : HasBoundary v C) : RegularFiber X.leaf.curve u :=
  ⟨C, (show HasBoundary (MovieMap.restrict X.field u) C from h.eq.symm ▸ r).cutSorted
      (h.transverseSlice X.regularFamily)⟩

lemma Tangle.clear_ends (X : MovieMap.Tangle A B) :
    ∃ d : ℝ, d < 1 ∧ ∀ u, u ∉ Ioo (-d) d → RegularFiber X.leaf.curve u := by
  obtain ⟨e, l, p, q⟩ := X.tangleFamily.productEnds
  obtain ⟨d, h, k⟩ := exists_between l
  refine ⟨d, k, fun u n => ?_⟩
  rcases not_and_or.mp n with n|n
  · exact (p 0 _ ((not_lt.mp n).trans_lt (neg_lt_neg h))).clear X.west
  · exact (q 0 _ (h.trans_le (not_lt.mp n))).clear X.east

theorem Tangle.ambientIsotopy (X : MovieMap.Tangle A B) {U : Set Space} (o : IsOpen U)
    (m : support X.field ⊆ U) :
    ∃ g : AmbientIsotopy, g.within U ∧ (g.tangle X 1).Sharp := by
  obtain ⟨d, l, k⟩ := X.clear_ends
  obtain ⟨Θ, _, _, _, f, c, z, v, ⟨K, b, r⟩, tiny⟩ :=
    ColorExtension.colorExtension_window (L := X.leaf) o m (X.slab (-d) d) (X.tangleFamily.regularFamily 0)
  let β (x : Θ) (t : ℝ) := weight t • x
  have p : ∀ᶠ x in 𝓝 (0 : Θ), DiffeomorphismFamily (f ∘ β x) := by
    have i : ∀ᶠ x in 𝓝 (0 : Θ), ∀ t ∈ Icc (0 : ℝ) 1, SmoothInvertible (f (t • x)) :=
      UpperCompactAt.near_uniform isCompact_Icc fun t _ => by
        have e : ContinuousAt (fun z : Θ × ℝ => z.2 • z.1) (0, t) :=
          continuousAt_snd.smul continuousAt_fst
        exact e.eventually
          (show ∀ᶠ x in 𝓝 (t • (0 : Θ)), SmoothInvertible (f x) by rw [smul_zero]; exact v)
    exact i.mono fun x w =>
      ⟨fun t => w _ (weight_mem t),
       c.comp (((weight_smooth.comp contDiff_fst).smul contDiff_const).prodMk contDiff_snd)⟩
  obtain ⟨x, n, q⟩ := ((mem_closure_iff_frequently.mp (tiny.dense (0 : Θ))).and_eventually p).exists
  let g : AmbientIsotopy := {
    deformation := f ∘ β x
    ambientMotion := q
    pause := fun i => (weight_ends i).mono fun _ h => by
      simp only [comp_apply, β, h, orderedSlices_here (weight_ends i)]
    start := by
      have h : weight (-1) = 0 := orderedSlices_here (weight_ends false)
      simp [β, h, z]
    rel := ⟨d, l, fun _ _ h =>
      r _ _ fun he => h.not_gt (abs_lt.mpr he.1.1)⟩
    compact := ⟨K, b, fun _ _ h => r _ _ fun he => h he.2⟩
  }
  refine ⟨g, fun _ _ h => r _ _ fun he => h he.1.2, fun u => ?_⟩
  rw [AmbientIsotopy.leaf]
  by_cases e : u ∈ Ioo (-d) d
  · have h : weight 1 = 1 := orderedSlices_here (weight_ends true)
    rw [show g.deformation 1 = f x by simp [g, β, h]]
    exact by_contra fun a => n ⟨u, e, a⟩
  · have w : RegularFiber (X.leaf.pullback (g.deformation 1)).curve u :=
      Fiber.regularFiber_pullback (fun _ => r _ _ fun he => e he.1.1)
        (fun _ => (q.invertible 1).smooth.differentiable (by simp) _) (k u e)
    exact FramedCurve.generic_of_regular _ _ (regularFiber_params w).1 (regularFiber_params w).2

/-- Feet fixed through motion. -/
def FixesBoundary (a : MovieMap.Isotopy X Y) :=
  ∀ t, (a.step t).leftEnd = X.leftEnd ∧ (a.step t).rightEnd = X.rightEnd

lemma AmbientIsotopy.fixesBoundary (g : AmbientIsotopy) (X : MovieMap.Tangle A B) :
    FixesBoundary (g.isotopy X) := by
  intro t
  rw [g.step]; exact ⟨g.ends_w .., g.ends_e ..⟩

theorem Tangle.sharpen_within (X : MovieMap.Tangle A B) {U : Set Space} (o : IsOpen U)
    (m : support X.field ⊆ U) :
    ∃ Y : MovieMap.Tangle A B, Y.Sharp ∧ ∃ a : MovieMap.Isotopy X Y, FixesBoundary a ∧ ∀ t,
      support (a.step t).field ⊆ U := by
  obtain ⟨g, r, k⟩ := X.ambientIsotopy o m
  refine ⟨_, k, g.isotopy X, g.fixesBoundary X, fun t => ?_⟩
  rw [g.step, g.field_pullback]
  exact fun v h => by_contra fun n => n ((r t v n) ▸ m ((g.support_iff X).mp h))

theorem Tangle.sharpen (X : MovieMap.Tangle A B) :
    ∃ Y : MovieMap.Tangle A B, Y.Sharp ∧ ∃ a : MovieMap.Isotopy X Y, FixesBoundary a := by
  obtain ⟨Y, p, a, h, _⟩ := X.sharpen_within isOpen_univ (subset_univ _)
  exact ⟨Y, p, a, h⟩

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
