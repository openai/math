import OAI.Geometry.Skein.SignedDisk.MovieMap.Shuffle

/-!
Subdivision and the distinguished matrix entry give the signed map of two movies placed side by
side.
-/

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor

lemma map_mul_h {S T : Morita.BundledCategory} (F : S ⥤₀ T) {i j k} (a : S.cohomology j k)
    (b : S.cohomology i j) :
    mapCohomology F (a ⋄ b) = mapCohomology F a ⋄ mapCohomology F b := by
  have := (Morita.toQuasiFunctor F).mapCohomology_mul a b
  rw [Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology] at this; exact this

lemma map_one_h {S T : Morita.BundledCategory} (F : S ⥤₀ T) (i) :
    mapCohomology F (S.one i) = T.one (F.obj i) := by
  have := (Morita.toQuasiFunctor F).mapCohomology_one i
  rw [Morita.toQuasiFunctor_cohomology] at this; exact this

variable {S T U : Morita.BundledCategory} (F : S.tensorProduct T ⥤₀ U) {i j k : S} {I J K : T}

def HomogeneousInDegreeZero {X : Cochain} (x : Morita.Cohomology X) : Prop :=
  ∃ q, Morita.Homogeneous ⟨0, q⟩ x

lemma h₂_gr {f : S.cohomology i j} {g : T.cohomology I J} {p q}
    (a : Morita.Homogeneous p f) (b : Morita.Homogeneous q g) : Morita.Homogeneous (p+q)
      (mapCohomology₂ F f g) :=
  (mapCohomology (x := (i, I)) (y := (j, J)) F).map_degree (a.crossProduct b)

lemma h₂_one (i j) : mapCohomology₂ F (S.one i) (T.one j) = U.one (F.obj (i, j)) := by
  unfold mapCohomology₂
  rw [← map_one_h]
  congr 1

private lemma homogeneousInDegreeZero_rep {X Y : Cochain} (x : Morita.Cohomology X)
    (y : Morita.Cohomology Y)
    (e : HomogeneousInDegreeZero x ∨ HomogeneousInDegreeZero y) :
    ∃ (a : X) (b : Y) (c : X.d a = 0) (d : Y.d b = 0),
      X.cl a c = x ∧ Y.cl b d = y ∧
      ((∃ q, a ∈ X.G ⟨0, q⟩) ∨ ∃ q, b ∈ Y.G ⟨0, q⟩) := by
  rcases e with ⟨_,h⟩|⟨_,h⟩
  · obtain ⟨_, _, rfl⟩ := Y.surj y
    exact ⟨_, _, _, _, h.representative.class_eq, rfl, Or.inl ⟨_, h.representative.degree⟩⟩
  · obtain ⟨_, _, rfl⟩ := X.surj x
    exact ⟨_, _, _, _, rfl, h.representative.class_eq, Or.inr ⟨_, h.representative.degree⟩⟩

private lemma pair_homogeneousInDegreeZero {X Y W Z P Q : Cochain} (p : Pairing X W P)
    (q : Pairing Y Z Q)
    (x : X) (y : Y) (w : W) (z : Z)
    (e : (∃ k, y ∈ Y.G ⟨0, k⟩) ∨ ∃ k, w ∈ W.G ⟨0, k⟩) :
    (Tensor.pair p q).e ((product X Y).e x y) ((product W Z).e w z) =
      (product P Q).e (p.e x w) (q.e y z) := by
  rcases e with ⟨_,g⟩|⟨_,g⟩

  · induction w using W.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ g h]; simp [koszulSign]
  · induction y using Y.cx.toGrading.induction with
    | A => simp [*]
    | H _ _ h => rw [Tensor.pair_eq _ _ h g]; simp [koszulSign]

lemma h₂_mul (x : S.cohomology j k) (y : T.cohomology J K) (w : S.cohomology i j)
    (z : T.cohomology I J)
    (e : HomogeneousInDegreeZero y ∨ HomogeneousInDegreeZero w) :
    mapCohomology₂ F (x ⋄ w) (y ⋄ z) = mapCohomology₂ F x y ⋄ mapCohomology₂ F w z := by
  unfold mapCohomology₂
  erw [← map_mul_h F (i := (i, I)) (j := (j, J)) (k := (k, K))]
  congr 1
  obtain ⟨_, _, _, _, rfl, rfl, g⟩ := homogeneousInDegreeZero_rep y w e
  obtain ⟨_, _, rfl⟩ := (S.homComplex ..).surj x
  obtain ⟨_, _, rfl⟩ := (T.homComplex ..).surj z
  unfold Morita.IndexedCategory.mul Morita.crossProduct
  simp only [Pairing.H_cl]
  exact Cochain.cl_congr _ (pair_homogeneousInDegreeZero (S.underlying.compPair ..)
      (T.underlying.compPair ..) _ _ _ _ g).symm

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
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

def OrderedPoints (p q : SpaceTime) : Prop :=
  (p.1, p.2.1) ≠ (q.1, q.2.1) ∨ p.2.2.1 < q.2.2.1

lemma ordered_open : IsOpen {w : SpaceTime × SpaceTime | OrderedPoints w.1 w.2} :=
  ((isClosed_eq (continuous_fst.fst.prodMk continuous_fst.snd.fst)
    (continuous_snd.fst.prodMk continuous_snd.snd.fst)).isOpen_compl).union
      (isOpen_lt continuous_fst.snd.snd.fst continuous_snd.snd.snd.fst)

structure OrderedUnion (W Z U : FramedSurface) (s : Box) : Prop where
  lo : Included W U s
  hi : Included Z U s
  cover : area U s = area W s ∪ area Z s
  order : ∀ {p q}, p ∈ area W s → q ∈ area Z s → OrderedPoints p q

variable {U : FramedSurface} {D} {A' B' L R : OrientedBoundary} {x' y' : Word A' B'}
  {v w : Word L R}
  {j : CubeHom D x y} {j' : CubeHom D x' y'} {k : CubeHom D v w}

namespace OrderedUnion

lemma part (h : OrderedUnion W Z U s) {s'} (i : Inside s' s) :
    OrderedUnion W Z U s' := by
  refine ⟨h.lo.part i, h.hi.part i, ?_, ?_⟩
  · rw [i.area, i.area, i.area, h.cover, union_inter_distrib_right]
  rw [i.area, i.area]
  exact fun {_ _} p q => h.order p.1 q.1

lemma apart (h : OrderedUnion W Z U s) : Disjoint (area W s) (area Z s) :=
  Set.disjoint_left.mpr fun _ p q => (h.order p q).elim (· rfl) (lt_irrefl _)

lemma orderedSlices (h : OrderedUnion W Z U s) (time : t ∈ times s) (loc : u ∈ width s) :
    OrderedSlices (W.slice t) (Z.slice t) (U.slice t) u := by
  have f := h.lo.meets time loc
  have g := h.hi.meets time loc
  refine ⟨f, g, Subset.antisymm ?_ (union_subset f.sub g.sub), ?_⟩
  · intro p m
    rcases h.cover.subset (show (t,u,p) ∈ area U s from ⟨⟨time,m⟩,loc⟩) with v|v
    · exact Or.inl v.1.2
    · exact Or.inr v.1.2
  · intro p q a b
    exact (h.order (p := (t, u, p)) (q := (t, u, q)) ⟨⟨time, a⟩, loc⟩ ⟨⟨time, b⟩, loc⟩).resolve_left
      (not_not_intro rfl)

lemma stable (h : OrderedUnion W Z U s) (p : ValidDiagram W s) (q : ValidDiagram Z s) :
    ∃ ε > (0 : ℝ), ∀ {f}, RelativeIsotopy s f → Subdivision.SmallIsotopy f ε →
      OrderedUnion (W.pullback (f 1)) (Z.pullback (f 1)) (U.pullback (f 1)) s := by
  obtain ⟨ε, c, m⟩ := ((compact p).prod (compact q)).exists_thickening_subset_open
    ordered_open (fun _ a => h.order a.1 a.2)
  refine ⟨ε, c, fun {f} i d => ⟨h.lo.etched i, h.hi.etched i, ?_, ?_⟩⟩
  · rw [i.area, i.area, i.area, h.cover]; rfl

  rw [i.area, i.area]
  intro x y a b
  refine @m (x, y) (Metric.mem_thickening_iff.mpr ⟨(f 1 x, f 1 y), ⟨a, b⟩, ?_⟩)
  rw [dist_comm, Prod.dist_eq]
  exact max_lt (d ..) (d ..)

end OrderedUnion

abbrev movieShuffle (W Z : FramedSurface) (t l r : ℝ) :=
  eventShuffle (W.slice t) (Z.slice t) l r

lemma bottomPins (p : ValidDiagram W s) :
    ∀ u ∈ width s, GenericFiberAt (framedSlices (fun _ : ℝ => W)) (0, s.a) u :=
  fun _ i => (p.regularFamily.regularAt _ (left_mem_Icc.mpr p.regularFamily.time_lt.le) _
      i).localGraphs (p.regularFamily.bottom _ i)

lemma topPins (p : ValidDiagram W s) :
    ∀ u ∈ width s, GenericFiberAt (framedSlices (fun _ : ℝ => W)) (0, s.b) u :=
  fun _ i => (p.regularFamily.regularAt _ (right_mem_Icc.mpr p.regularFamily.time_lt.le) _
      i).localGraphs (p.regularFamily.top _ i)

lemma OrderedUnion.bottom (h : OrderedUnion W Z U s) (p : RepresentsLocalMap D W s j)
    (q : RepresentsLocalMap D Z s j') (g : RepresentsLocalMap D U s k) :
    Shuffle x x' v (movieShuffle W Z s.a s.l s.r) :=
  shuffle (U := framedSlices (fun _ : ℝ => W)) (V := framedSlices (fun _ : ℝ => Z))
    (bottomPins p.picture) (bottomPins q.picture) (bottomPins g.picture)
    (fun _ i => h.orderedSlices (left_mem_Icc.mpr p.shape.time_lt.le) i)
    p.shape.south q.shape.south g.shape.south

lemma OrderedUnion.top (h : OrderedUnion W Z U s) (p : RepresentsLocalMap D W s j)
    (q : RepresentsLocalMap D Z s j') (g : RepresentsLocalMap D U s k) :
    Shuffle y y' w (movieShuffle W Z s.b s.l s.r) :=
  shuffle (U := framedSlices (fun _ : ℝ => W)) (V := framedSlices (fun _ : ℝ => Z))
    (topPins p.picture) (topPins q.picture) (topPins g.picture)
    (fun _ i => h.orderedSlices (right_mem_Icc.mpr p.shape.time_lt.le) i)
    p.shape.north q.shape.north g.shape.north

abbrev criticalSlices (W : FramedSurface) (s : Box) (t : ℝ) := {v : Space | (t,v) ∈ area W s}

lemma shot_iff (time : t ∈ times s) (u v) :
    (u, v) ∈ criticalSlices W s t ↔ u ∈ width s ∧ (u, v) ∈ (W.slice t).support :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨time, h.2⟩, h.1⟩⟩

lemma RepresentsLocalMap.singularLevels_bottom (p : RepresentsLocalMap D W s j) :
    singularLevels (criticalSlices W s s.a) = eventSet (W.slice s.a) s.l s.r :=
  singularLevels_eq (X := framedSlices (fun _ : ℝ => W)) (p := (0, s.a)) p.shape.south
    (bottomPins p.picture)
    (shot_iff (left_mem_Icc.mpr p.shape.time_lt.le))

lemma RepresentsLocalMap.singularLevels_top (p : RepresentsLocalMap D W s j) :
    singularLevels (criticalSlices W s s.b) = eventSet (W.slice s.b) s.l s.r :=
  singularLevels_eq (X := framedSlices (fun _ : ℝ => W)) (p := (0, s.b)) p.shape.north
    (topPins p.picture)
    (shot_iff (right_mem_Icc.mpr p.shape.time_lt.le))

variable {f : ℝ → SpaceTime → SpaceTime}

lemma RelativeIsotopy.shot (i : RelativeIsotopy s f) (n : t ∉ Ioo s.a s.b) (W : FramedSurface) :
    criticalSlices (W.pullback (f 1)) s t = criticalSlices W s t := by
  apply Set.ext
  intro v
  have e : f 1 (t, v) = (t, v) :=
    (GenericProjection.SupportedIsotopy.fixes_outside i 1 (t, v) (fun h => n h.1)).1
  change (t, v) ∈ MovieMap.area _ _ ↔ _
  rw [i.area, mem_preimage, e]; rfl

lemma RelativeIsotopy.source_shuffle_eq (i : RelativeIsotopy s f) (p : RepresentsLocalMap D W s j)
    (q : RepresentsLocalMap D Z s j') :
    movieShuffle (W.pullback (f 1)) (Z.pullback (f 1)) s.a s.l s.r =
      movieShuffle W Z s.a s.l s.r := by
  unfold movieShuffle eventShuffle
  rw [← (p.etched i).singularLevels_bottom, ← (q.etched i).singularLevels_bottom,
    i.shot left_notMem_Ioo, i.shot left_notMem_Ioo, p.singularLevels_bottom, q.singularLevels_bottom]

lemma RelativeIsotopy.target_shuffle_eq (i : RelativeIsotopy s f) (p : RepresentsLocalMap D W s j)
    (q : RepresentsLocalMap D Z s j') :
    movieShuffle (W.pullback (f 1)) (Z.pullback (f 1)) s.b s.l s.r =
      movieShuffle W Z s.b s.l s.r := by
  unfold movieShuffle eventShuffle
  rw [← (p.etched i).singularLevels_top, ← (q.etched i).singularLevels_top,
    i.shot right_notMem_Ioo, i.shot right_notMem_Ioo, p.singularLevels_top, q.singularLevels_top]

end

end OAI.Geometry.Skein.SignedDisk.MovieMap

namespace OAI.Geometry.Skein.SignedDisk.MovieMap

open scoped OAI.CategoryTheory.BigradedDG.Morita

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
variable {s : Box} {W Z : FramedSurface} {a b l r t u : ℝ}
variable {A B C : OrientedBoundary} {x y z : Word A B}

variable {D} {A' B' L R : OrientedBoundary} {x' y' : Word A' B'} {v w : Word L R}

section Y

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor

lemma ylay_gr (Y : ShuffleIso D) {j : CubeHom D x y} {j' : CubeHom D x' y'}
    {n o} (i : Shuffle x x' v n) (k : Shuffle y y' w o)
    {q r} (f : Morita.Homogeneous ⟨0, q⟩ j) (g : Morita.Homogeneous ⟨0, r⟩ j') :
      Morita.Homogeneous ⟨0, q+r⟩ (Y.sideLayoutIso i k j j') := by
  have h := (Y.iso k).degree.mul
    ((h₂_gr (i.merge.side F.formal.toSector) f g).mul (Y.iso i).inv_degree)
  rw [add_zero, zero_add] at h
  exact h

lemma ylay_mul (Y : ShuffleIso D) {z' : Word A' B'} {v' : Word L R}
    {m n o} (i : Shuffle x x' v m) (j : Shuffle y y' w n) (k : Shuffle z z' v' o)
    (a : CubeHom D y z) (b : CubeHom D y' z') (c : CubeHom D x y) (d : CubeHom D x' y')
    (e : HomogeneousInDegreeZero b ∨ HomogeneousInDegreeZero c) :
    Y.sideLayoutIso i k (a ⋄ c) (b ⋄ d) = Y.sideLayoutIso j k a b ⋄ Y.sideLayoutIso i j c d := by
  unfold ShuffleIso.sideLayoutIso
  rw [h₂_mul _ _ _ _ _ e]

  simp only [Morita.cohomComp_assoc]
  rw [← Morita.cohomComp_assoc (Y.iso j).inv, (Y.iso j).inverse_laws.2, Morita.id_cohomComp]

end Y

variable (Y : Coherence D)
  {j : CubeHom D x y} {j' : CubeHom D x' y'} {k : CubeHom D v w} {U : FramedSurface}

private def RespectsJuxtaposition (W Z U : FramedSurface) (s : Box) : Prop :=
  ∀ {A B A' B' L R} {x y : Word A B} {x' y' : Word A' B'} {v w : Word L R}
    {j : CubeHom D x y} {j' : CubeHom D x' y'} {k : CubeHom D v w},
    OrderedUnion W Z U s → RepresentsLocalMap D W s j → RepresentsLocalMap D Z s j' →
      RepresentsLocalMap D U s k →
    ∀ (n o) (i : Shuffle x x' v n) (g : Shuffle y y' w o),
      movieShuffle W Z s.a s.l s.r = n → movieShuffle W Z s.b s.l s.r = o →
      k = Y.toShuffleIso.sideLayoutIso i g j j'

private lemma carved_eq (c : Subdivided U s.a s.b s.l s.r) :
    RespectsJuxtaposition Y W Z U s := by
  refine carved_ind (K := RespectsJuxtaposition Y W Z U) c ?_ ?_ ?_
  · intro s _ cell _ _ _ _ _ _ x _ x' _ v _ _ _ _ h p q z _ _ i g _ _
    have a := compact p.picture
    have b := compact q.picture
    have fw := cell.boundaryDetermined.part a.isClosed b.isClosed h.apart h.cover
    have fz := cell.boundaryDetermined.part b.isClosed a.isClosed h.apart.symm
      (h.cover.trans (union_comm ..))
    refine z.cell cell ?_ ?_
    · rw [degree_add i.merge x x' v p.picture q.picture h.apart h.cover]
      exact ylay_gr _ _ _ p.homogeneous q.homogeneous
    rw [Y.pivot_side, p.pivot_one fw, q.pivot_one fz, mul_one]
  · intro _ _ _ _ _ oa ob ia ib ka kb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h p q z
    obtain ⟨_, _, _, za, zb, rfl⟩ := z.slices oa ob
    have rw := regularBox p.picture
    have rz := regularBox q.picture
    have ha := h.part ia
    have hb := h.part ib
    obtain ⟨_, _, _, pa, pb, rfl⟩ := p.slices (ha.lo.picture (rw.part ia) oa)
      (hb.lo.picture (rw.part ib) ob)
    obtain ⟨_, _, _, qa, qb, rfl⟩ := q.slices (ha.hi.picture (rz.part ia) oa)
      (hb.hi.picture (rz.part ib) ob)
    rw [ka ha pa qa za _ _ (ha.bottom pa qa za) (ha.top pa qa za) rfl rfl,
        kb hb pb qb zb _ _ (hb.bottom pb qb zb) (hb.top pb qb zb) rfl rfl]
    rintro _ _ i g rfl rfl
    exact (ylay_mul _ _ _ _ _ _ _ _ (Or.inl ⟨_, qb.homogeneous⟩)).symm
  · intro _ _ _ _ _ oa ob ia ib ka kb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h p q z
    obtain ⟨za, zb⟩ := z.sections oa ob
    have rw := regularBox p.picture
    have rz := regularBox q.picture
    have ha := h.part ia
    have hb := h.part ib
    obtain ⟨pa, pb⟩ := p.sections (ha.lo.picture (rw.part ia) oa)
      (hb.lo.picture (rw.part ib) ob)
    obtain ⟨qa, qb⟩ := q.sections (ha.hi.picture (rz.part ia) oa)
      (hb.hi.picture (rz.part ib) ob)
    rw [ka ha pa qa za _ _ (ha.bottom pa qa za) (ha.top pa qa za) rfl rfl,
        kb hb pb qb zb _ _ (hb.bottom pb qb zb) (hb.top pb qb zb) rfl rfl]

    intro n o i g en eo
    rw [movieShuffle, eventShuffle_append pa.shape.south qa.shape.south pb.shape.south
        qb.shape.south] at en
    rw [movieShuffle, eventShuffle_append pa.shape.north qa.shape.north pb.shape.north
        qb.shape.north] at eo
    subst n o
    exact (Y.interchange _ _ _ _ _ _ _ _ qa.homogeneous).symm

theorem OrderedUnion.respectsJuxtaposition (h : OrderedUnion W Z U s)
    (p : RepresentsLocalMap D W s j)
    (q : RepresentsLocalMap D Z s j') (z : RepresentsLocalMap D U s k) :
    k = Y.toShuffleIso.sideLayoutIso (h.bottom p q z) (h.top p q z) j j' := by
  obtain ⟨ε, c, m⟩ := h.stable p.picture q.picture
  obtain ⟨_, i, d, a⟩ := Subdivision.subdivide z.picture c
  change RelativeIsotopy s _ at i
  exact carved_eq Y a (m i d) (p.etched i) (q.etched i) (z.etched i) _ _ _ _
    (i.source_shuffle_eq p q) (i.target_shuffle_eq p q)

def weave (m : Merge A B A' B' L R)
    (x : Word A B) (x' : Word A' B') (v : Word L R) (S T : Set Space) :
    (F.formal.port L R).cohomology
      ((m.side F.formal.toSector).obj (D.cube x, D.cube x')) (D.cube v) :=
  if i : Shuffle x x' v (interlace (singularLevels S) (singularLevels T)) then
    (Y.iso i).val else 0

lemma weave_eq (m : Merge A B A' B' L R) {S T : Set Space} {n}
    (i : Shuffle x x' v n) (e : interlace (singularLevels S) (singularLevels T) = n) :
    weave Y m x x' v S T = (Y.iso i).val := by
  cases e; rw [weave, dite_eq_left i]

lemma ready {S : Morita.BundledCategory} {x y : S} (i : S.Iso x y) :
    Morita.Homogeneous 0 i.val ∧ Morita.IsInvertible i.val :=
  ⟨i.degree, _, i.inverse_laws⟩

def movies : MovieEvaluation D where
  toFilmEvaluation := movieRule D
  juxtapose := weave Y
  beside := by
    intro s _ _ _ _ _ _ m _ _ _ _ _ _ f g h lt e l r
    dsimp only
    have d : OrderedUnion f.w g.w h.w s :=
      ⟨⟨subset_union_left.trans e.symm.subset, l⟩, ⟨subset_union_right.trans e.symm.subset, r⟩, e,
        fun p q => Or.inr (lt _ p _ q)⟩
    have p := movieClass_ok D f
    have q := movieClass_ok D g
    have z := movieClass_ok D h
    have bot :=
      weave_eq Y m (S := criticalSlices f.w s s.a) (T := criticalSlices g.w s s.a) (d.bottom p q z)
      (by rw [p.singularLevels_bottom, q.singularLevels_bottom])
    have top :=
      weave_eq Y m (S := criticalSlices f.w s s.b) (T := criticalSlices g.w s s.b) (d.top p q z)
      (by rw [p.singularLevels_top, q.singularLevels_top])
    erw [bot, top]
    refine ⟨ready _, ready _, ?_⟩
    change movieClass D h ⋄ _ = _
    rw (occs := .pos [1]) [d.respectsJuxtaposition Y p q z]
    rw [ShuffleIso.sideLayoutIso, Morita.cohomComp_assoc, Morita.cohomComp_assoc,
        (Y.iso _).inverse_laws.2, Morita.cohomComp_id]
    rfl

end

end OAI.Geometry.Skein.SignedDisk.MovieMap
