import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.Normalization

/-!
Projecting a cut onto the inner operation and outer context tracks the crossing charts through
filling and pullback.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

variable {J : Type} {K : J → Manifold.Collars.CollaredPiece 2} {g' : Prop}

def nonzeroOffsetLinearChart (r : ℝ ≃ ℝ) (e : WeightedTangle.Placement M N) (D : LinearChart M) :
    LinearChart N :=
  ⟨r ∘ D.weights, e.f ∘ D.Chart, D.offset, D.radius⟩

def nonzeroOffsetCrossingChart (r : ℝ ≃ ℝ) (e : WeightedTangle.Placement M N)
    (d : CrossingChart M) :
    CrossingChart N :=
  ⟨e.f ∘ d.chart, r ∘ d.weights, d.framing, d.offset⟩

lemma zone_nonzeroOffset (r : ℝ ≃ ℝ) (e : WeightedTangle.Placement M N) (D : LinearChart M) :
    zone bounds (nonzeroOffsetLinearChart r e D) = e.f '' zone bounds D :=
  (image_image e.f D.Chart (base bounds D)).symm

section Pointwise

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {w : WeightedTangle.Site N} {u : ∀ j, WeightedTangle.Site (K j)}

structure Project (r : ℝ ≃ ℝ) (e : WeightedTangle.Placement M N) (x : Term X g t s)
    (y : Term Y g' u w) :
    Prop where
  sort {k} : Sorted k → Sorted (r ∘ k)
  free {z} : outside x z → outside y (e.f z)
  profile {z} : outside x z → ∀ c,
    TangleCategory.pullFrame (Inner M) e.f (y.profile (r c)) z = x.profile c z

variable {x : Term X g t s} {y : Term Y g' u w} {e : WeightedTangle.Placement M N} {r : ℝ ≃ ℝ}

lemma Project.support (b : Project r e x y) {z} (m : outside x z) (c) :
    y.profile (r c) (e.f z) ≠ 0 ↔ x.profile c z ≠ 0 := by
  rw [← support_back (place_here e z), b.profile m]

lemma Project.along (b : Project r e x y)
    {f : PortCoordinates → M.inside.X} {v : PortCoordinates} (s : SmoothAt ChartSpace (Inner M) f v)
    (m : outside x (f v)) (c) :
    TangleCategory.pullFrame ChartSpace (e.f ∘ f) (y.profile (r c)) v = TangleCategory.pullFrame ChartSpace f (x.profile c) v :=
  (s.pullFrame_comp (place_here _ _).smoothAt _).symm.trans
    (congrArg (fun w : ModelSpace (Inner M) →L[ℝ] Plane => w.comp
          (derivAt ChartSpace (Inner M) f v)) (b.profile m c))

lemma Project.fits (b : Project r e x y) {d} (f : Fits x d) :
    Fits y (nonzeroOffsetCrossingChart r e d) where
  sort := b.sort f.sort
  inj := fun _ m _ n h => f.inj m n (e.inj h)
  pos m := (f.pos m).comp (e.preservesOrientation.pointwise _)
  free := by
    rintro _ ⟨_, m, rfl⟩
    exact b.free (f.free ⟨_, m, rfl⟩)
  support m c := by
    obtain ⟨c, rfl⟩ := r.surjective c
    simpa only [nonzeroOffsetCrossingChart, comp_apply, r.injective.eq_iff] using
      ((b.support (f.free ⟨_, m, rfl⟩) c).trans (f.support m c))
  jet m i j :=
    (b.along (LocalDiffeoAt.smoothAt (f.pos m).regular) (f.free ⟨_, m, rfl⟩) (d.weights i)).trans (f.jet m i j)

variable {D : LinearChart M}

lemma Project.nonzeroOffsetPulledFrame (b : Project r e x y) (h : ValidChart bounds x D)
    {v} (m : v ∈ base bounds D) (c) :
    pulledFrame y.profile (nonzeroOffsetLinearChart r e D) (r c) v = pulledFrame x.profile D c v :=
  b.along (h.localDiffeoAt m).smoothAt (h.free ⟨_, m, rfl⟩) c

lemma Project.nonzeroOffsetLocalFrame (b : Project r e x y) (h : ValidChart bounds x D)
    {v} (m : v ∈ base bounds D) (i) :
    localFrame y.profile (nonzeroOffsetLinearChart r e D) i v = localFrame x.profile D i v :=
  congrArg (fun w => w.comp transverseInclusion) (b.nonzeroOffsetPulledFrame h m (D.weights i))

lemma Project.validChart (b : Project r e x y) (h : ValidChart bounds x D) :
    ValidChart bounds y (nonzeroOffsetLinearChart r e D) where
  radius := h.radius
  bounds := h.bounds
  sorted := b.sort h.sorted
  inj := fun _ m _ n g => h.inj m n (e.inj g)
  free := by
    rintro _ ⟨_, m, rfl⟩
    exact b.free (h.free ⟨_, m, rfl⟩)
  straightensAt {v} m := by
    have u := h.straightensAt m
    have w := b.support (h.free ⟨_, m, rfl⟩)
    refine ⟨u.pos.comp (e.preservesOrientation.pointwise _),
      fun i => (w _).trans (u.lines i), ?_, fun i j => ?_⟩
    · intro c
      obtain ⟨c, rfl⟩ := r.surjective c
      intro l
      obtain ⟨i, rfl⟩ := u.rest _ ((w _).mp l)
      exact ⟨i, rfl⟩
    · unfold positiveFrame
      erw [b.nonzeroOffsetPulledFrame h m (D.weights i)]
      exact u.positiveFrame i j
  agrees m n i j k := by
    rw [b.nonzeroOffsetLocalFrame h m, b.nonzeroOffsetLocalFrame h n]
    exact h.agrees m n i j k

lemma Project.normalize_eq (b : Project r e x y) (h : ValidChart bounds x D) :
    normalize y.profile (nonzeroOffsetLinearChart r e D) = nonzeroOffsetCrossingChart r e
      (normalize x.profile D) := by
  have a :
      normalization y.profile (nonzeroOffsetLinearChart r e D) = normalization x.profile D := by
    unfold normalization
    congr 1
    funext i v
    split_ifs with c
    · exact b.nonzeroOffsetLocalFrame h (run_base h.toRadiusControlsOffset i c) i
    · rfl
  unfold normalize
  rw [a]; rfl

abbrev identityPlacement (M : Manifold.Collars.CollaredPiece 2) : WeightedTangle.Placement M M :=
  Manifold.Collars.OrientedEmbedding.refl _

abbrev plain := Equiv.refl ℝ

lemma home_back (f : Frame (Inner M)) :
    TangleCategory.pullFrame (Inner M) (identityPlacement M).f f = f := by
  funext z
  change (f z).comp (derivAt (Inner M) (Inner M) id z) = _
  rw [d_id, ContinuousLinearMap.comp_id]

lemma project_relabel {F : ProfileMap False} (q : F.LabelLift X Y)
    (b : PreservesOrder F r) (x : Term X False t s) (t' c) :
    Project r (identityPlacement M) x (q.liftTerm x t' c) where
  sort := b.sort
  profile _ _ := by rw [home_back]; exact congrFun (b.profile _ _) _
  free m :=
    ⟨m.1, by rintro _ ⟨_, h, rfl⟩; exact m.2 _ h⟩

lemma project_outer (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    Project plain (identityPlacement M) x (x.plug y) where
  sort := id
  profile m c := by rw [home_back]; exact x.pasted_out _ c m.1
  free {z} m := by
    refine ⟨by simp [Exterior], ?_⟩
    rw [Term.plug_marks]
    rintro _ (h|h)
    · exact m.2 _ h
    obtain ⟨i, a, n, rfl⟩ := mem_iUnion.mp h
    rintro ⟨v, e⟩
    exact x.occupy i (a.placement.f v) ((show (x.placements i).f (a.placement.f v) =
          z from e).symm ▸ m.1)

lemma project_inner (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) (i) :
    Project plain (x.placements i) (y i) (x.plug y) where
  sort := id
  profile {z} _ c := congrFun (x.pasted_read _ i c) z
  free {z} m := by
    refine ⟨by simp [Exterior], ?_⟩
    rw [Term.plug_marks]
    rintro _ (h|h)
    · obtain ⟨_, A, w⟩ := x.rep
      rw [← w.marks] at h
      obtain ⟨j, rfl⟩ := h
      rw [← w.placements]
      exact A.distinct (by simp : Sum.inl i ≠ Sum.inr j) z
    obtain ⟨j, a, n, rfl⟩ := mem_iUnion.mp h
    rintro ⟨v, e⟩
    by_cases g : i = j
    · subst j
      exact m.2 _ n ⟨v, (x.placements i).inj e⟩
    exact x.distinct g z ⟨_, e⟩

lemma Context_outer (x : Context X g w s) (y : ClosedTerm X g w) :
    Project plain (identityPlacement M) x (x.fill y) :=
  project_outer ..

lemma Context_inner (x : Context X g w s) (y : ClosedTerm X g w) :
    Project plain (x.placements ()) y (x.fill y) :=
  project_inner x (fun _ => y) ()

end Pointwise

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

def PlacementPlot (e : P → WeightedTangle.Placement M N) :=
  ∀ p z, PlotAt (Inner M) (Inner N) (fun q => (e q).f) p z

lemma home_plot : PlacementPlot (fun _ : P => identityPlacement M) :=
  fun _ _ => PlotAt.identityMap

lemma Plot.placement (a : Plot x) (i) : PlacementPlot (fun q => (x q).placements i) := by
  intro p z
  obtain ⟨l, d, A, h, r⟩ := (a p).exists
  apply (ColoredOpPlot.slot h (.inl i) p z).congr
  filter_upwards [(continuous_fst.continuousAt (x := (p, z))).eventually l.fix] with y g
  have e : (A y.1).placements (.inl i) = (x y.1).placements i :=
    ((r y.1).placements i).trans (congrArg (fun p => (x p).placements i) g)
  exact congrArg (fun e => e.f y.2) e

variable {e : P → WeightedTangle.Placement M N} {r : ℝ ≃ ℝ}
    {w : P → WeightedTangle.Site N} {u : P → ∀ j, WeightedTangle.Site (K j)}
    {y : ∀ p, Term Y g' (u p) (w p)}

lemma UniformChart.nonzeroOffset {D} (h : UniformChart bounds x D)
    (a : ∀ p, Project r (e p) (x p) (y p)) (c : PlacementPlot e) :
    UniformChart bounds y (fun q => nonzeroOffsetLinearChart r (e q) (D q)) where
  prints p :=
    ⟨(a p).validChart (h.validChart p),
     fun m => PlotAt.comp (A := ChartSpace) (B := Inner M) (C := Inner N)
       (g := fun q => (e q).f) (f := fun q => (D q).Chart)
       (c _ _) ((h.prints p).plot m),
     h.offset p, h.scale p⟩
  key p q := congrArg (r ∘ ·) (h.key p q)

def carry (r : ℝ ≃ ℝ) (e : P → WeightedTangle.Placement M N) (l : ChartFamilies P M) :
    ChartFamilies P N :=
  l.map fun D p => nonzeroOffsetLinearChart r (e p) (D p)

variable {l : ChartFamilies P M}

def Split (l : ChartFamilies P M) (p : P) : Prop :=
  l.Pairwise fun D E => Disjoint (zone bounds (D p)) (zone bounds (E p))

lemma Split.carry {p} (b : Split l p) : Split (carry r e l) p := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun d => by
    rw [zone_nonzeroOffset, zone_nonzeroOffset]
    exact disjoint_left.mpr fun _ ⟨u, m, f⟩ ⟨v, n, g⟩ =>
      disjoint_left.mp d m (by rwa [(e _).inj (f.trans g.symm)])) b

lemma resolve (b : ∀ D ∈ l, UniformChart bounds x D) (s : ∀ p, Split l p)
    (c : ∀ p z, Collision (x p).profile z → ∃ D ∈ l, CenteredCollision (D p) z) :
    CoversByCharts bounds x l :=
  ⟨fun p => ⟨fun D m => (b D m).prints p, s p, c p⟩, fun D m => (b D m).key⟩

lemma CoversByCharts.carry (h : CoversByCharts bounds x l)
    (a : ∀ p, Project r (e p) (x p) (y p)) (c : PlacementPlot e)
    (k : ∀ p z, Collision (y p).profile z → ∃ v, (e p).f v = z ∧ Collision (x p).profile v) :
    CoversByCharts bounds y (carry r e l) := by
  refine resolve
    (List.forall_mem_map.mpr fun _ m => (h.uniformChart m).nonzeroOffset a c)
    (fun p => Split.carry (h.chartsAt p).separate) ?_
  intro p z bz
  obtain ⟨v, rfl, d⟩ := k p z bz
  obtain ⟨D, m, g⟩ := (h.chartsAt p).cover v d
  exact ⟨_, List.mem_map.mpr ⟨D, m, rfl⟩, g.1, congrArg (e p).f g.2⟩

variable {x' : ∀ p, ClosedTerm X g (w p)} {l' : ChartFamilies P N}
    {A : ∀ p, Context X g (w p) (s p)}

abbrev insertedCharts (A : ∀ p, Context X g (w p) (s p)) (l' : ChartFamilies P N) :
    ChartFamilies P M :=
  carry plain (fun p => (A p).placements ()) l'

lemma CoversByCharts.fill (f : CoversByCharts bounds A l) (h : CoversByCharts bounds x' l')
    (a : Plot A) :
    CoversByCharts bounds (fun p => (A p).fill (x' p)) (l ++ insertedCharts A l') := by
  apply resolve
  · intro D m
    rcases List.mem_append.mp m with m|m
    · exact (f.uniformChart m).nonzeroOffset (fun p => Context_outer (A p) (x' p)) home_plot
    obtain ⟨_, n, rfl⟩ := List.mem_map.mp m
    exact (h.uniformChart n).nonzeroOffset (fun p => Context_inner (A p) (x' p)) (a.placement ())
  · intro p
    refine List.pairwise_append.mpr
      ⟨(f.chartsAt p).separate, Split.carry (h.chartsAt p).separate, ?_⟩
    intro D m E n
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp n
    dsimp only
    rw [zone_nonzeroOffset]
    refine disjoint_left.mpr ?_
    rintro _ v ⟨z, _, rfl⟩
    exact (A p).occupy () z (((f.uniformChart m).validChart p).free v).1
  · intro p z bz
    change Collision ((A p).paste (fun _ => (x' p).profile)) z at bz
    rcases (A p).orOuter z with m | ⟨_,v,rfl⟩
    · simp only [Collision, (A p).pasted_out _ _ m] at bz
      obtain ⟨D, m, h⟩ := (f.chartsAt p).cover z bz
      exact ⟨_, List.mem_append_left _ m, h⟩
    · simp only [Collision, (A p).pasted_supp] at bz
      obtain ⟨D, m, h⟩ := (h.chartsAt p).cover v bz
      exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨D, m, rfl⟩),
        h.1, congrArg ((A p).placements ()).f h.2⟩

lemma CoversByCharts.relabel {F : ProfileMap False} (q : F.LabelLift X Y)
    (b : PreservesOrder F r) {x : ∀ p, Term X False (t p) (s p)}
    (h : CoversByCharts bounds x l)
    (t' : P → ∀ i, WeightedTangle.Site (L i)) (c : ∀ p i, t' p i = F.site (t p i)) :
    CoversByCharts bounds (fun p => q.liftTerm (x p) _ (c p))
      (CollisionExtension.carry r (fun _ => identityPlacement M) l) := by
  apply h.carry (fun p => project_relabel q b _ _ _) home_plot
  rintro p z ⟨a, d, n, u, v⟩
  obtain ⟨a, rfl⟩ := r.surjective a
  obtain ⟨d, rfl⟩ := r.surjective d
  refine ⟨z, rfl, a, d, fun e => n (congrArg _ e), ?_, ?_⟩
  · rw [← b.profile (x p).profile]; exact u
  · rw [← b.profile (x p).profile]; exact v

def crossingCharts (x : ∀ p, Term X g (t p) (s p)) (l : ChartFamilies P M) :=
  l.map fun D p => normalize (x p).profile (D p)

def readList {B : Type} (l : List (P → B)) (p : P) :=
  l.map (fun d => d p)

abbrev chartsAt (x : ∀ p, Term X g (t p) (s p)) (l : ChartFamilies P M) :=
  readList (crossingCharts x l)

lemma CoversByCharts.crossingChartPlot (f : CoversByCharts bounds x l) (a : Plot x) :
    ∀ d ∈ crossingCharts x l, CrossingChartPlot d :=
  List.forall_mem_map.mpr fun _ m => (f.uniformChart m).crossingChart a

structure Admits {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X g t s) (D : List (CrossingChart M)) : Prop where
  fits : ∀ d ∈ D, Fits x d
  separate : D.Pairwise fun a b => Disjoint (chartImage a) (chartImage b)

def Covered {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X g t s) (D : List (CrossingChart M)) :=
  ∀ z, Collision x.profile z → ∃ d ∈ D, z ∈ chartImage d

lemma CoversByCharts.admits (f : CoversByCharts bounds x l) (a : Plot x) (p) :
    Admits (x p) (CollisionExtension.chartsAt x l p) ∧ Covered (x p) (CollisionExtension.chartsAt x l p) := by
  simp only [CollisionExtension.chartsAt, crossingCharts, readList, List.map_map, comp_def]
  refine ⟨⟨List.forall_mem_map.mpr (fun _ m => (f.uniformChart m).fits a p),
    List.pairwise_map.mpr ((f.chartsAt p).separate.imp_of_mem
      fun u v dis => dis.mono ((f.uniformChart u).validChart p).chartImage ((f.uniformChart v).validChart p).chartImage)⟩,
    fun z hit => ?_⟩
  obtain ⟨D, m, d⟩ := (f.chartsAt p).cover z hit
  exact ⟨_, List.mem_map.mpr ⟨D, m, rfl⟩, ((f.uniformChart m).validChart p).hereCenteredCollision d⟩

lemma collisionExtension_carry (h : CoversByCharts bounds x l) (p)
    (b : Project r (e p) (x p) (y p)) :
    chartsAt y (carry r e l) p =
      (chartsAt x l p).map (nonzeroOffsetCrossingChart r (e p)) := by
  simp only [chartsAt, crossingCharts, readList, carry, List.map_map, comp_def]
  exact List.map_congr_left fun D m => b.normalize_eq ((h.uniformChart m).validChart p)

lemma collisionExtension_fill (f : CoversByCharts bounds A l) (h : CoversByCharts bounds x' l')
    (p) :
    chartsAt (fun q => (A q).fill (x' q)) (l ++ insertedCharts A l') p =
      chartsAt A l p ++ (chartsAt x' l' p).map (nonzeroOffsetCrossingChart plain
          ((A p).placements ())) := by
  simp only [chartsAt, crossingCharts, readList, insertedCharts, carry, List.map_append,
      List.map_map, comp_def]
  exact congrArg₂ (· ++ ·)
    (List.map_congr_left fun D m =>
      (Context_outer (A p) (x' p)).normalize_eq ((f.uniformChart m).validChart p))
    (List.map_congr_left fun D m =>
      (Context_inner (A p) (x' p)).normalize_eq ((h.uniformChart m).validChart p))

lemma collisionExtension_pullCharts (j : Q ⟶ P) (p) :
    chartsAt (fun q => x (j q)) (pullCharts j l) p = chartsAt x l (j p) := by
  simp only [chartsAt, crossingCharts, readList, pullCharts, List.map_map, comp_def]

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
