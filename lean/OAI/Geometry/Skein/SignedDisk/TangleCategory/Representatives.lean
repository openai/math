import OAI.Geometry.Skein.CylinderMovie.Families
import OAI.Geometry.Skein.SignedDisk.TangleCategory.CollaredMovies
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Placements

/-!
A common tangle and movie presentation gives geometric and algebraic maps invariant under change by
isotopy.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

variable {K : BallOperations} {b c : Background .bare Manifold.Collars.planeCylinder}
  {e : Bool → Background .bare Manifold.Collars.planeCylinder}

def movieDifference {x y : DecoratedTangle b} (d : CylinderMovie.Movie K x y) :
    TangleCategory.Frame (Ambient Manifold.Collars.planeCylinder) :=
  d.val.w - constantFrame x.tangle

abbrev boxInterior := TangleCategory.cylinder Manifold.Collars.planeDisk

abbrev upMap (f : boxInterior.X → boxInterior.X) :
    (Ambient Manifold.Collars.planeCylinder).X → (Ambient Manifold.Collars.planeCylinder).X :=
  Prod.map f id

lemma up_range {f : boxInterior.X → boxInterior.X} {y} :
    y ∈ range (upMap f) ↔ y.1 ∈ range f :=
  ⟨by rintro ⟨z,rfl⟩; exact ⟨_,rfl⟩,
    by rintro ⟨x,k⟩; exact ⟨(x,y.2),Prod.ext k rfl⟩⟩

lemma up_disjoint {f g : boxInterior.X → boxInterior.X} (h : Disjoint (range f) (range g)) :
    Disjoint (range (upMap f)) (range (upMap g)) :=
  disjoint_left.mpr fun _ u v =>
    disjoint_left.mp h (up_range.mp u) (up_range.mp v)

lemma up_here {f : boxInterior.X → boxInterior.X} {y}
    (h : LocalDiffeoAt boxInterior boxInterior f y.1) : LocalDiffeoAt
      (Ambient Manifold.Collars.planeCylinder) (Ambient Manifold.Collars.planeCylinder)
      (upMap f) y :=
  h.prod localDiffeoAt_id

lemma up_delta {x y : DecoratedTangle b} {x' y' : DecoratedTangle c}
    {a : CylinderMovie.Movie K x y} {z : CylinderMovie.Movie K x' y'} {f : boxInterior.X →
        boxInterior.X}
    (r : ∀ t, LocalDiffeoAt boxInterior boxInterior f t)
    (qa : pullFrame boxInterior f x'.tangle.w = x.tangle.w)
    (q : pullFrame (Ambient Manifold.Collars.planeCylinder) (upMap f) z.val.w = a.val.w) :
    pullFrame (Ambient Manifold.Collars.planeCylinder) (upMap f) (movieDifference z) =
      movieDifference a := by

  suffices h :
      pullFrame (Ambient Manifold.Collars.planeCylinder) (upMap f) (constantFrame x'.tangle) =
        constantFrame x.tangle from
    congrArg₂ (·-·) q h
  unfold constantFrame
  rw [← qa]
  funext p
  exact ((up_here (r _)).smoothAt.pullFrame_comp smoothAt_fst x'.tangle.w).trans
    (smoothAt_fst.pullFrame_comp (r _).smoothAt x'.tangle.w).symm

lemma up_support {x y : DecoratedTangle b} {z : CylinderMovie.Movie K x y} {t}
    (k : z.val.field t = still x t) : t ∉ TangleCategory.support (movieDifference z) :=
  fun h => h (sub_eq_zero.mpr (congrArg Fiber.frame k))

lemma paired_frameDifference {x x' : DecoratedTangle (e false)} {y y' : DecoratedTangle (e true)}
    {F : Insertion e c} {a : CylinderMovie.Movie K x x'} {b : CylinderMovie.Movie K y y'}
    {d : CylinderMovie.Movie K (applyBinary F x y) (applyBinary F x' y')}
    (p : BinaryPlaced F a.val b.val d.val) :
    PushforwardPair (upMap (F.placements false).f) (upMap (F.placements true).f)
      (movieDifference a) (movieDifference b) (movieDifference d) where
  pullback_left := up_delta (F.placements false).preservesOrientation.regular
    (congrArg Field.frame (F.pull_insert (PhasedTangle.both x y) false))
    (congrArg Field.frame p.fst)
  pullback_right := up_delta (F.placements true).preservesOrientation.regular
    (congrArg Field.frame (F.pull_insert (PhasedTangle.both x y) true))
    (congrArg Field.frame p.snd)
  supported := by
    intro t h
    rw [mem_union, up_range, up_range]
    exact by_contra fun n => up_support (p.out x y n) h

variable {p q r s : MovieMap.Boundary} {X Y : BasedTangle p q}

def frameDifference (m : BasedMovie X Y) : ConormalField SpaceTime :=
  m.field - productRegion X.field

lemma boundaryDegree_mark (m : BasedMovie X Y) :
    MapsTo Prod.snd (MovieMap.support (frameDifference m)) (range boxChart.map) := by
  obtain ⟨U, _, k, j⟩ := (margin m).off
  exact fun ⟨t, z⟩ h => k (by_contra fun n => h (sub_eq_zero.mpr (j z n t)))

lemma through_film (s : ConormalField Space) :
    movieChart.crop (productRegion s) =
      pullFrame (Ambient Manifold.Collars.planeCylinder) Prod.fst (boxChart.crop s) := by
  funext y
  rw [movieChart.crop_eq, pullFrame_fst, boxChart.crop_eq]
  rfl

structure RepresentsMovie {x y : DecoratedTangle b} (d : CylinderMovie.Movie K x y)
    (m : BasedMovie X Y) :
    Prop where
  tangle_restrict : x.tangle.w = boxChart.crop X.field
  pins : d.val.labeledGerms = []
  frame : d.val.w = movieChart.crop m.field

namespace RepresentsMovie

variable {x y : DecoratedTangle b} {a : CylinderMovie.Movie K x y} {m : BasedMovie X Y}

lemma frameDifference (h : RepresentsMovie a m) :
    movieDifference a = movieChart.crop (TangleCategory.frameDifference m) := by
  rw [TangleCategory.frameDifference, CoordinateChart.crop_sub, through_film, ← h.frame,
      ← h.tangle_restrict]
  rfl

lemma of_frameDifference (u : x.tangle.w = boxChart.crop X.field) (p : a.val.labeledGerms = [])
    (h : movieDifference a = movieChart.crop (TangleCategory.frameDifference m)) :
      RepresentsMovie a m where
  tangle_restrict := u
  pins := p
  frame := by
    rw [TangleCategory.frameDifference, CoordinateChart.crop_sub, through_film, ← u] at h
    exact sub_left_inj.mp h

lemma idle [HasMovieOperations] (u : x.tangle.w = boxChart.crop X.field) :
    RepresentsMovie (CylinderMovie.idle K x) X.still :=
  ⟨u, rfl, (congrArg _ u).trans (through_film X.field).symm⟩

lemma congr {p' q' : MovieMap.Boundary} {X' Y' : BasedTangle p' q'} {m' : BasedMovie X' Y'}
    (h : RepresentsMovie a m) (u : X.field = X'.field) (w : m.field = m'.field) :
    RepresentsMovie a m' := ⟨u ▸ h.tangle_restrict, h.pins, w ▸ h.frame⟩

variable {p' q' : MovieMap.Boundary} {X' Y' : BasedTangle p' q'} {m' : BasedMovie X' Y'}

lemma paired {x x' : DecoratedTangle (e false)} {a : CylinderMovie.Movie K x x'}
    (h : RepresentsMovie a m)
    {y y' : DecoratedTangle (e true)} {b : CylinderMovie.Movie K y y'}
    {U V' : BasedTangle r s} {n : BasedMovie U V'} (k : RepresentsMovie b n)
    {F : Insertion e c} {d : CylinderMovie.Movie K (applyBinary F x y) (applyBinary F x' y')}
    (p : BinaryPlaced F a.val b.val d.val)
    {l r : RescalingMap Space} (zl : LocalRescaling boxChart (F.placements false).f l)
    (zr : LocalRescaling boxChart (F.placements true).f r)
    (u : (applyBinary F x y).tangle.w = boxChart.crop X'.field)
    (w : TangleCategory.frameDifference m' = l.up.send (TangleCategory.frameDifference m) +
        r.up.send (TangleCategory.frameDifference n)) :
    RepresentsMovie d m' := by
  apply of_frameDifference u
  · rw [p.pins, h.pins, k.pins]; rfl
  · have plant := paired_frameDifference p
    rw [h.frameDifference, k.frameDifference] at plant
    rw [w, movieChart.crop_add]

    exact plant.unique
      ((zl.pushforwardFrame_up filmTime (boundaryDegree_mark m)).add
        (zr.pushforwardFrame_up filmTime (boundaryDegree_mark n))
        (up_disjoint (F.disjoint_ranges (by decide))))
      (fun _ => up_here (zl.here _)) (fun _ => up_here (zr.here _))

end RepresentsMovie

lemma boundaryDegree_place (m : BasedMovie X Y) (a : DiskPlacement) :
    frameDifference (m.place a) = a.rescalingMap.up.up.send (frameDifference m) := rfl

lemma boundaryDegree_join (m : BasedMovie X Y) {U W : BasedTangle r s} (n : BasedMovie U W)
    (a : OrderedPlacements) :
    frameDifference (m.join n a) =
      a.low.rescalingMap.up.up.send (frameDifference m) + a.high.rescalingMap.up.up.send
        (frameDifference n) := by
  rw [← boundaryDegree_place, ← boundaryDegree_place]
  exact add_sub_add_comm (m.place a.low).field (n.place a.high).field
    (productRegion (X.place a.low).field) (productRegion (U.place a.high).field)

lemma boundaryDegree_fit (m : BasedMovie X Y) (s : Subinterval) :
    frameDifference (m.fit s) = (scan s).up.send (frameDifference m) := rfl

lemma boundaryDegree_stack (m : BasedMovie X Y) {U W : BasedTangle q r} (n : BasedMovie U W)
    (a : AdjacentIntervals) :
    frameDifference (m.stack n a) = (scan a.left).up.send (frameDifference m) +
      (scan a.right).up.send (frameDifference n) := by
  rw [← boundaryDegree_fit, ← boundaryDegree_fit]
  change (m.fit a.left).field + (n.fit a.right).field - transpose (productRegion m.rightEdge) -
    (productRegion (X.fit a.left).field + productRegion (U.fit a.right).field -
      productRegion (productRegion X.rightEnd)) = _
  have e : transpose (productRegion m.rightEdge) = productRegion (productRegion X.rightEnd) := by
    rw [m.rhs, X.rhs]
    rfl
  rw [e, sub_sub_sub_cancel_right, add_sub_add_comm]
  rfl

namespace RepresentsMovie
open CylinderReparam

variable [HasMovieOperations]
  {x x' : DecoratedTangle (e false)} {a : CylinderMovie.Movie K x x'}
  {y y' : DecoratedTangle (e true)} {b : CylinderMovie.Movie K y y'}
  {m : BasedMovie X Y}

lemma stack {U W : BasedTangle q r} {n : BasedMovie U W}
    (h : RepresentsMovie a m) (k : RepresentsMovie b n)
    (F : Insertion e c) (g : CylinderReparam.OrderedPair)
    (l : (F.placements false).f = Prod.map id g.l.bandMap)
    (r : (F.placements true).f = Prod.map id g.r.bandMap)
    (u : (applyBinary F x y).tangle.w =
      boxChart.crop (X.stack U (forkEquiv g)).field) :
    RepresentsMovie (placeBinary F a b) (m.stack n (forkEquiv g)) :=
  h.paired k (placeBinary_spec ..)
    ((congrArg (fun f => LocalRescaling boxChart f _) l).mpr (slot_localRescaling _))
    ((congrArg (fun f => LocalRescaling boxChart f _) r).mpr (slot_localRescaling _))
    u (boundaryDegree_stack m n _)

lemma join {U W : BasedTangle r s} {n : BasedMovie U W}
    (h : RepresentsMovie a m) (k : RepresentsMovie b n)
    (F : Insertion e c) (i : OrderedPlacements)
    (l : (F.placements false).f = Prod.map (PlaneEquiv.place i.low).f id)
    (r : (F.placements true).f = Prod.map (PlaneEquiv.place i.high).f id)
    (u : (applyBinary F x y).tangle.w =
      boxChart.crop (X.join U i).field) :
    RepresentsMovie (placeBinary F a b) (m.join n i) :=
  h.paired k (placeBinary_spec ..)
    ((congrArg (fun f => LocalRescaling boxChart f _) l).mpr
        ((PlaneEquiv.localRescaling _).up band))
    ((congrArg (fun f => LocalRescaling boxChart f _) r).mpr
        ((PlaneEquiv.localRescaling _).up band))
    u (boundaryDegree_join m n _)

end RepresentsMovie

abbrev tangleRepresentative {p q : OrderedConfig} (x : boundaryTangles p q) : TangleWithEnds p q :=
  tangleEquiv (p := p) (q := q) x.tangle

abbrev BasedMovies {p q : OrderedConfig} (x y : boundaryTangles p q) :=
  BasedMovie (tangleRepresentative x) (tangleRepresentative y)

namespace RepresentsMovie

variable {p q : OrderedConfig} {x y : boundaryTangles p q}

def record (K : BallOperations) (m : BasedMovies x y) : CylinderMovie.Movie K x y :=
  pinlessMovie (movieEquiv.symm m)

lemma clean (d : UnlabelledFilm K x.tangle y.tangle) :
    RepresentsMovie (pinlessMovie (x := x) (y := y) d)
      (movieEquiv (p := p) (q := q) d) :=
  ⟨(strand_crop (p := p) (q := q) x.tangle).symm, rfl, (movieEquiv_crop d).symm⟩

lemma full (K : BallOperations) (m : BasedMovies x y) :
    RepresentsMovie (record K m) m := by
  have h := clean (K := K) (x := x) (y := y) (movieEquiv.symm m)
  rw [Equiv.apply_symm_apply] at h
  exact h

lemma eq_record {a : CylinderMovie.Movie K x y} {m : BasedMovies x y}
    (h : RepresentsMovie a m) :
    a = record K m :=
  bareMovie_ext (h.frame.trans (RepresentsMovie.full K m).frame.symm) h.pins

lemma inj {a : CylinderMovie.Movie K x y} {m n : BasedMovies x y}
    (h : RepresentsMovie a m) (k : RepresentsMovie a n) :
    m = n :=
  movieEquiv_ext (h.frame.symm.trans k.frame)

lemma of_empty {a : CylinderMovie.Movie K x y} (p : a.val.labeledGerms = []) :
    ∃ m : BasedMovies x y, RepresentsMovie a m := by
  obtain ⟨c, rfl⟩ := clean_onto p
  exact ⟨_, clean c⟩

end RepresentsMovie

private lemma low_time (t) :
    filmTime.map (lower t) = AdjacentIntervals.mid.left.atX (filmTime.map t) := by
  rw [time_eq, time_eq]
  simp only [lower, AdjacentIntervals.mid, AdjacentIntervals.juxtaposed, Subinterval.span,
      Scale.atX, Scale.span]
  ring

private lemma boundedIsotopy_time (t) :
    filmTime.map (upper t) = AdjacentIntervals.mid.right.atX (filmTime.map t) := by
  rw [time_eq, time_eq]
  simp only [upper, AdjacentIntervals.mid, AdjacentIntervals.juxtaposed, Subinterval.span,
      Scale.atX, Scale.span]
  ring

lemma localRescaling_lower :
    LocalRescaling movieChart (lowerMap Manifold.Collars.planeCylinder)
      (scan AdjacentIntervals.mid.left) :=
  scan_localRescaling boxChart filmTime low_time

lemma localRescaling_upper :
    LocalRescaling movieChart (upperMap Manifold.Collars.planeCylinder)
      (scan AdjacentIntervals.mid.right) :=
  scan_localRescaling boxChart filmTime boundedIsotopy_time

section

variable {u v : ConormalField SpaceTime}

lemma back_lower (h : Mate u v) :
    pullFrame (Ambient Manifold.Collars.planeCylinder) (lowerMap Manifold.Collars.planeCylinder)
      (movieChart.crop (AdjacentIntervals.mid.join u v)) =
      movieChart.crop u := by
  rw [← localRescaling_lower.back_crop u]
  funext ⟨b, t⟩
  apply pullFrame_mono
  rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]
  exact congrArg _ (h.left (x := filmTime.map (lower t)) (a := AdjacentIntervals.mid)
    (by rw [low_time]
        exact (AdjacentIntervals.mid.left.mono (time_mem_band t).2).le.trans AdjacentIntervals.mid.gap) _)

lemma back_upper (h : Mate u v) :
    pullFrame (Ambient Manifold.Collars.planeCylinder) (upperMap Manifold.Collars.planeCylinder)
      (movieChart.crop (AdjacentIntervals.mid.join u v)) =
      movieChart.crop v := by
  rw [← localRescaling_upper.back_crop v]
  funext ⟨b, t⟩
  apply pullFrame_mono
  rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]

  exact congrArg _ (h.right (x := filmTime.map (upper t)) (a := AdjacentIntervals.mid)
    (by rw [boundedIsotopy_time]
        exact AdjacentIntervals.mid.gap.trans (AdjacentIntervals.mid.right.mono (time_mem_band t).1).le) _)

lemma crop_middle (h : Mate u v) {w : ConormalField Space} (e : IsProductAt u 1 w) (y) :
    movieChart.crop (AdjacentIntervals.mid.join u v) (y, midTime) =
      movieChart.crop (productRegion w) (y, midTime) := by
  rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]
  have k : filmTime.map midTime = AdjacentIntervals.mid.left.hi := by
    rw [time_eq]; simp [AdjacentIntervals.mid, AdjacentIntervals.juxtaposed, Subinterval.span, Scale.hi_span]
  refine congrArg _ ((h.left (a := AdjacentIntervals.mid)
    (k.le.trans AdjacentIntervals.mid.gap) _).trans ?_)
  exact AdjacentIntervals.mid.left.send_holds (by rw [k, Scale.read_at]; exact e) _

end

namespace RepresentsMovie

variable {x y z : DecoratedTangle b}

private lemma look_eq {u v : DecoratedTangle b} {a : CylinderMovie.Movie K x y}
    {d : CylinderMovie.Movie K u v}
    {f : (Ambient Manifold.Collars.planeCylinder).X → (Ambient Manifold.Collars.planeCylinder).X}
    (h : pullFrame (Ambient Manifold.Collars.planeCylinder) f a.val.w = d.val.w) :
    gaugePull (Ambient Manifold.Collars.planeCylinder) f 1 a.val.field = d.val.field :=
  Field.ext h (by
    change (a.val.u ∘ f) / 1 = d.val.u
    rw [a.admissible.bare rfl, d.admissible.bare rfl, div_one]
    rfl)

lemma spliced {Z : BasedTangle p q} {a : CylinderMovie.Movie K x y} {u : CylinderMovie.Movie K y z}
    {m : BasedMovie X Y} {n : BasedMovie Y Z}
    (h : RepresentsMovie a m) (k : RepresentsMovie u n)
    {d : CylinderMovie.Movie K x z} (d' : RepresentsMovie d (m.cat n .mid)) :
    Spliced u.val y a.val d.val where
  lower := look_eq (by rw [d'.frame, h.frame]; exact back_lower (m.mate n.toMovie))
  upper := look_eq (by rw [d'.frame, k.frame]; exact back_upper (m.mate n.toMovie))
  seam i := by
    apply Fiber.ext
    · change d.val.w _ = constantFrame y.tangle _
      rw [d'.frame, constantFrame, k.tangle_restrict, ← through_film]
      exact crop_middle (m.mate n.toMovie) (ray_le_terminal (margin m).terminal le_rfl) _
    · change d.val.u _ = y.phase i / 1
      rw [d.admissible.bare rfl, y.phase_one, div_one]
      rfl
  pins := by rw [d'.pins,k.pins,h.pins]; rfl

end RepresentsMovie

lemma RepresentsMovie.splice {p q : OrderedConfig} [HasMovieOperations]
    {x y z : boundaryTangles p q}
    {a : CylinderMovie.Movie K x y} {u : CylinderMovie.Movie K y z}
    {m : BasedMovies x y} {n : BasedMovies y z}
    (h : RepresentsMovie a m) (k : RepresentsMovie u n) :
    RepresentsMovie (CylinderMovie.splice u a) (m.cat n .mid) := by
  have d := RepresentsMovie.full K (x := x) (y := z) (m.cat n .mid)
  rwa [eq_splice _ _ _ (h.spliced k d)] at d

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

private lemma ray_avoid {X : Type} [TopologicalSpace X]
    {U : Set X} (h : IsCompact U)
    {f : X → ℝ} (cf : Continuous f)
    (hf : MapsTo f U Band) (b : Bool) :
    ∀ᶠ t in MovieMap.endFilter b, ∀ x, f x = t → x ∉ U := by
  rcases U.eq_empty_or_nonempty with g|g
  · rw [g]; exact .of_forall fun _ _ _ => notMem_empty _
  obtain ⟨z, zU, m⟩ := h.exists_isMaxOn g
    ((continuous_const.mul cf).continuousOn (f := fun v => endpt b * f v))
  obtain ⟨h₁, h₂⟩ := hf zU
  exact eventually_orderedSlices.mpr ⟨endpt b * f z,by cases b <;> simp [endpt] <;> linarith,
    fun _ ht _ e i => (m i).not_gt (e.symm ▸ ht)⟩

variable {p q : MovieMap.Boundary} {X Y : BasedTangle p q}

lemma outside_same (m n : BasedMovie X Y) {u} (h : u ∉ range movieChart.map) :
    m.field u = n.field u := by
  rcases u with ⟨t, z⟩
  rcases le_or_gt t (-1) with l|l
  · exact (ray_le_initial (margin m).initial l z).trans
      (ray_le_initial (margin n).initial l z).symm
  rcases le_or_gt 1 t with k|k
  · exact (ray_le_terminal (margin m).terminal k z).trans
      (ray_le_terminal (margin n).terminal k z).symm
  obtain ⟨_, _, i, c⟩ := away_movieEquiv m n
  exact c _ (fun hz => h (film_mem.mpr ⟨⟨l, k⟩, i hz⟩)) _

lemma crop_plot (m : ℝ → BasedMovie X Y)
    (h : FramedFamily.RegularFamily R (Ambient Manifold.Collars.planeCylinder) univ
        (fun i => movieChart.crop (m i).field))
    (e : ∀ᶠ z in cocompact (Ambient Manifold.Collars.planeCylinder).X,
      ∀ i, movieChart.crop (m i).field z = movieChart.crop (m 0).field z) :
    Movie.IsFamily (fun i => (m i).toMovie) := by
  obtain ⟨W, hW, hz⟩ := mem_cocompact.mp e
  let U := movieChart.map '' W
  have hU : IsCompact U := hW.image movieChart.emb.continuous
  have k : U ⊆ range movieChart.map := image_subset_range ..
  have d (i) {z} (n : z ∉ U) : (m i).field z = (m 0).field z := by
    by_cases r : z ∈ range movieChart.map
    · obtain ⟨u, rfl⟩ := r
      have hr := hz (show u ∉ W from fun hw => n ⟨u, hw, rfl⟩) i
      rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq] at hr
      exact (transportConormal movieChart.tangentEquiv).symm.injective hr
    exact outside_same _ _ r

  have g := (m 0).movieFamily
  refine ⟨⟨reg_family.mpr ?_, ?_⟩, ProductEnds.of_rays ?_, ProductEnds.of_rays ?_⟩
  · rintro ⟨i, y⟩ _
    by_cases r : y ∈ range movieChart.map
    · obtain ⟨x, rfl⟩ := r
      exact (movieChart.fiber (i, x)).regularFamily_of_pullback (h _ trivial)
    apply (reg_family.mp g.regularFamily (i, y) trivial).congr
    simp only [fiberNhds, preimage_univ, nhdsWithin_univ]
    filter_upwards [continuous_snd.continuousAt (x := (i, y))
      (hU.isClosed.isOpen_compl.mem_nhds (mt (@k _) r))] with z hz

    exact congrArg (TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp) (d z.1 hz).symm
  · obtain ⟨S, hs, hs'⟩ := g.uniformlyBounded
    refine ⟨_, (hU.image continuous_snd.snd).union hs, fun i z r => ?_⟩
    by_cases uz : z ∈ U
    · exact Or.inl ⟨z, uz, rfl⟩
    exact Or.inr (hs' 0 (fun w => r ((d _ uz).trans w)))
  · intro b
    apply refine_orderedSlices (fun _ => restrict (m 0).field (endpt b))
    filter_upwards [ray_avoid hU continuous_fst
      (fun _ hy => (film_mem.mp (k hy)).1) b, g.productEnds.rays b] with t ht hg i z
    exact (d _ (ht (t, z) rfl)).trans (hg 0 z)
  · intro b
    apply refine_orderedSlices (fun _ => restrict (transpose (m 0).field) (endpt b))
    filter_upwards [ray_avoid hU continuous_snd.fst
      (fun _ hy => (mem_gap.mp (film_mem.mp (k hy)).2).1) b, g.side.rays b]
      with x hx hg i z
    exact (congrArg (· ∘L swapTimeSpace)
      (d _ (hx (swapTimeSpace (x, z)) rfl))).trans (hg 0 z)

variable {K : BallOperations}

lemma RepresentsMovie.plot {b : Background .bare Manifold.Collars.planeCylinder}
    {x y : DecoratedTangle b}
    {a : ℝ → CylinderMovie.Movie K x y} (r : PictureFamily R univ a)
    {m : ℝ → BasedMovie X Y} (cap : ∀ i, RepresentsMovie (a i) (m i)) :
    Movie.IsFamily (fun i => (m i).toMovie) := by
  apply crop_plot m
  · erw [← funext (fun i => (cap i).frame)]
    rintro ⟨i, y⟩ _
    exact (r.regularFamily.phaseCompatible i trivial y
      (by simp [BallGerm.GermDiagram.centers,(cap i).pins,BallGerm.centers])).regularFrame
  filter_upwards [r.agree (.const (a 0))] with z hz i
  rw [← (cap i).frame, ← (cap 0).frame]
  exact congrArg Fiber.frame (hz i trivial)

lemma RepresentsMovie.deform {p q : OrderedConfig} {x y : boundaryTangles p q}
    {a d : CylinderMovie.Movie K x y} {m n : BasedMovies x y}
    (u : RepresentsMovie a m) (v : RepresentsMovie d n)
    (h : BallGerm.Motion .bare (ambientWeight (unframedBoundary p q).signature) a.val d.val) :
    Deform m.toMovie n.toMovie := by
  obtain ⟨f, rfl, rfl, r⟩ := pictureFamily_motion_all (a := a) (g := d) h
  have p (i) : (f i).val.labeledGerms = [] := by
    obtain ⟨l, s⟩ := r.regularFamily.chartsRepresent
    rw [s.labeledGerms _ trivial, List.map_eq_nil_iff]
    exact List.map_eq_nil_iff.mp ((s.labeledGerms _ trivial).symm.trans u.pins)
  choose g cap using fun i => of_empty (p i)
  rw [u.inj (cap 0), v.inj (cap 1)]
  exact .path (plot r cap) 0 1

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk OAI.Geometry.Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

structure TanglePresentation (p q : OrderedConfig) where
  way : DiskTangle p q
  unframed : boundaryTangles p q
  basedTangle : TangleWithEnds p q
  unframed_eq : unframed.tangle = way
  based_eq : tangleEquiv way = basedTangle

variable {p q : OrderedConfig}

namespace TanglePresentation

lemma way_injective : Injective (@way p q) := by
  rintro ⟨_, s, _, e, rfl⟩ ⟨_, t, _, f, rfl⟩ rfl
  cases show s = t from DecoratedTangle.unphased_ext (e.trans f.symm)
  rfl

lemma unframed_injective : Injective (@unframed p q) := by
  intro x y h
  apply way_injective
  rw [← unframed_eq, ← unframed_eq, h]

lemma basedTangle_injective : Injective (@TanglePresentation.basedTangle p q) := by
  intro x y h
  apply way_injective
  apply tangleEquiv.injective
  rw [based_eq, based_eq, h]

lemma tangleRepresentative_eq (x : TanglePresentation p q) :
    tangleRepresentative x.unframed = x.basedTangle :=
  (congrArg _ x.unframed_eq).trans x.based_eq

lemma crop (x : TanglePresentation p q) :
    x.unframed.tangle.w = boxChart.crop x.basedTangle.field := by
  rw [← x.based_eq, x.unframed_eq, strand_crop]

def ofWay (a : DiskTangle p q) : TanglePresentation p q :=
  ⟨a, unframedEquiv a, tangleEquiv a, rfl, rfl⟩

def ofUnframed (x : boundaryTangles p q) : TanglePresentation p q :=
  ⟨x.tangle, x, tangleRepresentative x, rfl, rfl⟩

def ofBasedTangle (x : TangleWithEnds p q) : TanglePresentation p q :=
  ⟨tangleEquiv.symm x, unframedEquiv (tangleEquiv.symm x), x, rfl, tangleEquiv.apply_symm_apply _⟩

universe u

@[elab_as_elim]
def viaWay {motive : TanglePresentation p q → Sort u}
    (f : ∀ a, motive (ofWay a)) (x : TanglePresentation p q) :
    motive x :=
  (way_injective rfl : ofWay x.way = x) ▸ f x.way

@[elab_as_elim]
def viaUnframed {motive : TanglePresentation p q → Sort u}
    (f : ∀ a, motive (ofUnframed a)) (x : TanglePresentation p q) :
    motive x :=
  (unframed_injective rfl : ofUnframed x.unframed = x) ▸ f x.unframed

lemma plot {p q : ℝ → OrderedConfig} (x : ∀ t, TanglePresentation (p t) (q t)) :
    BoundedIsotopy (fun t => (x t).basedTangle) ↔ DecoratedTangleFamilyOn R univ
      (fun t => (x t).unframed) := by
  have h t : (x t).unframed = unframedEquiv (x t).way :=
    DecoratedTangle.unphased_ext (unframed_eq _)
  simp only [h, ← based_eq]
  exact boundedIsotopy_iff _

end TanglePresentation

structure MoviePresentation (K : BallOperations) (x y : TanglePresentation p q) where
  movie : CylinderMovie.Movie K x.unframed y.unframed
  basedMovie : BasedMovie x.basedTangle y.basedTangle
  represents : RepresentsMovie movie basedMovie

namespace MoviePresentation

variable {K : BallOperations} {x y z : TanglePresentation p q}

lemma movie_injective : Injective (@movie p q K x y) := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  rintro ⟨_, m, h⟩ ⟨_, n, g⟩ rfl
  cases h.inj g
  rfl

lemma take_injective : Injective (@basedMovie p q K x y) := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  rintro ⟨_, m, h⟩ ⟨_, n, g⟩ rfl
  cases h.eq_record.trans g.eq_record.symm
  rfl

def clearFilm (d : MoviePresentation K x y) : UnlabelledFilm K x.way y.way :=
  movieEquiv.symm (d.basedMovie.retype x.based_eq.symm y.based_eq.symm)

lemma movieEquiv_clear (d : MoviePresentation K x y) :
    movieEquiv d.clearFilm = d.basedMovie.retype x.based_eq.symm y.based_eq.symm :=
  movieEquiv.apply_symm_apply _

lemma clear_frame (d : MoviePresentation K x y) : d.movie.val.w = clearFrame d.clearFilm := by
  rw [d.represents.frame, ← movieEquiv_crop d.clearFilm, d.movieEquiv_clear]
  rfl

lemma of_take (K : BallOperations) {x y : TanglePresentation p q}
    (m : BasedMovie x.basedTangle y.basedTangle) :
    ∃ d : MoviePresentation K x y, d.basedMovie = m := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  exact ⟨⟨_, m, RepresentsMovie.full _ _⟩, rfl⟩

lemma of_movie (a : CylinderMovie.Movie K x.unframed y.unframed) (p : a.val.labeledGerms = []) :
    ∃ d : MoviePresentation K x y, d.movie = a := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  obtain ⟨_, h⟩ := RepresentsMovie.of_empty p
  exact ⟨⟨_, _, h⟩, rfl⟩

lemma of_clear (a : UnlabelledFilm K x.way y.way) :
    ∃ d : MoviePresentation K x y, d.clearFilm = a := by
  obtain ⟨d, h⟩ := of_take K ((movieEquiv a).retype x.based_eq y.based_eq)
  exact ⟨d, movieEquiv.injective (by rw [movieEquiv_clear, h]; rfl)⟩

lemma deform (a d : MoviePresentation K x y)
    (h : BallGerm.Motion .bare (ambientWeight (unframedBoundary p q).signature) a.movie.val
        d.movie.val) :
    Deform a.basedMovie.toMovie d.basedMovie.toMovie := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  exact a.represents.deform d.represents h

variable [HasMovieOperations]

def idle (K : BallOperations) (x : TanglePresentation p q) : MoviePresentation K x x :=
  ⟨_, _, RepresentsMovie.idle x.crop⟩

def splice (d : MoviePresentation K y z) (a : MoviePresentation K x y) : MoviePresentation K x z :=
  ⟨CylinderMovie.splice d.movie a.movie, a.basedMovie.cat d.basedMovie .mid, by
    induction x using TanglePresentation.viaUnframed
    induction y using TanglePresentation.viaUnframed
    induction z using TanglePresentation.viaUnframed
    exact a.represents.splice d.represents⟩

end MoviePresentation

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
