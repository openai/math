import OAI.Geometry.Skein.CylinderMovie.TangleEnds
import OAI.Geometry.Skein.SignedDisk.TangleCategory.BraidDiagram

/-!
Extending over the end collars identifies movies in the box with movies of based tangles.
-/

/-! Compact agreement criterion and collar extension. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open CylinderMovie

abbrev gap := range boxChart.map

lemma mem_gap {x : Space} :
    x ∈ gap ↔ x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2 ∈ openDisk := by
  constructor
  · rintro ⟨⟨y, x⟩, rfl⟩
    exact ⟨x.property, plateCoords_inDisk y⟩
  · rcases x with ⟨x, v⟩
    rintro ⟨h, k⟩
    obtain ⟨y, i⟩ := plateCoords_range.symm.subset k
    exact ⟨(y, ⟨x, h⟩), Prod.ext rfl i⟩

variable {p q : Boundary} {X Y Z W : BasedTangle p q}
variable {s r : ConormalField SpaceTime}

def AgreesOffCompact (s r : ConormalField SpaceTime) :=
  ∃ U, IsCompact U ∧ U ⊆ gap ∧ ∀ z ∉ U, ∀ t, s (t, z) = r (t, z)

lemma AgreesOffCompact.side (h : AgreesOffCompact s r) (b) :
    ∀ᶠ x in MovieMap.endFilter b, ∀ v, transpose s (x, v) = transpose r (x, v) := by
  obtain ⟨U, u, k, e⟩ := h
  have out : ∀ᶠ x in MovieMap.endFilter b, ∀ y, (x, y) ∉ U := by
    rcases U.eq_empty_or_nonempty with g|g
    · exact .of_forall fun _ _ => g.symm ▸ notMem_empty _

    obtain ⟨z, zU, m⟩ := u.exists_isMaxOn g
      ((continuous_const.mul continuous_fst).continuousOn (f := fun v => endpt b * v.1))
    obtain ⟨h₁, h₂⟩ := (mem_gap.mp (k zU)).1
    exact eventually_orderedSlices.mpr ⟨endpt b * z.1,by cases b <;> simp [endpt] <;> linarith,
      fun _ h _ i => (m i).not_gt h⟩
  filter_upwards [out] with x hx
  rintro ⟨t, y⟩
  exact congrArg (· ∘L swapTimeSpace) (e _ (hx y) t)

private lemma side_movieEquiv (m : BasedMovie X Y) (n : BasedMovie Z W) (b) :
    ∀ᶠ x in MovieMap.endFilter b, ∀ y t, m.field (t, x, y) = n.field (t, x, y) := by
  have k : restrict (transpose m.field) (endpt b) =
      restrict (transpose n.field) (endpt b) := by
    cases b
    · exact m.lhs.trans n.lhs.symm
    · exact m.rhs.trans n.rhs.symm
  filter_upwards [m.movieFamily.side.rays b, n.movieFamily.side.rays b] with x h i y t
  specialize h 0
  specialize i 0
  rw [k] at h
  exact congrArg (· ∘L swapTimeSpace) ((h (t, y)).trans (i (t, y)).symm)

lemma away_movieEquiv (m : BasedMovie X Y) (n : BasedMovie Z W) :
    AgreesOffCompact m.field n.field := by
  obtain ⟨U, u, wu, g⟩ :=
    BoundedInDisk.of_squares m.movieFamily (compactlyParametrized_const _) (fun _ => m.inDisk)
  obtain ⟨V, v, wv, j⟩ :=
    BoundedInDisk.of_squares n.movieFamily (compactlyParametrized_const _) (fun _ => n.inDisk)

  obtain ⟨a, la, ha⟩ := eventually_orderedSlices.mp (side_movieEquiv m n false)
  obtain ⟨b, lb, hb⟩ := eventually_orderedSlices.mp (side_movieEquiv m n true)
  refine ⟨Icc (-a) b ×ˢ (U ∪ V), isCompact_Icc.prod (u.union v), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨⟨h, k⟩, z⟩
    exact mem_gap.mpr ⟨⟨lt_of_lt_of_le (neg_lt_neg la) h, k.trans_lt lb⟩,
        z.elim (fun z => wu z) (fun z => wv z)⟩
  rintro ⟨x, y⟩ c t
  rcases lt_or_ge x (-a) with h|h
  · exact ha x (by simp [endpt]; linarith) y t
  rcases lt_or_ge b x with k|k
  · exact hb x (by simpa [endpt]) y t
  exact (not_not.mp (fun g' => c ⟨⟨h, k⟩, Or.inl (g 0 g')⟩) :
    m.field (t, x, y) = 0).trans (not_not.mp (fun j' => c ⟨⟨h, k⟩, Or.inr (j 0 j')⟩)).symm

structure Margin (X Y : BasedTangle p q) (s : ConormalField SpaceTime) : Prop where
  initial : ∀ᶠ t in MovieMap.endFilter false, IsProductAt s t X.field
  terminal : ∀ᶠ t in MovieMap.endFilter true, IsProductAt s t Y.field
  off : AgreesOffCompact s (productRegion X.field)

lemma margin (m : BasedMovie X Y) : Margin X Y m.field where
  initial := (m.movieFamily.productEnds.rays false).mono fun _ k =>
    (show restrict m.field (endpt false) = X.field from m.bottom) ▸ k 0

  terminal := (m.movieFamily.productEnds.rays true).mono fun _ k =>
    (show restrict m.field (endpt true) = Y.field from m.top_eq) ▸ k 0
  off := away_movieEquiv m X.still

lemma Margin.movieEquiv (h : Margin X Y s) (r : RegularField s) :
    ∃ m : BasedMovie X Y, m.field = s := by
  let n := X.still
  have side (b) :
      ∀ᶠ x in MovieMap.endFilter b, IsProductAt (transpose s) x (restrict (transpose n.field) (endpt b)) := by
    filter_upwards [h.off.side b, n.movieFamily.side.rays b] with x g k v
    exact (g v).trans (k 0 v)
  have w := (orderedSlices_here (side false)).eq.trans n.lhs
  have e := (orderedSlices_here (side true)).eq.trans n.rhs
  obtain ⟨U, u, i, j⟩ := h.off
  obtain ⟨V, v, k⟩ := n.movieFamily.uniformlyBounded
  have aux {t z} (m : (t, z) ∈ MovieMap.support s) : z ∈ U ∨ (t, z) ∈ MovieMap.support n.field :=
    or_iff_not_imp_left.mpr fun a b => m ((j z a t).trans b)
  have sq : MovieFamily (fun _ : ℝ => s) := by
    refine ⟨⟨r, _, (u.image continuous_snd).union v, fun _ => ?_⟩,
      ProductEnds.of_rays ?_, ProductEnds.of_rays ?_⟩
    · rintro ⟨t, z⟩ m
      exact (aux m).imp (mem_image_of_mem _) (fun a => k 0 a)
    · intro b
      cases b
      · exact refine_orderedSlices _ (h.initial.mono fun _ a _ => a)
      · exact refine_orderedSlices _ (h.terminal.mono fun _ a _ => a)
    · exact fun b => refine_orderedSlices _ ((side b).mono fun _ a _ => a)

  refine ⟨⟨⟨s, sq, ?_, ?_, (orderedSlices_here h.initial).eq, (orderedSlices_here h.terminal).eq⟩,
        w, e, ?_⟩, rfl⟩
  · rw [show left s = _ from w]
    exact p.ends.edge.via
  · rw [show right s = _ from e]
    exact q.ends.edge.via
  · rintro ⟨t, z⟩ m
    exact (aux m).elim (fun a => (mem_gap.mp (i a)).2) (fun a => n.inDisk a)

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open _root_.OAI.Geometry.Skein.FramedFamily hiding ModelSpace
open CylinderMovie

lemma CoordinateChart.emb {n} {M : OpenManifold n} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : CoordinateChart M E) :
    Topology.IsOpenEmbedding p.map := by
  have k : M.atlas.LocalDiffeo (vec E).atlas p.map := p.here
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun x => (p.smooth x).continuous)
    p.inj k.isOpenMap

lemma time_eq (t : OpenUnit) : filmTime.map t = 2*t.val-1 := rfl

lemma time_mem_band (t : OpenUnit) : filmTime.map t ∈ Band := by
  rw [time_eq]
  have h := t.prop.1
  have k := t.prop.2
  constructor <;> linarith

lemma time_surjective {t} (h : t ∈ Band) : t ∈ range filmTime.map := by
  obtain ⟨i, j⟩ := h
  refine ⟨⟨(t+1)/2, by constructor <;> linarith⟩, ?_⟩
  rw [time_eq]
  dsimp; linarith

lemma film_mem {t v} :
    (t, v) ∈ range movieChart.map ↔ t ∈ Band ∧ v ∈ gap := by
  constructor
  · rintro ⟨⟨y, x⟩, e⟩
    have ⟨rfl, rfl⟩ := Prod.mk.inj (show (filmTime.map x, boxChart.map y) = _ from e)
    exact ⟨time_mem_band _, mem_range_self _⟩
  · rintro ⟨g, ⟨y, rfl⟩⟩
    obtain ⟨x, rfl⟩ := time_surjective g
    exact ⟨(y, x), rfl⟩

lemma initialTick : Tendsto filmTime.map startFilter (MovieMap.endFilter false) := by
  intro S h
  obtain ⟨d, l, k⟩ := h
  refine eventually_startFilter.mpr ?_
  obtain ⟨e, g, r⟩ := exists_between (lt_min (show 0 < (1-d)/2 by linarith) zero_lt_one)
  refine ⟨⟨e, g, (lt_min_iff.mp r).2⟩, fun t m => k _ ?_⟩
  change t.val < e at m
  rw [time_eq]
  simp [endpt]; linarith [(lt_min_iff.mp r).1]

lemma terminalTick : Tendsto filmTime.map CylinderMovie.endFilter (MovieMap.endFilter true) := by
  intro S h
  obtain ⟨d, l, k⟩ := h
  refine eventually_endFilter.mpr ?_
  obtain ⟨e, r, g⟩ := exists_between (max_lt (show (d+1)/2 < 1 by linarith) zero_lt_one)
  refine ⟨⟨e, (max_lt_iff.mp r).2, g⟩, fun t m => k _ ?_⟩
  change e < t.val at m
  rw [time_eq]
  simp [endpt]; linarith [(max_lt_iff.mp r).1]

variable {p q : OrderedConfig} {a b : DiskTangle p q} {s r : ConormalField SpaceTime}

lemma crop_stay (a : DiskTangle p q) :
    movieChart.crop (productRegion (tangleEquiv a).field) = constantFrame a := by
  funext z
  rw [constantFrame_eq, CoordinateChart.crop_eq, ← strand_crop a, CoordinateChart.crop_eq]
  rfl

lemma inside_endCollars (h : Margin (tangleEquiv a) (tangleEquiv b) s) :
    TangleEnds a b (movieChart.crop s) where
  initialSlice := by
    rw [← crop_stay]
    filter_upwards [initialTick.eventually h.initial] with t k z
    rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]
    exact congrArg (transportConormal movieChart.tangentEquiv).symm (k (boxChart.map z))

  finalSlice := by
    rw [← crop_stay]
    filter_upwards [terminalTick.eventually h.terminal] with t k z
    rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]
    exact congrArg (transportConormal movieChart.tangentEquiv).symm (k (boxChart.map z))
  off := by
    rw [← crop_stay]
    obtain ⟨U, u, i, k⟩ := h.off
    have c : IsCompact (boxChart.map ⁻¹' U) := by
      rw [boxChart.emb.isEmbedding.isCompact_iff, image_preimage_eq_of_subset i]
      exact u
    filter_upwards [c.compl_mem_cocompact] with z m t
    rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq]
    exact congrArg (transportConormal movieChart.tangentEquiv).symm (k _ m (filmTime.map t))

lemma ray_le_initial {p : ℝ → Prop} (h : ∀ᶠ t in MovieMap.endFilter false, p t) {t : ℝ}
    (l : t ≤ -1) : p t := by
  obtain ⟨d, g, k⟩ := eventually_orderedSlices.mp h
  exact k _ (by simp [endpt]; linarith)

lemma ray_le_terminal {p : ℝ → Prop} (h : ∀ᶠ t in MovieMap.endFilter true, p t) {t : ℝ}
    (l : 1 ≤ t) : p t := by
  obtain ⟨d, g, k⟩ := eventually_orderedSlices.mp h
  exact k _ (by simp [endpt]; linarith)

lemma outside_unique (h : Margin (tangleEquiv a) (tangleEquiv b) s)
    (g : Margin (tangleEquiv a) (tangleEquiv b) r)
    (e : movieChart.crop s = movieChart.crop r) :
    s = r := by
  funext ⟨t, z⟩
  rcases le_or_gt t (-1) with l|l
  · exact (ray_le_initial h.initial l z).trans (ray_le_initial g.initial l z).symm

  rcases le_or_gt 1 t with k|k
  · exact (ray_le_terminal h.terminal k z).trans (ray_le_terminal g.terminal k z).symm
  by_cases m : z ∈ gap
  · obtain ⟨u, hu⟩ := film_mem.mpr ⟨⟨l, k⟩, m⟩
    rw [← hu]
    have j := congrFun e u
    rw [CoordinateChart.crop_eq, CoordinateChart.crop_eq] at j
    exact (transportConormal movieChart.tangentEquiv).symm.injective j
  obtain ⟨_, _, i, c⟩ := h.off
  obtain ⟨_, _, j, d⟩ := g.off
  exact (c _ (fun x => m (i x)) _).trans (d _ (fun x => m (j x)) _).symm

private lemma one_regular {s : ConormalField SpaceTime} :
    RegularField s ↔ ∀ z, RegularFrameAt (vec SpaceTime) (raw s) z := by
  rw [RegularField, reg_family]
  exact ⟨fun h z => (h ((0 : ℝ), z) trivial).slice trivial,
    fun h z _ => (h z.2).family⟩

lemma outside_regular (h : Margin (tangleEquiv a) (tangleEquiv b) s)
    (g : ∀ z, RegularFrameAt (Ambient Manifold.Collars.planeCylinder) (movieChart.crop s) z) :
    RegularField s := by
  have rose : RegularField (productRegion (tangleEquiv a).field) :=
    (tangleEquiv a).still.movieFamily.regularFamily
  have rose' : RegularField (productRegion (tangleEquiv b).field) :=
    (tangleEquiv b).still.movieFamily.regularFamily
  rw [one_regular] at rose rose' ⊢
  rintro ⟨t, z⟩
  rcases le_or_gt t (-1) with l|l
  · apply (rose _).congr
    filter_upwards [continuous_fst.continuousAt
      (x := ((t, z) : SpaceTime)) (ray_le_initial (orderedSlices_regularAt h.initial) l)] with y hy
    exact congrArg (TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp) (hy y.2).symm
  rcases le_or_gt 1 t with k|k
  · apply (rose' _).congr
    filter_upwards [continuous_fst.continuousAt
      (x := ((t, z) : SpaceTime)) (ray_le_terminal (orderedSlices_regularAt h.terminal) k)] with y hy
    exact congrArg (TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp) (hy y.2).symm
  by_cases m : z ∈ gap
  · obtain ⟨u, hu⟩ := film_mem.mpr ⟨⟨l, k⟩, m⟩
    rw [← hu]
    exact (movieChart.here _).regular_of_pullback (g u)
  apply (rose _).congr
  obtain ⟨_, u, i, e⟩ := h.off
  filter_upwards [continuous_snd.continuousAt (x := ((t, z) : SpaceTime))
    (u.isClosed.isOpen_compl.mem_nhds (fun z => m (i z)))] with y hy
  exact congrArg (TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp) (e _ hy _).symm

lemma unwind_endCollars {w : TangleCategory.Frame (Ambient Manifold.Collars.planeCylinder)}
    (h : TangleEnds a b w) :
    ∃ s, Margin (tangleEquiv a) (tangleEquiv b) s ∧ movieChart.crop s = w := by
  let f := productRegion (tangleEquiv a).field
  let g := productRegion (tangleEquiv b).field
  let spare : ConormalField SpaceTime := fun z => if 1 ≤ z.1 then g z else f z
  let s := extend movieChart.map (fun x => transportConormal movieChart.tangentEquiv (w x)) spare

  have eq : movieChart.crop s = w := by
    funext x
    rw [CoordinateChart.crop_eq]
    dsimp only [s]
    rw [movieChart.inj.extend_apply]
    exact (transportConormal movieChart.tangentEquiv).symm_apply_apply _
  have lock {v : ConormalField SpaceTime} (x) (e : w x = movieChart.crop v x) :
      s (movieChart.map x) = v (movieChart.map x) := by
    rw [← eq, CoordinateChart.crop_eq, CoordinateChart.crop_eq] at e
    exact (transportConormal movieChart.tangentEquiv).symm.injective e
  have dry {t z} (m : (t, z) ∉ range movieChart.map) :
      s (t, z) = if 1 ≤ t then g (t, z) else f (t, z) :=
    extend_apply' _ _ _ m
  obtain ⟨U, u, i, out⟩ := away_movieEquiv (tangleEquiv b).still (tangleEquiv a).still
  change ∀ z ∉ U, ∀ t, g (t, z) = f (t, z) at out
  refine ⟨s, ⟨?_, ?_, ?_⟩, eq⟩
  · obtain ⟨d, l⟩ := eventually_startFilter.mp h.initialSlice
    refine eventually_orderedSlices.mpr ⟨-(filmTime.map d),
      by linarith [(time_mem_band d).1],fun t dt z => ?_⟩
    have ht : t < filmTime.map d := by simp [endpt] at dt; exact dt
    change s (t, z) = f (t, z)
    by_cases m : (t, z) ∈ range movieChart.map
    · obtain ⟨⟨y, x⟩, e⟩ := m
      rw [← e]
      apply lock
      rw [← show filmTime.map x = t from congrArg Prod.fst e, time_eq, time_eq] at ht
      exact (l _ (show x.val < d.val by linarith) _).trans (congrFun (crop_stay a).symm _)
    rw [dry m, ite_eq_right ((ht.trans (time_mem_band d).2).not_ge)]
  · obtain ⟨d, l⟩ := eventually_endFilter.mp h.finalSlice
    refine eventually_orderedSlices.mpr ⟨filmTime.map d, (time_mem_band d).2, fun t dt z => ?_⟩
    have ht : filmTime.map d < t := by simpa [endpt] using dt
    change s (t, z) = g (t, z)
    by_cases m : (t, z) ∈ range movieChart.map
    · obtain ⟨⟨y, x⟩, e⟩ := m
      rw [← e]
      apply lock
      rw [← show filmTime.map x = t from congrArg Prod.fst e, time_eq, time_eq] at ht
      exact (l _ (show d.val < x.val by linarith) _).trans (congrFun (crop_stay b).symm _)
    rw [dry m]
    split
    · rfl
    · rename_i l
      exact (out _ (fun zU => m (film_mem.mpr
        ⟨⟨(time_mem_band d).1.trans ht, lt_of_not_ge l⟩, i zU⟩)) _).symm
  · obtain ⟨T, k, l⟩ := mem_cocompact.mp h.off
    refine ⟨_, u.union (k.image boxChart.emb.continuous),
      union_subset i (image_subset_range ..), fun z hz t => ?_⟩
    change s (t, z) = f (t, z)
    by_cases m : (t, z) ∈ range movieChart.map
    · obtain ⟨⟨y, x⟩, e⟩ := m
      rw [← e]
      apply lock

      have yT : y ∉ T := fun m =>
        hz (Or.inr ⟨y, m, congrArg Prod.snd e⟩)
      exact (l yT x).trans (congrFun (crop_stay a).symm _)
    rw [dry m, out _ (fun m => hz (Or.inl m)) t, ite_self]

variable {K : BallOperations}

lemma clear_from_movieEquiv (K : BallOperations) (m : BasedMovie (tangleEquiv a) (tangleEquiv b)) :
    ∃ d : TangleCategory.UnlabelledFilm K a b, clearFrame d = movieChart.crop m.field :=
  (clear_iff _ _ _ _).mpr
    ⟨movieChart.regular m.movieFamily.regularFamily, inside_endCollars (margin m)⟩

lemma movieEquiv_of_clear (d : TangleCategory.UnlabelledFilm K a b) :
    ∃ m : BasedMovie (tangleEquiv a) (tangleEquiv b), movieChart.crop m.field = clearFrame d := by
  obtain ⟨g, h⟩ := (clear_iff _ _ _ _).mp ⟨d, rfl⟩
  obtain ⟨s, H, e⟩ := unwind_endCollars h
  obtain ⟨m, rfl⟩ := H.movieEquiv (outside_regular H (e.symm ▸ g))
  exact ⟨m, e⟩

lemma movieEquiv_ext {m n : BasedMovie (tangleEquiv a) (tangleEquiv b)}
    (h : movieChart.crop m.field = movieChart.crop n.field) :
    m = n := BasedMovie.ext (outside_unique (margin m) (margin n) h)

def movieEquiv : TangleCategory.UnlabelledFilm K a b ≃ BasedMovie (tangleEquiv a) (tangleEquiv b) where
  toFun d := (movieEquiv_of_clear d).choose
  invFun m := (clear_from_movieEquiv K m).choose
  left_inv d := clear_ext ((clear_from_movieEquiv K _).choose_spec.trans (movieEquiv_of_clear d).choose_spec)
  right_inv m := movieEquiv_ext ((movieEquiv_of_clear _).choose_spec.trans (clear_from_movieEquiv K m).choose_spec)

lemma movieEquiv_crop (d : TangleCategory.UnlabelledFilm K a b) :
    movieChart.crop (movieEquiv d).field = clearFrame d := (movieEquiv_of_clear d).choose_spec

lemma movieEquiv_frame (d : TangleCategory.UnlabelledFilm K a b) (y : Manifold.Collars.DiskPoint) (x : Band)
    (t : OpenUnit) (vy vx vt) :
    (movieEquiv d).field (normalize t.val, x.val, plateCoords y) (twice vt, vx,
        TangleCategory.planeEquiv vy) =
      TangleCategory.planeEquiv (clearFrame d ((y, x), t) ((vy, vx), vt)) := by
  rw [← movieEquiv_crop d]
  exact (movieChart.crop_planeEquiv _ ((y, x), t) ((vy, vx), vt)).symm

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
