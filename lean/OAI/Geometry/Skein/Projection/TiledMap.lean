import OAI.Geometry.Skein.Projection.BoundaryColorings

/-!
Horizontal and vertical compositions assemble the maps of small rectangles. Refining the subdivision
preserves their equivalence class.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

lemma BoundaryStrands.append (h : BoundaryStrands W a b x A) (k : BoundaryStrands W b c x A)
    (u : a < b) (v : b < c) :
    BoundaryStrands W a c x A := by
 constructor
 · intro t d
   rw [←Icc_union_Icc_eq_Icc u.le v.le] at d
   exact d.elim (h.all t) (k.all t)
 rw [←Icc_union_Icc_eq_Icc u.le v.le]
 exact fun _ => (h.cont _).union_of_isClosed (k.cont _) isClosed_Icc isClosed_Icc

section
variable {u v w : Word A B}

lemma BoundaryReadings.vertical_comp (h : BoundaryReadings W a b l r u v)
    (k : BoundaryReadings W b c l r v w) :
    BoundaryReadings W a c l r u w :=
  ⟨h.time_lt.trans k.time_lt, h.west.append k.west h.time_lt k.time_lt,
      h.east.append k.east h.time_lt k.time_lt,
   h.south, k.north, h.bottom_transverse, k.top_transverse⟩

lemma rectangle_verticalSplit (W : FramedSurface) (a b c l r : ℝ)
    (u : a < b) (v : b < c) :
    W.rectangle a c l r = W.rectangle a b l r ∪ W.rectangle b c l r ∧
    W.rectangle a b l r ∩ W.rectangle b c l r = W.horizontalSide b l r := by
 constructor <;> ext <;> simp [FramedSurface.rectangle, FramedSurface.slab, FramedSurface.horizontalSide] <;> grind

namespace VerticalComposition
variable (p : BoundaryReadings W a b l r u v)
    (m : IsCompact (W.rectangle a b l r))
    (q : BoundaryReadings W b c l r v w)
    (n : IsCompact (W.rectangle b c l r))
   {i : u.basedComplex.IsolatedState} {k : w.basedComplex.IsolatedState}
     {j : v.basedComplex.IsolatedState}
include p q
lemma low : W.rectangle a b l r ⊆ W.rectangle a c l r := by
 rw [(rectangle_verticalSplit _ _ _ _ _ _ p.time_lt q.time_lt).1]
 exact subset_union_left

lemma high : W.rectangle b c l r ⊆ W.rectangle a c l r := by
 rw [(rectangle_verticalSplit _ _ _ _ _ _ p.time_lt q.time_lt).1]
 exact subset_union_right

lemma cut (h : ExtendsColors W a c l r u w f i k) :
   ∃j, ExtendsColors W a b l r u v f i j ∧ ExtendsColors W b c l r v w f j k := by
 obtain ⟨j, d⟩ := p.north.point (h.cont.mono (p.compact_north.trans (low p q)))
 exact ⟨j, ⟨h.cont.mono (low p q), h.bottom, d⟩, h.cont.mono (high p q), d, h.top⟩

include m n
lemma paste (d : ExtendsColors W a b l r u v f i j)
    (e : ExtendsColors W b c l r v w g j k) :
  ∃s, ExtendsColors W a c l r u w s i k ∧ EqOn s f (W.rectangle a b l r) ∧
    EqOn s g (W.rectangle b c l r) := by
  let z := rectangle_verticalSplit W a b c l r p.time_lt q.time_lt
  obtain ⟨u, h, x, y⟩ := glue_colorings m.isClosed n.isClosed d.cont e.cont
     (z.2.symm ▸ (d.top.full e.bottom (d.cont.mono p.compact_north) (e.cont.mono q.compact_south)).mp rfl)

  exact ⟨u, ⟨z.1 ▸ h, d.bottom.goes (x.symm.mono p.compact_south),
        e.top.goes (y.symm.mono q.compact_north)⟩, x, y⟩

lemma uniq
  (t : IsUniqueExtension W a c l r u w i k f)
  (d : ExtendsColors W a b l r u v f i j)
  (e : ExtendsColors W b c l r v w f j k) :
  IsUniqueExtension W a b l r u v i j f ∧ IsUniqueExtension W b c l r v w j k f ∧
  ∀ {l₀}, (∃g, ExtendsColors W a b l r u v g i l₀)→ (∃g, ExtendsColors W b c l r v w g l₀ k) → l₀ =
    j := by
 refine ⟨fun _ h => ?_, fun _ h => ?_, ?_⟩
 · obtain ⟨_, v, x, _⟩ := paste p m q n h e
   exact x.symm.trans ((t _ v).mono (low p q))
 · obtain ⟨_, v, _, x⟩ := paste p m q n d h
   exact x.symm.trans ((t _ v).mono (high p q))
 rintro j' ⟨g, v⟩ ⟨g', v'⟩
 obtain ⟨_, w, x, _⟩ := paste p m q n v v'
 have eq := x.symm.trans ((t _ w).mono (low p q))
 exact (v.top.full d.top (v.cont.mono p.compact_north) (d.cont.mono p.compact_north)).mpr
   (eq.mono p.compact_north)

end VerticalComposition

end

namespace RealizesMap
variable {p q : MovieMap A B}

lemma vertical_degree (h : RealizesMap W a b l r p) (k : RealizesMap W b c l r q) :
   EulerBound (W.rectangle a c l r) 3 (boundaryCard A B-(p.q+q.q)) := by
 let v := rectangle_verticalSplit W a b c l r h.time_lt k.time_lt
 rw [v.1]
 obtain ⟨e, w, z⟩ := h.north.post
 convert h.eulerCount.union k.eulerCount (v.2.symm ▸ w) using 1
 have := two_mul_boundaryCard p.target
 linarith

open VerticalComposition

lemma vertical_comp (h : RealizesMap W a b l r p) (k : RealizesMap W b c l r q) :
    RealizesMap W a c l r (p.vcomp q) := by
 have y := h.vertical_degree k
 obtain ⟨u, v, j, f, hf⟩ := p; obtain ⟨_, w, s, g, hg⟩ := q
 cases h.north.word_eq k.south

 rw [MovieMap.vcomp_mk]
 refine ⟨h.boundaryReadings.vertical_comp k.boundaryReadings, y, ?_, ?_, ?_⟩
 · intro i x e
   unfold coeff at e; dsimp only at e
   rw [BasedComplex.mul_isolated_entry hf hg] at e
   obtain ⟨i', _, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
   obtain ⟨_, p, _⟩ :=
     paste h.boundaryReadings h.eulerCount.compact k.boundaryReadings k.eulerCount.compact
      (h.support (by exact right_ne_zero_of_mul d)).choose_spec
      (k.support (by exact left_ne_zero_of_mul d)).choose_spec
   exact ⟨_, p⟩

 · intro i x z d e
   obtain ⟨j, p, q⟩ := VerticalComposition.cut h.boundaryReadings k.boundaryReadings d
   obtain ⟨r, s, l⟩ :=
     uniq h.boundaryReadings h.eulerCount.compact k.boundaryReadings k.eulerCount.compact e p q
   unfold coeff;dsimp only
   rw [BasedComplex.mul_isolated_entry hf hg, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
   · obtain ⟨m, t⟩ := h.unique_coeff p r
     obtain ⟨v, w⟩ := k.unique_coeff q s
     refine ⟨mul_ne_zero v m, ?_⟩
     rintro rfl rfl
     have a :=
       l ⟨_, h.boundaryReadings.extends_zero_colors⟩ ⟨_, k.boundaryReadings.extends_zero_colors⟩
     exact (congrArg₂ (·*·) (w a.symm rfl) (t rfl a.symm)).trans (one_mul _)
   intro i _ u
   by_contra e
   exact u (l (h.support (right_ne_zero_of_mul e)) (k.support (left_ne_zero_of_mul e)))
 intro i x g d
 obtain ⟨i', a, b⟩ := VerticalComposition.cut h.boundaryReadings k.boundaryReadings d
 exact (h.degree_eq a).trans (k.degree_eq b)

end RealizesMap

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

variable {u u' : Word A B} {v v' : Word B C}

abbrev leftState (i : (u.basedComplex⋆v.basedComplex).IsolatedState) :=
  u.basedComplex.fst v.basedComplex i

abbrev rightState (i : (u.basedComplex⋆v.basedComplex).IsolatedState) :=
  u.basedComplex.snd v.basedComplex i

variable {i : (u.basedComplex⋆v.basedComplex).IsolatedState}

lemma statePair_projections (i : (u.basedComplex⋆v.basedComplex).IsolatedState) :
    u.firstState v (concatState u v i).val = (leftState i).val ∧
    u.secondState v (concatState u v i).val = (rightState i).val := u.split_unique v
       ⟨middle_eq _, (toBoundaryColors _).injective (concatState_left i), colors_append ..⟩

lemma concatState_height (i : (u.basedComplex⋆v.basedComplex).IsolatedState) :
    homDegree (u.cat v) (concatState u v i) = homDegree u (leftState i)+homDegree v
      (rightState i) := by
 have h :=
   Lee.Complexes.ChainComplex.hom_support (u.concatEquiv v).basedEquiv.homotopyEquiv.forward_mem
     ((u.concatEquiv v).basedEquiv.nonzero i)
 exact h.height.trans (zero_add _)

lemma concatState_start (h : concatState u v i = (u.cat v).basedComplex.baseState) :
   leftState i = u.basedComplex.baseState ∧ rightState i = v.basedComplex.baseState := by
 have j : i = (u.basedComplex⋆v.basedComplex).baseState :=
   (concatState ..).injective (h.trans (u.concatEquiv v).basedEquiv.map_baseState.symm)
 rw [j]
 exact ⟨BasedComplex.fst_glue .., BasedComplex.snd_glue ..⟩

lemma FramedSurface.timeTransverse.across (d : W.timeTransverse t l x) (e : W.timeTransverse t x r)
    (u : l < x) (v : x < r) :
    W.timeTransverse t l r := by
 unfold FramedSurface.timeTransverse; rw [←Icc_union_Icc_eq_Icc u.le v.le]
 exact fun y m h => h.elim (d _ m) (e _ m)

lemma BoundaryReadings.horizontal_comp (p : BoundaryReadings W a b l x u u')
    (q : BoundaryReadings W a b x r v v') :
    BoundaryReadings W a b l r (u.cat v) (u'.cat v') :=
  ⟨p.time_lt, p.west, q.east, ReadsMovie.append p.south q.south, ReadsMovie.append p.north q.north,
   p.bottom_transverse.across q.bottom_transverse p.wide q.wide, p.top_transverse.across q.top_transverse p.wide q.wide⟩

lemma rectangle_horizontalSplit (W : FramedSurface) (a b l x r : ℝ) (u : l < x) (v : x < r) :
    W.rectangle a b l r = W.rectangle a b l x ∪ W.rectangle a b x r ∧
    W.rectangle a b l x ∩ W.rectangle a b x r = W.verticalSide a b x := by
 constructor <;> ext <;> simp [FramedSurface.rectangle, FramedSurface.slab, FramedSurface.verticalSide] <;> grind

namespace HorizontalComposition
variable (p : BoundaryReadings W a b l x u u')
    (m : IsCompact (W.rectangle a b l x))
    (q : BoundaryReadings W a b x r v v')
    (n : IsCompact (W.rectangle a b x r))
    {j : (u'.basedComplex⋆v'.basedComplex).IsolatedState}
include p q
lemma low : W.rectangle a b l x ⊆ W.rectangle a b l r := by
 rw [(rectangle_horizontalSplit _ _ _ _ _ _ p.wide q.wide).1]
 exact subset_union_left

lemma high : W.rectangle a b x r ⊆ W.rectangle a b l r := by
 rw [(rectangle_horizontalSplit _ _ _ _ _ _ p.wide q.wide).1]
 exact subset_union_right

lemma cut (h : ExtendsColors W a b l r (u.cat v) (u'.cat v') f (concatState u v i)
      (concatState u' v' j)) :
    ExtendsColors W a b l x u u' f (leftState i) (leftState j) ∧ ExtendsColors W a b x r v v' f
      (rightState i) (rightState j) := by
  let s := ((ColoredReading.append_iff i p.south q.south
      (continuousOn_band (p.horizontal_comp q).wide.le (h.cont.mono (p.horizontal_comp q).compact_south))).mp h.bottom)
  let t := ((ColoredReading.append_iff j p.north q.north
      (continuousOn_band (p.horizontal_comp q).wide.le (h.cont.mono (p.horizontal_comp q).compact_north))).mp h.top)
  exact ⟨⟨h.cont.mono (low p q), s.1, t.1⟩, h.cont.mono (high p q), s.2, t.2⟩

include m n
lemma paste (d : ExtendsColors W a b l x u u' f (leftState i) (leftState j))
    (e : ExtendsColors W a b x r v v' g (rightState i) (rightState j)) :
  ∃s, ExtendsColors W a b l r (u.cat v) (u'.cat v') s (concatState u v i) (concatState u' v' j) ∧
       EqOn s f (W.rectangle a b l x) ∧ EqOn s g (W.rectangle a b x r) := by
  let z := rectangle_horizontalSplit W a b l x r p.wide q.wide
  have y :=
    p.east.agree_on_side p.start_mem (((ColoredReading.right d.bottom).symm.trans
          (congrArg (toBoundaryColors _) (BasedComplex.middle_colors_eq _ _ i))).trans e.bottom.2)
      (d.cont.mono p.compact_east) (e.cont.mono q.compact_west)
  obtain ⟨u, h, x, y⟩ := glue_colorings m.isClosed n.isClosed d.cont e.cont (z.2.symm ▸ y)

  exact ⟨u, ⟨z.1 ▸ h,
    ColoredReading.append i (d.bottom.goes (x.symm.mono p.compact_south)) (e.bottom.goes (y.symm.mono q.compact_south)),
    ColoredReading.append j (d.top.goes (x.symm.mono p.compact_north)) (e.top.goes (y.symm.mono q.compact_north))⟩, x, y⟩

lemma uniq
  (t : IsUniqueExtension W a b l r (u.cat v) (u'.cat v') (concatState u v i)
      (concatState u' v' j) f)
  (d : ExtendsColors W a b l x u u' f (leftState i) (leftState j))
  (e : ExtendsColors W a b x r v v' f (rightState i) (rightState j)) :
  IsUniqueExtension W a b l x u u' (leftState i) (leftState j) f ∧ IsUniqueExtension W a b x r v v'
    (rightState i) (rightState j) f := by
 refine ⟨fun _ h => ?_, fun _ h => ?_⟩
 · obtain ⟨_, v, x, _⟩ := paste p m q n h e
   exact x.symm.trans ((t _ v).mono (low p q))
 obtain ⟨_, v, _, x⟩ := paste p m q n d h
 exact x.symm.trans ((t _ v).mono (high p q))

end HorizontalComposition

variable {p : MovieMap A B} {q : MovieMap B C}

lemma coeff_horizontal (i : (p.source.basedComplex⋆q.source.basedComplex).IsolatedState)
    (j : (p.target.basedComplex⋆q.target.basedComplex).IsolatedState) :
  coeff (p.horizontalComp q) (concatState p.source q.source i) (concatState p.target q.target j) =
    coeff p (leftState i) (leftState j)*coeff q (rightState i) (rightState j) := by
 unfold coeff
 rw [MovieMap.horizontal_apply, (statePair_projections i).1, (statePair_projections j).1,
     (statePair_projections i).2, (statePair_projections j).2]

lemma RealizesMap.horizontal_comp (h : RealizesMap W a b l x p) (k : RealizesMap W a b x r q) :
    RealizesMap W a b l r (p.horizontalComp q) := by
 let m := rectangle_horizontalSplit W a b l x r h.wide k.wide
 refine ⟨h.boundaryReadings.horizontal_comp k.boundaryReadings, ?_, ?_, ?_, ?_⟩
 · rw [m.1]
   convert h.eulerCount.union k.eulerCount (m.2 ▸ h.east.eulerCount h.time_lt) using 1
   dsimp only [MovieMap.horizontalComp]
   linarith [two_mul_boundaryCard p.source, two_mul_boundaryCard q.source, two_mul_boundaryCard (p.source.cat q.source)]
 · rintro i₀ j₀
   obtain ⟨i, rfl⟩ := (concatState p.source q.source).surjective i₀
   obtain ⟨j, rfl⟩ := (concatState p.target q.target).surjective j₀
   rw [coeff_horizontal]
   intro d
   obtain ⟨_, g, _⟩ :=
     HorizontalComposition.paste h.boundaryReadings h.eulerCount.compact k.boundaryReadings
       k.eulerCount.compact
     (h.support (left_ne_zero_of_mul d)).choose_spec
     (k.support (right_ne_zero_of_mul d)).choose_spec
   exact ⟨_, g⟩

 · rintro i₀ j₀
   obtain ⟨i, rfl⟩ := (concatState p.source q.source).surjective i₀
   obtain ⟨j, rfl⟩ := (concatState p.target q.target).surjective j₀
   intro f d e
   rw [coeff_horizontal]
   obtain ⟨z, w⟩ := HorizontalComposition.cut h.boundaryReadings k.boundaryReadings d
   obtain ⟨s, t⟩ :=
     HorizontalComposition.uniq h.boundaryReadings h.eulerCount.compact k.boundaryReadings
       k.eulerCount.compact e z w
   exact ⟨mul_ne_zero (h.unique_coeff z s).1 (k.unique_coeff w t).1, fun x y =>
     by rw [(h.unique_coeff z s).2 (concatState_start x).1 (concatState_start y).1,
        (k.unique_coeff w t).2 (concatState_start x).2 (concatState_start y).2, one_mul]⟩
 rintro i₀ j₀
 obtain ⟨i, rfl⟩ := (concatState p.source q.source).surjective i₀
 obtain ⟨j, rfl⟩ := (concatState p.target q.target).surjective j₀
 intro f d
 obtain ⟨z, w⟩ := HorizontalComposition.cut h.boundaryReadings k.boundaryReadings d
 exact (concatState_height i).trans ((congrArg₂ (·+·) (h.degree_eq z) (k.degree_eq w)).trans
     (concatState_height j).symm)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

lemma RegularSlice.locally_coloredSlice (u : RegularSlice σ t₀ t)
     (o : (σ t₀).genericOn t l r)
     {g h}(k : OrderedFiber ((σ t₀).slice t).curve l A g)
     (j : OrderedFiber ((σ t₀).slice t).curve r B h)
     (b : l < r)
     (f : J×SpaceTime→Bool)
     (v : ∀w ∈ (σ t₀).horizontalSide t l r, ContinuousAt f (t₀, w)) :
     ∃(x : Word A B) (i : x.basedComplex.IsolatedState),
       ∀ᶠ z : J×ℝ in 𝓝 (t₀, t), ColoredSlice (σ z.1) z.2 l r x (fun y => f (z.1, y)) i := by
  obtain ⟨_, _, x, i, d⟩ := stable_coloredReading (p := (t₀, t)) (curves (framedSlices σ)) b
    (show RegularFiber ((σ t₀).slice t).curve l from ⟨_, _, k⟩)
    (show RegularFiber ((σ t₀).slice t).curve r from ⟨_, _, j⟩)
    (fun x h => (u.genericFiberAt x (o _ h)).generic_event)
    (fun z => f (z.1.1, z.1.2, z.2))
    (fun w h => (v (t, w) ((mem_horizontalSide_iff b.le).mp h)).comp (f := fun y : (J×ℝ)×Space => (y.1.1, y.1.2, y.2))
      (continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk continuousAt_snd)))
  cases k.boundary_eq d.self_of_nhds.1.ends.2.1.choose_spec
  cases j.boundary_eq d.self_of_nhds.1.ends.2.2.choose_spec
  exact ⟨_, _, d⟩

variable {u v : Word A B}

lemma eventually_coloredSlice
    (u' : RegularSlice σ t₀ t) (d : (σ t₀).genericOn t l r) (k : HorizontalReading (σ t₀) t l r u)
    (h : ∀w ∈ (σ t₀).horizontalSide t l r, ContinuousAt f w) :
     ∃ i, ∀ᶠ q in 𝓝 t₀, ColoredSlice (σ q) t l r u f i := by
  obtain ⟨_, _, g⟩ :=
    u'.locally_coloredSlice d k.ends.2.1.choose_spec k.ends.2.2.choose_spec k.ends.1
      (f∘Prod.snd) (fun w d => (h _ d).comp continuousAt_snd)
  cases k.word_eq g.self_of_nhds.1
  exact ⟨_, (continuousAt_id.prodMk continuousAt_const).eventually g⟩

lemma eventually_horizontalReading
    (u' : RegularSlice σ t₀ t) (d : (σ t₀).genericOn t l r) (k : HorizontalReading (σ t₀) t l r u) :
      ∀ᶠ q in 𝓝 t₀, HorizontalReading (σ q) t l r u :=
    (eventually_coloredSlice (f := zeroSurfaceColor) u' d k
        (fun _ _ => continuousAt_const)).choose_spec.mono fun _ h => h.1.read

lemma BoundaryReadings.eventually_boundaryReadings
    (p : BoundaryReadings (σ t₀) a b l r u v) (h : RegularSlab σ t₀ a b)
    (s : (σ t₀).genericOn a l r) (n : (σ t₀).genericOn b l r) :
     ∀ᶠ q in 𝓝 t₀, BoundaryReadings (σ q) a b l r u v := by
 obtain ⟨_, e⟩ := h.exists_boundaryStrands p.time_lt.le p.regularBoundary.left
 obtain ⟨_, e'⟩ := h.exists_boundaryStrands p.time_lt.le p.regularBoundary.right
 cases (p.west.all _ p.start_mem).boundary_eq (e.self_of_nhds.all _ p.start_mem)
 cases (p.east.all _ p.start_mem).boundary_eq (e'.self_of_nhds.all _ p.start_mem)
 filter_upwards [e, e', eventually_horizontalReading (h _ p.start_mem) s p.south,
     eventually_horizontalReading (h _ p.end_mem) n p.north,
     (h _ p.start_mem).eventually_timeTransverse p.bottom_transverse, (h _ p.end_mem).eventually_timeTransverse p.top_transverse] with _ a b c d e f
 exact ⟨p.time_lt, a, b, c, d, e, f⟩

abbrev extendsPair (W : FramedSurface) a b l r (u v : Word A B) i j :=
  ∃f, ExtendsColors W a b l r u v f i j

lemma extendsPair_iff {D : Set SurfaceColoring} {k : D→u.basedComplex.IsolatedState}
    {j : D→v.basedComplex.IsolatedState}
   (e : BoundaryReadings W a b l r u v)
   (h : ∀d : D, ExtendsColors W a b l r u v d.1 (k d) (j d))
   (y : ∀f, ContinuousOn f (W.rectangle a b l r) → ∃g ∈ D, EqOn f g (W.rectangle a b l r)) :
   ∀i w, extendsPair W a b l r u v i w ↔ ∃d, i = k d ∧ w = j d := by
 intro i w
 refine ⟨?_, by rintro ⟨d, rfl, rfl⟩;exact ⟨_, h _⟩⟩
 rintro ⟨f, m⟩
 obtain ⟨d, s, b⟩ := y f m.cont
 exact ⟨⟨d, s⟩, (e.states_eq_iff_agree_boundary (m.cont.mono sdiff_subset)
       ((h _).cont.mono sdiff_subset)
   m.bottom m.top (h _).bottom (h _).top).mpr (b.mono sdiff_subset)⟩

lemma BoundaryReadings.eventually_extendsPair_eq
    (p : BoundaryReadings (σ t₀) a b l r u v) (h : RegularSlab σ t₀ a b)
    (s : (σ t₀).genericOn a l r) (n : (σ t₀).genericOn b l r)
    (t : AdmitsProjection (σ t₀) a b l r) :
     ∀ᶠ q in 𝓝 t₀, extendsPair (σ q) a b l r u v = extendsPair (σ t₀) a b l r u v := by
 obtain ⟨D, f, c, g⟩ := finite_color_representatives h p.regularBoundary t

 choose k x using fun d : D => eventually_coloredSlice (f := d.1) (h _ p.start_mem) s p.south
      (fun w i => c _ d.2 _ (p.compact_south i))
 choose j y using fun d : D => eventually_coloredSlice (f := d.1) (h _ p.end_mem) n p.north
      (fun w i => c _ d.2 _ (p.compact_north i))
 let := f.fintype
 have a : ∀ᶠ q in 𝓝 t₀, ∀i w, extendsPair (σ q) a b l r u v i w ↔ ∃d, i = k d ∧ w = j d := by
   filter_upwards [p.eventually_boundaryReadings h s n, g, eventually_all.mpr x,
       eventually_all.mpr y] with _ e b v t
   exact extendsPair_iff e (fun d => ⟨b.1 _ d.2, v d, t d⟩) b.2
 exact a.mono fun _ d => funext fun i => funext fun w => propext
   ((d i w).trans (a.self_of_nhds i w).symm)

lemma euler_eq
    {W' : FramedSurface}
    (e : BoundaryReadings W a b l r u v) (e' : BoundaryReadings W' a b l r u v)
    (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
    (n : RectangleEulerCount (W'.rectangle a b l r) (W'.border a b l r))
    (d : extendsPair W' a b l r u v = extendsPair W a b l r u v) :
    χ (W.rectangle a b l r) = χ (W'.rectangle a b l r) := by

  have k : Function.Injective (fun n : ℕ => (2 : ℕ)^n) :=
      (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective
  have h := Fintype.card_congr (Equiv.subtypeEquivRight
    (show ∀x, colorRelation W a b l r u v x ↔ colorRelation W' a b l r u v x from fun x =>
       (iff_of_eq (congrFun (congrFun d.symm x.val.1) x.val.2))))
  rw [e.card_colorRelation m, e'.card_colorRelation n] at h
  rw [m.1.euler_eq, n.1.euler_eq, k h, k ((e.border_card m).symm.trans (e'.border_card n))]

lemma RealizesMap.of_same_colors
    {z : MovieMap A B} {W' : FramedSurface}
    (p : RealizesMap W a b l r z) (e : BoundaryReadings W' a b l r z.source z.target)
    (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
    (n : RectangleEulerCount (W'.rectangle a b l r) (W'.border a b l r))
    (d : extendsPair W' a b l r z.source z.target = extendsPair W a b l r z.source z.target) :
    RealizesMap W' a b l r z := by
  refine ⟨e, ⟨n.1.compact, (n.1.weaken (show 2 ≤ 3 by omega)).finiteBelow,
        (euler_eq p.boundaryReadings e m n d).symm.trans p.eulerCount.euler_eq⟩, ?_, ?_, ?_⟩
  · intro i j h;exact (congrFun (congrFun d i) j).mpr (p.support h)
  · intro i j f h _
    obtain ⟨_, g⟩ := (congrFun (congrFun d i) j).mp ⟨_, h⟩
    exact p.unique_coeff g fun _ k => p.boundaryReadings.uniqueExtension m _ _ _ _ k g

  intro i j f h
  obtain ⟨_, g⟩ := (congrFun (congrFun d i) j).mp ⟨_, h⟩
  exact p.degree_eq g

lemma RealizesMap.eventually_realizesMap
    {z : MovieMap A B}
    (p : RealizesMap (σ t₀) a b l r z)
    (h : RegularSlab σ t₀ a b)
    (t : AdmitsProjection (σ t₀) a b l r)
    (s : (σ t₀).genericOn a l r) (n : (σ t₀).genericOn b l r) :
    ∀ᶠ q in 𝓝 t₀, RegularSlab σ q a b → RealizesMap (σ q) a b l r z ∧ AdmitsProjection
      (σ q) a b l r := by
   filter_upwards [eventually_thin h t, p.boundaryReadings.eventually_boundaryReadings h s n,
       p.boundaryReadings.eventually_extendsPair_eq h s n t] with q b e g a
   exact ⟨p.of_same_colors e (rectangleEulerCount h p.boundaryReadings.regularBoundary t
         p.boundaryReadings.eulerCount_boundary) (rectangleEulerCount a e.regularBoundary b
         e.eulerCount_boundary) g, b⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

section
omit [FiniteDimensional ℝ J]
variable {a' b' l' r' : ℝ}

lemma RegularSlab.part (k : RegularSlab σ t₀ a b) (m : a ≤ a') (n : b' ≤ b) :
    RegularSlab σ t₀ a' b' := fun _ h => k _ (Icc_subset_Icc m n h)

lemma AdmitsProjection.part (k : AdmitsProjection W a b l r) (m : a ≤ a') (n : b' ≤ b) (z : l ≤ l')
    (w : r' ≤ r) :
    AdmitsProjection W a' b' l' r' := by
 obtain ⟨s, t⟩ := k
 have h : cube a' b' l' r' ⊆ cube a b l r :=
   fun _ h => ⟨Icc_subset_Icc m n h.1, Icc_subset_Icc z w h.2⟩
 exact ⟨s, (fun u v => t.1 u ⟨v.1, h v.2⟩), t.2.mono (inter_subset_inter_right _ h)⟩

end

inductive TiledMap (strong : Bool) (W : FramedSurface) :
    ℝ→ℝ→ℝ→ℝ→{A B : OrientedBoundary} → MovieMap A B→Prop where
 | single {a b l r:ℝ} {A B:OrientedBoundary} {p:MovieMap A B} (v:RealizesMap W a b l r p)
    (zone : AdmitsProjection W a b l r) (open_ : strong = true → W.genericOn a l r ∧ W.genericOn b l r) :
      TiledMap strong W a b l r p
 | v {a b t l r:ℝ} {A B:OrientedBoundary} {p q:MovieMap A B} (i:TiledMap strong W a t l r p) (j:TiledMap strong W t b l r q):
     TiledMap strong W a b l r (p.vcomp q)

 | row {a b l r x:ℝ} {A B C:OrientedBoundary} {p:MovieMap A B} {q:MovieMap B C} (i:TiledMap strong W a b l x p) (j:TiledMap strong W a b x r q):
     TiledMap strong W a b l r (p.horizontalComp q)
 | eqv {a b l r:ℝ} {A B:OrientedBoundary} {p q:MovieMap A B} (i:TiledMap strong W a b l r p) (h:p.Homotopic q):
      TiledMap strong W a b l r q

namespace TiledMap
variable {d : Bool} {p : MovieMap A B}

lemma realizesMap (h : TiledMap d W a b l r p) : RealizesMap W a b l r p := by
 induction h with
 | single v=>exact v
 | v _ _ i j=>exact i.vertical_comp j
 | row _ _ i j=>exact i.horizontal_comp j
 | eqv _ u i=>exact i.transport u

lemma weak (h : TiledMap d W a b l r p) : TiledMap false W a b l r p := by
 induction h with
 | single v t _=>exact .single v t (by simp)
 | v _ _ i j=>exact i.v j
 | row _ _ i j=>exact i.row j
 | eqv _ u i=> exact i.eqv u

abbrev boundaryReadings (h : TiledMap d W a b l r p) := h.realizesMap.boundaryReadings

lemma lt (h : TiledMap d W a b l r p) : a < b := h.realizesMap.time_lt

lemma wide (h : TiledMap d W a b l r p) : l < r := h.realizesMap.wide

lemma locally_constant (h : TiledMap true (σ t₀) a b l r p) (k : RegularSlab σ t₀ a b) :
   ∀ᶠ q in 𝓝 t₀, RegularSlab σ q a b → TiledMap false (σ q) a b l r p := by
 induction h with
 | single v t g=> exact (v.eventually_realizesMap k t (g rfl).1 (g rfl).2).mono fun _ h k=>.single (h k).1 (h k).2 (by simp)
 | eqv _ u i=> exact (i k).mono fun _ h k=>(h k).eqv u
 | row _ _ i j=> exact ((i k).and (j k)).mono fun _ h k=>(h.1 k).row (h.2 k)
 | v s t i j=>exact ((i (k.part le_rfl t.lt.le)).and (j (k.part s.lt.le le_rfl))).mono fun _ h k=>(h.1 (k.part le_rfl t.lt.le)).v (h.2 (k.part s.lt.le le_rfl))

theorem exists_single {u v : Word A B}
   (e : BoundaryReadings (σ t₀) a b l r u v) (mh : AdmitsProjection (σ t₀) a b l r)
     (k : RegularSlab σ t₀ a b)
   (g : d = true → (σ t₀).genericOn a l r ∧ (σ t₀).genericOn b l r) :
    ∃p : MovieMap A B, p.source = u ∧ p.target = v ∧ TiledMap d (σ t₀) a b l r p := by
   obtain ⟨_, x, y, z⟩ :=
     e.exists_realizingMap (rectangleEulerCount k e.regularBoundary mh e.eulerCount_boundary) mh
   exact ⟨_, x, y, .single z mh g⟩

end TiledMap

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t₀ : J}
variable {W : FramedSurface} {a b l r x c t : ℝ} {A B C : OrientedBoundary} {f g : SurfaceColoring}

section aux
variable {a' b' l' r' : ℝ}

lemma FramedSurface.timeTransverse.part (k : W.timeTransverse t l r) (u : l ≤ l') (v : r' ≤ r) :
    W.timeTransverse t l' r' :=
  fun _ h j => k _ h (Icc_subset_Icc u v j)

lemma FramedSurface.genericOn.part (k : W.genericOn t l r) (u : l ≤ l') (v : r' ≤ r) :
    W.genericOn t l' r' :=
  fun x e => k x (Icc_subset_Icc u v e)

lemma BoundaryStrands.restrict (k : BoundaryStrands W a b x A) (u : a ≤ a') (v : b' ≤ b) :
    BoundaryStrands W a' b' x A :=
  ⟨fun t m => k.all t (Icc_subset_Icc u v m), fun _ => (k.cont _).mono (Icc_subset_Icc u v)⟩

lemma BoundaryStrands.boundary_eq (h : BoundaryStrands W a b x A) (k : BoundaryStrands W a b x B)
    (m : a ≤ b) :
    A = B :=
  (h.all _ (left_mem_Icc.mpr m)).boundary_eq (k.all _ (left_mem_Icc.mpr m))

variable {w : Word A C}

lemma HorizontalReading.split (h : HorizontalReading W t l r w)
   (u : l < x) (v : x < r) {d}
   (s : OrderedFiber (W.slice t).curve x B d) : ∃m : Word A B, ∃n : Word B C,
     HorizontalReading W t l x m ∧ HorizontalReading W t x r n ∧ w = m.cat n := by
 obtain ⟨_, p, q, e, j, f, g, x, _⟩ := ReadsStates.split h continuousOn_const u v ⟨_, _, s⟩
 cases s.boundary_eq f.ends.2.2.choose_spec
 exact ⟨_, _, f.read, g.read, x⟩

lemma RealizesMap.split_horizontal {p : MovieMap A C} (m : RealizesMap W a b l r p)
    (z : BoundaryStrands W a b x B)
    (u : l < x) (v : x < r) :
    ∃ (d f : Word A B) (g h : Word B C),
      BoundaryReadings W a b l x d f ∧ BoundaryReadings W a b x r g h := by
 obtain ⟨_, _, d, g, _⟩ := m.south.split u v (z.all _ m.boundaryReadings.start_mem)
 obtain ⟨_, _, f, h, _⟩ := m.north.split u v (z.all _ m.boundaryReadings.end_mem)
 exact ⟨_, _, _, _, ⟨m.time_lt, m.west, z, d, f, m.bottom_transverse.part le_rfl v.le,
       m.top_transverse.part le_rfl v.le⟩,
   ⟨m.time_lt, z, m.east, g, h, m.bottom_transverse.part u.le le_rfl, m.top_transverse.part u.le le_rfl⟩⟩

end aux

namespace TiledMap
variable {d d' : Bool} {p p' : MovieMap A B}

lemma boundaries_match (h : TiledMap d W a t l r p) (j : TiledMap d' W t b l r p') :
    p.target = p'.source :=
   h.realizesMap.north.word_eq j.realizesMap.south

theorem split_horizontal {p : MovieMap A C}
    (j : TiledMap false (σ t₀) a b l r p) (z : BoundaryStrands (σ t₀) a b x B)
    (u : l < x) (v : x < r) (h : RegularSlab σ t₀ a b) :
   ∃ (w : MovieMap A B) (e : MovieMap B C),
      TiledMap false (σ t₀) a b l x w ∧
      TiledMap false (σ t₀) a b x r e ∧
      (w.horizontalComp e).Homotopic p := by
 induction j with

 | single m n _=>
   obtain ⟨d, f, g, k, w, e⟩ := m.split_horizontal z u v
   obtain ⟨_, _, _, a⟩ :=
     exists_single (d := false) w (n.part le_rfl le_rfl le_rfl v.le) h (by simp)
   obtain ⟨_, _, _, b⟩ :=
     exists_single (d := false) e (n.part le_rfl le_rfl u.le le_rfl) h (by simp)
   exact ⟨_, _, a, b, (a.row b).realizesMap.equivalent m
       (rectangleEulerCount h m.boundaryReadings.regularBoundary n
         m.boundaryReadings.eulerCount_boundary) n⟩
 | eqv j p ih=>
   obtain ⟨_, _, a, b, y⟩ := ih z u v h
   exact ⟨_, _, a, b, y.trans p⟩
 | v i j k n=>
   obtain ⟨_, _, w, e, g⟩ := k (z.restrict le_rfl j.lt.le) u v (h.part le_rfl j.lt.le)
   obtain ⟨_, _, w', e', g'⟩ := n (z.restrict i.lt.le le_rfl) u v (h.part i.lt.le le_rfl)
   refine ⟨_, _, w.v w', e.v e', ?_⟩
   rw [←MovieMap.interchange (w.boundaries_match w') (e.boundaries_match e')]
   exact g.vertical g' ((w.row e).boundaries_match (w'.row e'))
 | @row a b l r y _ _ _ p q i j k n=>
   obtain t|t|t:=lt_trichotomy x y

   · obtain ⟨_, _, w, e, g⟩ := k z u t h
     exact ⟨_, _, w, e.row j, (MovieMap.horizontal_assoc .. ▸ MovieMap.congr g (.refl _))⟩
   · cases t
     cases z.boundary_eq i.realizesMap.east i.lt.le
     exact ⟨_, _, i, j, .refl _⟩
   obtain ⟨_, _, w, e, g⟩ := n z t v h
   exact ⟨_, _, i.row w, e, ((MovieMap.horizontal_assoc ..).symm ▸ MovieMap.congr (.refl _) g)⟩

theorem split_vertical
    (j : TiledMap false (σ t₀) a b l r p) {w : Word A B} (z : HorizontalReading (σ t₀) t l r w)
    (y : (σ t₀).timeTransverse t l r) (u : a < t) (v : t < b) (h : RegularSlab σ t₀ a b) :
   ∃k n : MovieMap A B,
      TiledMap false (σ t₀) a t l r k ∧
      TiledMap false (σ t₀) t b l r n ∧
      (k.vcomp n).Homotopic p := by
 induction j with
 | single m n _=>
   obtain ⟨_, _, _, a⟩ := exists_single (d := false)
      ⟨u, m.west.restrict le_rfl v.le, m.east.restrict le_rfl v.le, m.south, z, m.bottom_transverse, y⟩
      (n.part le_rfl v.le le_rfl le_rfl) (h.part le_rfl v.le) (by simp)
   obtain ⟨_, _, _, b⟩ := exists_single (d := false)
     ⟨v, m.west.restrict u.le le_rfl, m.east.restrict u.le le_rfl, z, m.north, y, m.top_transverse⟩
     (n.part u.le le_rfl le_rfl le_rfl) (h.part u.le le_rfl) (by simp)
   exact ⟨_, _, a, b, (a.v b).realizesMap.equivalent m
       (rectangleEulerCount h m.boundaryReadings.regularBoundary n
         m.boundaryReadings.eulerCount_boundary) n⟩
 | eqv j p ih=>
   obtain ⟨_, _, a, b, x⟩ := ih z y u v h
   exact ⟨_, _, a, b, x.trans p⟩

 | row i j k n=>
   obtain ⟨_, _, p, p', _⟩ := z.split i.wide j.wide (i.realizesMap.east.all t ⟨u.le, v.le⟩)
   obtain ⟨_, _, w, e, g⟩ := k p (y.part le_rfl j.wide.le) u v h
   obtain ⟨_, _, w', e', g'⟩ := n p' (y.part i.wide.le le_rfl) u v h
   refine ⟨_, _, w.row w', e.row e', ?_⟩
   rw [MovieMap.interchange (w.boundaries_match e) (w'.boundaries_match e')]
   exact MovieMap.congr g g'
 | @v a b s _ _ _ _ _ _ i j k n=>
   obtain f|f|f:=lt_trichotomy t s
   · obtain ⟨_, _, w, e, g⟩ := k z y u f (h.part le_rfl j.lt.le)
     exact ⟨_, _, w, e.v j, (MovieMap.assoc _ _ _ (w.boundaries_match e) (e.boundaries_match j)) ▸
       g.vertical (.refl _) ((w.v e).boundaries_match j)⟩
   · cases f;exact ⟨_, _, i, j, .refl _⟩
   obtain ⟨_, _, w, e, g⟩ := n z y f v (h.part i.lt.le le_rfl)
   exact ⟨_, _, i.v w, e, (MovieMap.assoc _ _ _ (i.boundaries_match w)
         (w.boundaries_match e)).symm ▸
      MovieMap.Homotopic.vertical (.refl _) g (i.boundaries_match (w.v e))⟩

theorem unique (k : TiledMap d (σ t₀) a b l r p)
      (j : TiledMap d' (σ t₀) a b l r p')
      (h : RegularSlab σ t₀ a b) : p.Homotopic p' := by
 induction k generalizing d' with
 | single m n _=>exact m.equivalent j.realizesMap (rectangleEulerCount h m.boundaryReadings.regularBoundary n m.boundaryReadings.eulerCount_boundary) n
 | v i i' x y=>
   obtain ⟨_, _, k, l, z⟩ :=
     j.weak.split_vertical i.realizesMap.north i.realizesMap.top_transverse i.lt i'.lt h
   exact ((x k (h.part le_rfl i'.lt.le)).vertical
      (y l (h.part i.lt.le le_rfl)) (i.boundaries_match i')).trans z
 | row i i' x y=>
   obtain ⟨_, _, k, l, z⟩ := j.weak.split_horizontal i.realizesMap.east i.wide i'.wide h
   exact (MovieMap.congr (x k h) (y l h)).trans z
 | eqv _ z t=>exact z.symm.trans (t j h)

end TiledMap

end

end OAI.Geometry.Skein.Projection
