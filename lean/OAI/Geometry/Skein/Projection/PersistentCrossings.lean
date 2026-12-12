import OAI.Geometry.Skein.Projection.CrossingRank
import OAI.Geometry.Skein.Projection.IdentityRealization

/-!
Follow marked crossings in an isotopy preserving each vertical fiber. A loop preserving the marking
induces the identity map.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings.MarkedLocus
open OAI.Topology.AlexanderSpanier

structure FiberIsotopy (D : MarkedLocus) (m : ℝ→Space→TransversePlane) (W : FramedSurface)
    (a b : ℝ) :
    Prop where
 compact : IsCompact D.support
 cont : ContinuousOn (fun u => m u.1 u.2) (Icc a b ×ˢ D.support)
 mapsTo_fiber t (j : t ∈ Icc a b) : D.mapsToFiber (m t) (W.slice t).curve
 inj t (j : t ∈ Icc a b) {c y z}(p : (c, y) ∈ D.support)(e : (c, z) ∈ D.support)
    (h : m t (c, y) = m t (c, z)) : y = z
 covers t (j : t ∈ Icc a b) c z (h : z ∈ W.fiber t c) : ∃y, (c, y) ∈ D.support ∧ m t (c, y) = z

variable {D : MarkedLocus} {W : FramedSurface} {a b u v l r : ℝ} {m : ℝ→Space→TransversePlane}
  (s : FiberIsotopy D m W a b)
include s

lemma FiberIsotopy.part (i : a ≤ u) (j : v ≤ b) :
    FiberIsotopy D m W u v :=
   ⟨s.compact, s.cont.mono (prod_mono (Icc_subset_Icc i j) subset_rfl),
   fun _ t => s.mapsTo_fiber _ (Icc_subset_Icc i j t), fun _ t => s.inj _ (Icc_subset_Icc i j t),
   fun _ t => s.covers _ (Icc_subset_Icc i j t)⟩

namespace FiberIsotopy

lemma chi (h : a ≤ b) (l r : ℝ) : χ (W.rectangle a b l r) = χ (W.horizontalSide a l r) := by
 let S := D.support ∩ Prod.fst ⁻¹' Icc l r
 have : CompactSpace S :=
   isCompact_iff_compactSpace.mp (s.compact.inter_right (isClosed_Icc.preimage continuous_fst))
 have := (convex_Icc a b (𝕜 := ℝ)).contractibleSpace (nonempty_Icc.mpr h)
 let e : S × (Icc a b) → W.rectangle a b l r :=
    fun (x, t) => ⟨(t, x.val.1, m t x), ⟨t.prop, s.mapsTo_fiber _ t.prop _ _ x.prop.1⟩, x.prop.2⟩
 have c : Continuous e := by
    apply Continuous.subtype_mk
    exact (continuous_snd.subtype_val.prodMk (continuous_fst.subtype_val.fst.prodMk
      (s.cont.comp_continuous (continuous_snd.subtype_val.prodMk continuous_fst.subtype_val)
       (fun x => ⟨x.2.prop, x.1.prop.1⟩))))
 have z : Function.Bijective e := by
    constructor
    · rintro ⟨⟨⟨x, y⟩, p⟩, ⟨t, f⟩⟩ ⟨⟨⟨z, v⟩, q⟩, ⟨r, g⟩⟩ h
      obtain ⟨rfl, rfl, k⟩ : t = r ∧ x = z ∧ m t (x, y) = m r (z, v) :=
        Prod.ext_iff.mp (congrArg Subtype.val h)|>.imp_right Prod.ext_iff.mp
      cases s.inj _ f p.1 q.1 k; rfl
    rintro ⟨⟨t, x, z⟩, ⟨p, q⟩, d⟩
    obtain ⟨y, n, rfl⟩ := s.covers t p _ _ q
    exact ⟨(⟨(x, y), n, d⟩, ⟨t, p⟩), rfl⟩
 have j := left_mem_Icc.mpr h
 let f : S → W.horizontalSide a l r :=
   fun x => ⟨(a, x.val.1, m a x), rfl, s.mapsTo_fiber _ j _ _ x.prop.1, x.prop.2⟩
 have u : Continuous f :=
   continuous_induced_rng.mpr ((continuous_induced_dom.comp c).comp (continuous_id.prodMk
     (f := _) (continuous_const (y := (⟨a, j⟩ : Icc a b)))))
 have q : Function.Bijective f := by
   constructor
   · intro x y t
     exact congrArg Prod.fst
        (z.1 (a₁ := (x, ⟨a, j⟩)) (a₂ := (y, ⟨a, j⟩)) (Subtype.ext ((congrArg Subtype.val t : (f x).val = (f y).val))))
   rintro ⟨⟨t, x, y⟩, p, w, v⟩;change t = a at p; subst t
   obtain ⟨_, d, rfl⟩ := s.covers _ j _ _ w
   exact ⟨⟨_, d, v⟩, rfl⟩
 exact ((Complex.euler_equiv (homeomorphEquiv (c.homeoOfEquivCompactToT2
         (f := Equiv.ofBijective e z)))).symm.trans
      (Complex.euler_equiv (fun i => LinearEquiv.ofBijective _ (bijective_section _ _ (⟨a, j⟩ : Icc a b) i)))).trans
    (Complex.euler_equiv (homeomorphEquiv (u.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f q))))

variable {t : ℝ} {g : SurfaceColoring}

lemma constant {c z}
   (h : ContinuousOn g (W.rectangle a b l r)) (j : c ∈ Icc l r)
   (v : (c, z) ∈ D.support) {t g'} (f : t ∈ Icc a b) (u : g' ∈ Icc a b) :
    g (t, c, m t (c, z)) = g (g', c, m g' (c, z)) := by
  have d : ContinuousOn (fun t => g (t, c, m t (c, z))) (Icc a b) :=
   h.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
       (s.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ i => ⟨i, v⟩))))
        (fun _ i => ⟨⟨i, s.mapsTo_fiber _ i _ _ v⟩, j⟩)
  exact isPreconnected_Icc.constant d f u

variable {A B : OrientedBoundary} {p : MovieMap A B}

lemma degree_and_coeff (k : RealizesMap W a b l r p) :
    p.q = 0 ∧ coeff p p.source.basedComplex.baseState p.target.basedComplex.baseState = 1 := by
 have o := k.boundaryReadings
 constructor
 · obtain ⟨_, d, n⟩ := o.south.post
   rw [k.q_eq, s.chi k.time_lt.le, d.euler_eq]
   have := two_mul_boundaryCard p.source; omega
 apply k.base_coeff
 intro i j f g h v
 have d :=
   (h.bottom.full v.bottom (h.cont.mono o.compact_south) (v.cont.mono o.compact_south)).mp rfl
 rintro ⟨t, x, z⟩ ⟨⟨n, b⟩, t'⟩
 change t ∈ _ at n
 obtain ⟨y, c, rfl⟩ := s.covers _ n _ _ b
 rw [s.constant h.cont t' c n o.start_mem, s.constant v.cont t' c n o.start_mem]
 exact d ⟨rfl, s.mapsTo_fiber _ o.start_mem _ _ c, t'⟩

omit s in
lemma isolated_one {S : OrientedCurve} {x : Word A B} {i : x.State}
   (j : ReadsMovie S l r x) (e : Disjoint D.markedValues (Ioo l r))
   (m : isolated D.markedValues S l r i) : Lee.Contraction.Isolated x.basedComplex.complex.d i := by
 unfold isolated fixedMaskDifferential at m
 rwa [zeroMask D.markedValues j (fun _ y v => (disjoint_left.mp e v y).elim),
     Lee.Contraction.gradedPart_const] at m

lemma respectsMarking (k : RealizesMap W a b l r p) (e : Disjoint D.markedValues (Ioo l r)) :
    D.RespectsMarking (W.slice a).curve (m a) (W.slice b).curve (m b) l r p := by
 have x := k.boundaryReadings
 constructor
 · intro i j _
   rw [zeroMask D.markedValues x.south (fun _ y v => (disjoint_left.mp e v y).elim),
       zeroMask D.markedValues x.north (fun _ y v => (disjoint_left.mp e v y).elim)]
 intro i j hi hj _ u
 obtain ⟨g, z⟩ :=
   k.support (i := ⟨i, isolated_one k.south e hi⟩) (j := ⟨j, isolated_one k.north e hj⟩) u
 filter_upwards [regular_cofinite k.south, regular_cofinite k.north] with c n d w t y
 rw [stateColor_eq_coloring z.bottom (continuousOn_band x.wide.le (z.cont.mono x.compact_south)) w.1
     w.2 (s.mapsTo_fiber _ x.start_mem _ _ y) (n w),
     stateColor_eq_coloring z.top (continuousOn_band x.wide.le (z.cont.mono x.compact_north)) w.1 w.2 (s.mapsTo_fiber _ x.end_mem _ _ y) (d w)]
 exact s.constant z.cont (Ioo_subset_Icc_self w) y x.start_mem x.end_mem

end FiberIsotopy
end MarkedCrossings.MarkedLocus

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings.MarkedLocus
variable {D : MarkedLocus} {A B : OrientedBoundary} {l r k c a b : ℝ} {S : OrientedCurve}
  {x : Word A B} {i : x.State}

abbrev Branch (S : OrientedCurve) (q : ℝ→TransversePlane) (l r : ℝ) :=
    ContinuousOn q (Icc l r) ∧ ∀y ∈ Icc l r, q y ∈ S.fiber y

lemma boundary_colors_eq {q : ℝ→TransversePlane} (v : Branch S q l r)
   {d e}
   (m : q l = orderedPoint S l A d) (n : q r = orderedPoint S r B e)
     (u : x.basedComplex.IsolatedState)
   (j : ReadsMovie S l r x) :
     MarkedCrossings.leftColors x u.val d = MarkedCrossings.rightColors x u.val e := by
 obtain ⟨f, b, g⟩ := j.realizes_state u
 have l' := j.ends.1
 have y := isPreconnected_Icc.constant
    (g.comp (continuousOn_id.prodMk v.1)
      (fun y h => ⟨v.2 y h, uIcc_of_lt l' ▸ h⟩))
    (left_mem_Icc.mpr l'.le)
    (right_mem_Icc.mpr l'.le)
 exact (congrFun b.2 d).trans ((show f (l, _) = f (r, _) from m ▸ n ▸ y).trans
    (congrFun (ColoredReading.right b) e).symm)

lemma stateColor_left_branch {q : ℝ→TransversePlane} {d} (n : q l = orderedPoint S l A d)
    (v : Branch S q l c)
    (u : c ∈ Ioo l r) (g : RegularFiber S c)(p : ReadsMovie S l r x)
    (w : Disjoint D.markedValues (Ioo l c))
    (m : isolated D.markedValues S l r i) :
    stateColor S l r i c (q c) = MarkedCrossings.leftColors x i d := by
  obtain ⟨C, y, z, _, _, t, f, rfl, _⟩ := p.split continuousOn_const u.1 u.2 g
  obtain ⟨e, j⟩ : q c ∈ range (orderedPoint S c C) :=
    t.ends.2.2.choose_spec.orderedPoint_eq.symm ▸ t.ends.2.2.choose_spec.range_eq_fiber ▸ v.2 _ (right_mem_Icc.mpr u.1.le)
  rw [←j, stateColor_at_cut t.read f.read]
  exact (boundary_colors_eq v n j.symm ⟨_, FiberIsotopy.isolated_one t.read w
     ((isolated_append D.markedValues t.read f.read _).mp m).1⟩ t.read).symm.trans
       (congrFun (congrArg (toBoundaryColors A) (Word.first ..).symm) d)

lemma stateColor_right_branch {q : ℝ→TransversePlane} {d} (n : q r = orderedPoint S r B d)
    (v : Branch S q c r)
    (u : c ∈ Ioo l r) (g : RegularFiber S c)(p : ReadsMovie S l r x)
    (w : Disjoint D.markedValues (Ioo c r))
    (m : isolated D.markedValues S l r i) :
    stateColor S l r i c (q c) = MarkedCrossings.rightColors x i d := by
  obtain ⟨C, y, z, _, _, t, f, rfl, _⟩ := p.split continuousOn_const u.1 u.2 g
  obtain ⟨e, j⟩ : q c ∈ range (orderedPoint S c C) :=
    t.ends.2.2.choose_spec.orderedPoint_eq.symm ▸ t.ends.2.2.choose_spec.range_eq_fiber ▸ v.2 _ (left_mem_Icc.mpr u.2.le)
  rw [←j, stateColor_at_cut t.read f.read]
  unfold MarkedCrossings.rightColors
  rw[Word.shared y z]
  exact (boundary_colors_eq v j.symm n ⟨_, FiberIsotopy.isolated_one f.read w
    ((isolated_append D.markedValues t.read f.read _).mp m).2⟩ f.read).trans
       (congrFun (congrArg (toBoundaryColors B) (Word.second ..).symm) d)

/-- Follow rays to walls. -/
abbrev HasBranches (D : MarkedLocus) (l r : ℝ) :=
   ∀c ∈ Ioo l r, ∀z, (c, z) ∈ D.support → ∃q : ℝ→TransversePlane, ContinuousOn q (Icc l r) ∧
     (∀y ∈ Icc l r, (y, q y) ∈ D.support) ∧ q c = z

variable {W : FramedSurface} {m : ℝ→Space→TransversePlane}
  (s : FiberIsotopy D m W a b)
include s
lemma same_strand (v : BoundaryStrands W a b k A) (j : a < b) {z} (n : (k, z) ∈ D.support) :
    ∃i, m a (k, z) = boundaryPoint W k A a i ∧ m b (k, z) = boundaryPoint W k A b i := by
 have x := left_mem_Icc.mpr j.le; have y := right_mem_Icc.mpr j.le
 obtain ⟨i, e⟩ : m a (k, z) ∈ range (boundaryPoint W k A a) :=
   (v.all _ x).range_eq_fiber ▸ s.mapsTo_fiber _ x _ _ n
 obtain ⟨h, u⟩ : m b (k, z) ∈ range (boundaryPoint W k A b) :=
   (v.all _ y).range_eq_fiber ▸ s.mapsTo_fiber _ y _ _ n
 by_cases d : h = i
 · cases d;exact ⟨_, e.symm, u.symm⟩
 obtain ⟨f, c, p⟩ := v.exists_coloring j (Function.update (fun _ => false) i true)
 have t := isPreconnected_Icc.constant
    (c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk
       (s.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ g => ⟨g, n⟩))))
        (fun _ g => ⟨⟨g, s.mapsTo_fiber _ g _ _ n⟩, rfl⟩))
    x y
 have g :=
   ((congrFun (p _ x) i).symm.trans (show f (a, k, _) =
         f (b, k, _) from (show f (a, k, boundaryPoint _ _ _ _ _) =
           f (b, k, boundaryPoint _ _ _ _ _) from e.symm ▸ u.symm ▸ t))).trans
    (congrFun (p _ y) h)
 simp[d] at g

open Lee Lee.Complexes Lee.Complexes.ChainComplex Lee.Tangle Lee.Tangle.Boundary

lemma respectsMarking {p : MovieMap A B}
   {k} (d : ∀y ∈ Ioo l r, y ∈ D.markedValues → y = k)
   (e : HasBranches D l r)
   (o : RealizesMap W a b l r p)
   (rises : Contraction.RespectsOrder (mask D.markedValues (W.slice a).curve l r p.source)
     (mask D.markedValues (W.slice b).curve l r p.target) p.f) :
   D.RespectsMarking (W.slice a).curve (m a) (W.slice b).curve (m b) l r p := by
 have n := o.boundaryReadings
 refine ⟨rises, ?_⟩
 intro i j hi hj _ u
 have f :
     BasedTangle.leftColors i = BasedTangle.leftColors j ∧ BasedTangle.rightColors i =
       BasedTangle.rightColors j :=
   (sameEnds_iff ..).1 (hom_support p.isChainMap u).ends
 filter_upwards [regular_cofinite o.south, regular_cofinite o.north] with c x y w z j'
 obtain ⟨q, g, v, rfl⟩ := e _ w _ j'
 let p (t c : ℝ) := m t (c, q c)
 have rays {t c d}(bb : Icc c d ⊆ Icc l r) (h : t ∈ Icc a b) :
    Branch (W.slice t).curve (p t) c d :=
    ⟨(s.cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk g)) (fun _ y => ⟨h, v _ y⟩)).mono bb,
       fun _ y => s.mapsTo_fiber _ h _ _ (v _ (bb y))⟩
 rcases le_total c k with j|j
 · have b : Disjoint D.markedValues (Ioo l c) := disjoint_left.mpr fun _ a h =>
     (h.2.trans_le j).ne (d _ ⟨h.1, h.2.trans w.2⟩ a)
   obtain ⟨d, u, t⟩ := same_strand s o.west n.time_lt (v _ (left_mem_Icc.mpr n.wide.le))
   have g := Icc_subset_Icc (le_refl l) w.2.le
   exact (stateColor_left_branch u (rays g n.start_mem) w (x w) o.south b hi).trans
    ((congrFun (congrArg (toBoundaryColors _) f.1) _).trans
       (stateColor_left_branch t (rays g n.end_mem) w (y w) o.north b hj).symm)
 have b : Disjoint D.markedValues (Ioo c r) := disjoint_left.mpr fun _ a h =>
     (lt_of_le_of_lt j h.1).ne' (d _ ⟨w.1.trans h.1, h.2⟩ a)
 obtain ⟨d, u, t⟩ := same_strand s o.east n.time_lt (v _ (right_mem_Icc.mpr n.wide.le))
 have g := Icc_subset_Icc w.1.le (le_refl r)
 exact (stateColor_right_branch u (rays g n.start_mem) w (x w) o.south b hi).trans
    ((congrFun (congrArg (toBoundaryColors _) f.2) _).trans
       (stateColor_right_branch t (rays g n.end_mem) w (y w) o.north b hj).symm)

end MarkedCrossings.MarkedLocus

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings.MarkedLocus
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedSurface} {o : J}

variable {D : MarkedLocus} {a b c l x r : ℝ} {m : ℝ→Space→TransversePlane} {A B : OrientedBoundary}
  {p : MovieMap A B} {W : FramedSurface}

variable (D m) in
def HasMarkedTiling (W : FramedSurface) (a b l r : ℝ) :=
 ∃ (A B : OrientedBoundary) (p : MovieMap A B), TiledMap true W a b l r p ∧
      D.RespectsMarking (W.slice a).curve (m a) (W.slice b).curve (m b) l r p

lemma HasMarkedTiling.row (s : FiberIsotopy D m W a b)
    (u : HasMarkedTiling D m W a b l x) (v : HasMarkedTiling D m W a b x r) :
      HasMarkedTiling D m W a b l r := by
 obtain ⟨_, _, _, h, p⟩ := u
 obtain ⟨_, _, _, g, q⟩ := v
 cases h.realizesMap.east.boundary_eq g.realizesMap.west h.lt.le
 exact ⟨_, _, _, h.row g, RespectsMarking.pair h.realizesMap.south g.realizesMap.south
     h.realizesMap.north g.realizesMap.north
    (s.mapsTo_fiber _ h.boundaryReadings.start_mem) (s.mapsTo_fiber _ h.boundaryReadings.end_mem) p q⟩

lemma HasMarkedTiling.v
    (u : HasMarkedTiling D m W a c l r) (v : HasMarkedTiling D m W c b l r) :
      HasMarkedTiling D m W a b l r := by
 obtain ⟨_, _, _, f, p⟩ := u
 obtain ⟨_, _, _, g, q⟩ := v
 cases (f.realizesMap.west.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.west.all _ g.boundaryReadings.start_mem)
 cases (f.realizesMap.east.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.east.all _ g.boundaryReadings.start_mem)
 exact ⟨_, _, _, f.v g, RespectsMarking.across f.realizesMap.south f.realizesMap.north
     g.realizesMap.north (f.boundaries_match g) p q⟩

lemma respectsMarking_crossing
   (s : FiberIsotopy D m (σ o) a b)
   (t : TiledMap true (σ o) a b l r p)
   (w : AdmitsProjection (σ o) a b l r)
   (g : RegularSlab σ o a b)
   {h e k n}
   (d₁ : (σ o).genericSlice a)
   (d₂ : (σ o).genericSlice b)
   (v : c ∈ Ioo l r)
   (j : c ∈ D.markedValues)
   (t' : ∀c' ∈ Ioo l r, c' ∈ D.markedValues→ c' = c)
   (y : HasBranches D l r)
   (core : ∀t ∈ Icc a b, ∃x z, RankedCrossing ((σ o).slice t) c h e k x z)
   (lay : ∀t ∈ Icc a b, ∀x ∈ Icc l r,
          DistinctDepth ((σ o).slice t).curve h x ∧ Nat.card ((σ o).fiber t x) = n) :
      HasMarkedTiling D m (σ o) a b l r := by
 cases p with | mk B C q u G =>
 obtain ⟨rfl, d⟩ := s.degree_and_coeff t.realizesMap
 let u' := t.boundaryReadings
 obtain ⟨p, m⟩ :=
   exists_depth_order u'.south.ends.2.1.choose_spec (lay _ u'.start_mem _
       (left_mem_Icc.mpr u'.wide.le)).1
 obtain ⟨q, b⟩ :=
   exists_depth_order u'.south.ends.2.2.choose_spec (lay _ u'.start_mem _
       (right_mem_Icc.mpr u'.wide.le)).1
 obtain ⟨_, _, f⟩ := core _ u'.start_mem
 obtain ⟨_, _, i⟩ := core _ u'.end_mem
 have k :=
   realizes_marked_crossing (σ := framedSlices σ) (o := (_, _)) f
     ((g _ u'.start_mem).genericFiberAt _ (d₁ _)) j
     (fun x a => (lay _ u'.start_mem x a).1) m b
     (fun x a => (lay _ u'.start_mem x a).2) v u'.south

 have p' :=
   realizes_marked_crossing (σ := framedSlices σ) (o := (_, _)) i ((g _ u'.end_mem).genericFiberAt _
       (d₂ _)) j
   (fun x y => (lay _ u'.end_mem x y).1)
   (u'.west.order_invariant (fun t n => (lay _ n _ (left_mem_Icc.mpr u'.wide.le)).1) t.lt.le m)
   (u'.east.order_invariant (fun t n => (lay _ n _ (right_mem_Icc.mpr u'.wide.le)).1) t.lt.le b)
   (fun x y => (lay _ u'.end_mem x y).2) v u'.north

 have B' := braid_of_fixed_width u'.south (fun x y => (lay _ u'.start_mem x y).2)
 have C' := braid_of_fixed_width u'.north (fun x y => (lay _ u'.end_mem x y).2)
 obtain ⟨z, u', e, r⟩ := k.exists_normalized_map p' C'
 let u'' := t.boundaryReadings
 have a :=
   u''.colorRelation_degree (rectangleEulerCount g u''.regularBoundary w u''.eulerCount_boundary)
 rw [←t.realizesMap.q_eq] at a
 have x := t.eqv (MovieMap.Homotopic.mk
      (r := u')
      ((DegreeBounds.maps_equivalent B C G u' (d.trans e.symm)
        (BraidConjugation.thin B'.invertible_bijectiveEnds.2)
        (BraidConjugation.thin C'.invertible_bijectiveEnds.2) a (u''.exists_chainMap w))))
 refine ⟨_, _, _, x, respectsMarking s t' y x.realizesMap ?_⟩
 intro i j h v
 by_cases k : v = c
 · subst v; exact r h
 rw[mask_false D.markedValues u''.south i (fun y => k (t' _ y.1 y.2.1))]
 exact Bool.false_le _

end MarkedCrossings.MarkedLocus

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings.MarkedLocus
variable {D : MarkedLocus} {a b c l r t h x : ℝ} {m : ℝ→Space→TransversePlane} {W : FramedSurface}

/-- A persistent crossing. -/
structure PersistentCrossing (D : MarkedLocus) (m : ℝ→Space→TransversePlane) (W : FramedSurface)
    (a b c : ℝ)
   (y z : TransversePlane) : Prop where
  lower_mem : (c, y) ∈ D.support
  upper_mem : (c, z) ∈ D.support
  tied t (d : t ∈ Icc a b) :
     (m t (c, y)).1 = (m t (c, z)).1 ∧
     (m t (c, y)).2 < (m t (c, z)).2
  distinct t (d : t ∈ Icc a b) : ∀w, (c, w) ∈ D.support → (m t (c, w)).1 = (m t (c, y)).1 →
     (m t (c, w)).2 ∉ Ioo (m t (c, y)).2 (m t (c, z)).2
  same_orientation : ∃e, ∀t ∈ Icc a b,
      decide ((W.slice t).slope (c, m t (c, y)) > (W.slice t).slope (c, m t (c, z))) = e

private lemma choose_h {K : Set TransversePlane} (v : K.Finite) : ∃h,
   (InjOn (shearedDepth h) K ∧ ∀u ∈ K, ∀w ∈ K, u.1 < w.1 → shearedDepth h u <
       shearedDepth h w) := by
   suffices e : ∃h, ∀u ∈ K, ∀w ∈ K, u.1 < w.1→ shearedDepth h u < shearedDepth h w by
     obtain ⟨h, E⟩ := e
     refine ⟨_, fun u i w j z => ?_, E⟩
     have f : u.1 = w.1 := le_antisymm (not_lt.mp fun p => (E _ j _ i p).ne z.symm)
             (not_lt.mp fun p => (E _ i _ j p).ne z)
     simp only [shearedDepth, f, add_right_inj] at z
     exact Prod.ext f z
   let R : TransversePlane × TransversePlane→ℝ := fun p => (p.1.2-p.2.2)/(p.2.1-p.1.1)
   obtain ⟨h, t⟩ := ((v.prod v).image R).bddAbove
   refine ⟨h+1, fun x i y j l => ?_⟩
   have g := (div_lt_iff₀ (sub_pos.mpr l)).mp
       (show R (x, y) < h+1 from (t (mem_image_of_mem R ⟨i, j⟩)).trans_lt (by simp))
   unfold shearedDepth;linarith

abbrev fiber (D:MarkedLocus) (c:ℝ) := {z|(c,z)∈D.support}

def FiniteLocalBranches (D : MarkedLocus) (c : ℝ) :=
    (D.fiber c).Finite ∧
     ∃S∈𝓝 c, ∃q : D.fiber c→ℝ→TransversePlane,
       (∀i, q i c = i ∧ ContinuousOn (q i) S) ∧
       ∀w ∈ S, D.fiber w = range (fun i => q i w)

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedCurve} {p : J}

lemma finiteLocalBranches (s : D.support = (σ p).support)
   (e : GenericFiberAt σ p c)
   (r : (σ p).transverse c) : FiniteLocalBranches D c := by
 have z t:D.fiber t=(σ p).fiber t:=by unfold fiber;rw [s];rfl
 have f : (D.fiber c).Finite := (z c) ▸ e.finite_fiber
 have := f.fintype
 choose q h using fun i : D.fiber c => regular_chart (e.locallyImplicit i.val (z c ▸ i.prop))
      (z c ▸ i.prop) (r i.val (z c ▸ i.prop))

 have u := e.upperCompact.throughOn (fun y w => w ∈ range (fun i => q i y)) (fun t k =>
    (h ⟨_, z c ▸ k⟩).unique.mono (fun {a} g b => ⟨_, g b⟩))
 have k : ∀ᶠx in 𝓝 c,
        (∀i, ContinuousAt (fun z => q i (p, z)) x) ∧ D.fiber x = range (fun i => q i (p, x)) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (u.and (eventually_all.mpr (fun i=>(h i).mem_and_direction.and ((h i).chart_cOne.eventually (by simp)))))]
     with x g
    refine ⟨fun i => (g.2 i).2.continuousAt.comp (f := fun z => (p, z))
       (continuousAt_const.prodMk continuousAt_id), le_antisymm
       (fun z' y => g.1 z' (z _ ▸ y)) ?_⟩
    rintro _ ⟨i, rfl⟩;rw [z];exact (g.2 i).1.1

 exact ⟨f, _, k, fun i z => q i (p, z),
    fun i => ⟨(h i).root, fun _ j => (j.1 i).continuousWithinAt⟩, fun _ j => j.2⟩

abbrev IsolatedMarkedCrossing (D : MarkedLocus) (W : FramedSurface) (a b l r c : ℝ) : Prop :=
   (D.HasBranches l r ∧ ∃ n h e k,
      (∀t ∈ Icc a b, ∃x z, RankedCrossing (W.slice t) c h e k x z) ∧
      ∀t ∈ Icc a b, ∀x ∈ Icc l r,
          DistinctDepth (W.slice t).curve h x ∧ Nat.card (W.fiber t x) = n)

lemma isolatedMarkedCrossing {y z : TransversePlane} (n : D.FiberIsotopy m W a b)
    (e : D.FiniteLocalBranches c)
    (s : D.PersistentCrossing m W a b c y z)
    (u : t ∈ Icc a b) :
   ∃V∈𝓝 t, ∃Z∈𝓝 c, ∀i j, Icc i j ⊆ V∩Icc a b →
     ∀l r, Icc l r ⊆ Z → D.IsolatedMarkedCrossing W i j l r c := by
 obtain ⟨f, b', sb, q, near, jj⟩ := e
 have := f.fintype
 let g (v : TransversePlane)(w : D.fiber c) := m v.1 (v.2, q w v.2)
 have hit x (t : x ∈ b') w : (x, q w x) ∈ D.support :=
   (show q w x ∈ D.fiber x from jj _ t ▸ mem_range_self _)
 have m' v (i : v ∈ Icc a b) x (i' : x ∈ b') :
    W.fiber v x = range (g (v, x)) := by
   ext p
   constructor
   · intro h
     obtain ⟨_, j, rfl⟩ := n.covers _ i _ _ h
     obtain ⟨w, rfl⟩ := jj _ i' ▸ (show _ ∈ D.fiber x from j)
     exact mem_range_self w
   rintro ⟨w, rfl⟩
   exact n.mapsTo_fiber _ i _ _ (hit _ i' w)
 have start v w : g (v, c) w = m v (c, w.val) := congrArg (fun w => m v (c, w)) (near w).1
 obtain ⟨h, h₁, h₂⟩ := choose_h ((show (W.fiber t c).Finite by rw [m' _ u _ (mem_of_mem_nhds sb)];exact finite_range _))
 let d := fun v w => shearedDepth h (g v w)
 have zxe : Function.Injective (d (t, c)) := fun _ _ j => Subtype.ext (n.inj _ u
    (show _ ∈ D.fiber _ from Subtype.prop _) (show _ ∈ D.fiber _ from Subtype.prop _) (h₁
     (n.mapsTo_fiber _ u _ _ (show _ ∈ D.fiber _ from Subtype.prop _))
     (n.mapsTo_fiber _ u _ _ (show _∈D.fiber _ from Subtype.prop _)) (by simpa [d,start] using j)))

 have cont w : ContinuousOn (fun v => d v w) (Icc a b ×ˢ b') :=
    (continuous_shearedDepth h).comp_continuousOn
     (n.cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk
         ((near w).2.comp continuousOn_snd (fun _ x => x.2)))) fun _ x => ⟨x.1, hit _ x.2 _⟩)
 have zin := mem_of_mem_nhds sb
 have M : (t, c) ∈ Icc a b ×ˢ b' := ⟨u, zin⟩
 have k : ∀ᶠv in 𝓝[Icc a b ×ˢ b'] (t, c), ∀x w, d (t, c) x < d (t, c) w→d v x < d v w :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun l =>
     (((cont _ _ M).prodMk (cont _ _ M)).eventually
        ((isOpen_lt continuous_fst continuous_snd).eventually_mem l))
 obtain ⟨U, P, mk⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp k
 obtain ⟨V, hV, Z, hZ, E⟩ := mem_nhds_prod_iff.mp P
 obtain ⟨e, cost⟩ := s.same_orientation
 refine ⟨V, hV, Z∩b', inter_mem hZ sb, fun i j mo l r L => ?_⟩
 have v t' (b : t' ∈ Icc i j) x (z : x ∈ Z∩b') : ∀p q,
      d (t', x) p < d (t', x) q ↔ d (t, c) p < d (t, c) q := by
    intro p q
    have g := mk (a := (t', x)) ⟨E ⟨(mo b).1, z.1⟩, (mo b).2, z.2⟩
    rcases lt_trichotomy (d (t,c) p) (d _ q) with a|a|a
    · exact iff_of_true (g _ _ a) a
    · simp [zxe a]
    exact iff_of_false (g _ _ a).not_gt a.not_gt
 have sy : y ∈ D.fiber c := s.lower_mem
 let Y : D.fiber c := ⟨y, sy⟩; let Lw (p : D.fiber c) := d (t, c) p < d (t, c) Y
 refine ⟨?_, Nat.card (D.fiber c), h, e, Nat.card {x//Lw x}, ?_, ?_⟩
 · intro d u w s
   obtain ⟨i, rfl⟩ := jj _ (L (Ioo_subset_Icc_self u)).2 ▸ (show w ∈ D.fiber d from s)
   exact ⟨q i, (near i).2.mono (L.trans inter_subset_right), fun _ i => hit _ (L i).2 _, rfl⟩
 · intro t'' g'
   have g₀ := s.tied _ (mo g').2
   have a₀ : c ∈ Z∩b' := ⟨mem_of_mem_nhds hZ, zin⟩
   have W₀ := v _ g' c a₀
   refine ⟨_, _, n.mapsTo_fiber _ (mo g').2 _ _ s.lower_mem, n.mapsTo_fiber _
       (mo g').2 _ _ s.upper_mem, g₀.1, g₀.2, cost _ (mo g').2, ?_, ?_⟩
   · let X : D.fiber c := ⟨z, s.upper_mem⟩
     change ∀t ∈ W.fiber t'' c, _
     rw [m' _ (mo g').2 _ zin]
     rintro _ ⟨k, rfl⟩ w ne
     rw [←start _ Y, ←start _ X]
     rw[W₀ Y k, W₀ X k]
     have q : k ≠ X := fun h => ne (h.symm ▸ start _ X)
     have yy := s.tied _ u
     suffices r : ¬(d (t, c) Y < d (t, c) k ∧ d (t, c) k < d (t, c) X) by
        have x : d (t, c) Y < d (t, c) X := by
           simp [d, start, shearedDepth, X, Y, yy.1, yy.2]
        have t : d (t, c) k ≠ d (t, c) X := zxe.ne q
        exact ⟨fun k' => lt_of_le_of_ne (not_lt.mp (fun w => r ⟨k', w⟩)) t.symm, x.trans⟩
     simp only [d, start, X, Y]; intro b

     have e : (m t (c, k.val)).1 = (m t (c, y)).1 := le_antisymm
       (not_lt.mp fun i => b.2.not_gt (h₂ _ (n.mapsTo_fiber _ u _ _ s.upper_mem) _ (n.mapsTo_fiber _ u _ _ (show k.val ∈ D.fiber _ from k.prop)) (yy.1 ▸ i)))
       (not_lt.mp fun i => b.1.not_gt (h₂ _ (n.mapsTo_fiber _ u _ _ (show k.val ∈ D.fiber _ from k.prop)) _ (n.mapsTo_fiber _ u _ _ s.lower_mem) i))
     exact s.distinct _ u _ k.prop e (by
       simp only [shearedDepth, e, yy.1, add_lt_add_iff_left] at b;exact b)
   symm
   apply Nat.card_congr
   let F:= {w∈W.fiber t'' c| shearedDepth h w < shearedDepth h (m t'' (c,y))}
   let A: Set (D.fiber c):={j|Lw j}
   have H : BijOn (g (t'', c)) A F := by
      refine ⟨fun j b => ⟨n.mapsTo_fiber _ (mo g').2 _ _ (hit _ zin _), ?_⟩,
        ?_, ?_⟩
      · exact start _ Y ▸ (W₀ j Y).mpr b
      · exact Function.Injective.injOn (f := fun j => g (t'', c) j)
          (fun i j s => zxe (le_antisymm (not_lt.mp fun l => ((W₀ j i).mpr l).ne (congrArg (shearedDepth h) s.symm))
                 (not_lt.mp fun l => ((W₀ i j).mpr l).ne (congrArg (shearedDepth h) s))))
      rintro y ⟨i, j⟩
      obtain ⟨k, rfl⟩ := m' _ (mo g').2 _ zin ▸ i
      exact ⟨_, (W₀ k Y).mp (show _ < shearedDepth h (g (t'', c) Y) from start _ Y ▸ j), rfl⟩
   exact H.equiv _
 intro t' x a b
 have H := v _ x _ (L b)
 have nz : Function.Injective (d (t', a)) := fun i j s => zxe
    (le_antisymm (not_lt.mp fun l => ((H ..).mpr l).ne s.symm) (not_lt.mp fun l => ((H ..).mpr l).ne s))
 constructor
 · intro z p y q k
   change z ∈ W.fiber t' a at p; change y ∈ W.fiber t' a at q
   obtain ⟨u, h⟩ := m' _ (mo x).2 _ (L b).2 ▸ p
   obtain ⟨v, rfl⟩ := m' _ (mo x).2 _ (L b).2 ▸ q
   subst z
   rw [nz k]
 rw [m' _ (mo x).2 _ (L b).2]
 exact Nat.card_congr (Equiv.ofInjective _ (show Function.Injective (g (t', a)) from
   fun _ _ s => nz (congrArg (shearedDepth h) s))).symm

end MarkedCrossings.MarkedLocus

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings.MarkedLocus
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedSurface} {o : J}

variable {D : MarkedLocus} {a b c l x r t : ℝ} {m : ℝ→Space→TransversePlane} {W : FramedSurface}

structure IsotopyWithPersistentCrossings (D : MarkedLocus) (m : ℝ→Space→TransversePlane)
    (W : FramedSurface) (a b : ℝ) :
    Prop
   extends FiberIsotopy D m W a b where
   generic : W.GenericMovie a b
   finite_markedValues : D.markedValues.Finite
   finiteLocalBranches {x : ℝ} (t : x ∈ D.markedValues) : FiniteLocalBranches D x
   persistent {x : ℝ} (t : x ∈ D.markedValues) : ∃y z, PersistentCrossing D m W a b x y z

variable (e : IsotopyWithPersistentCrossings D m (σ o) a b) (g : RegularSlab σ o a b)

variable (D m) in
def LocallyTileable (W : FramedSurface) (a b t l r : ℝ) :=
 ∃U ∈𝓝 t, ∀i j, Icc i j ⊆ U∩Icc a b→i < j →W.genericSlice i →W.genericSlice j→ HasMarkedTiling D m W
   i j l r
include e g

omit g [FiniteDimensional ℝ J] [NormedSpace ℝ J] [NormedAddCommGroup J] in
lemma locally_isolated (u : t ∈ Icc a b) :
    ∃V∈𝓝 t, ∃Z∈𝓝 c, ∀i j, Icc i j ⊆ V∩Icc a b →
      ∀l r, Icc l r ⊆ Z →
       ∀y ∈ Ioo l r, y ∈ D.markedValues →
       y = c ∧ D.IsolatedMarkedCrossing (σ o) i j l r c := by
 by_cases h : c ∈ D.markedValues
 · obtain ⟨_, _, d⟩ := e.persistent h
   obtain ⟨V, i, Z, j, k⟩ := isolatedMarkedCrossing e.toFiberIsotopy (e.finiteLocalBranches h) d u
   exact ⟨V, i, Z∩(D.markedValues\{c})ᶜ,
     inter_mem j ((e.finite_markedValues.sdiff).isClosed.isOpen_compl.mem_nhds
      (show c ∉ D.markedValues\{c} from fun d => d.2 rfl)), fun _ _ z _ _ w _ y n =>
       ⟨of_not_not fun f => (w (Ioo_subset_Icc_self y)).2 ⟨n, f⟩,
         k _ _ z _ _ (w.trans inter_subset_left)⟩⟩
 exact ⟨univ, univ_mem, D.markedValuesᶜ, e.finite_markedValues.isClosed.isOpen_compl.mem_nhds h,
    fun _ _ _ _ _ j _ b d => (j (Ioo_subset_Icc_self b) d).elim⟩

lemma locally_tileable (u : t ∈ Icc a b) (d : l < r)
   (k : RegularFiber ((σ o).slice t).curve l)
   (f : RegularFiber ((σ o).slice t).curve r) :
      LocallyTileable D m (σ o) a b t l r := by
  apply interval_induction (P := LocallyTileable D m (σ o) a b t) l r d k f
  · rintro x y _ _ _ _ ⟨U, w, j⟩ ⟨V, i, k⟩
    exact ⟨U∩V, inter_mem w i, fun a b s y z t =>
       HasMarkedTiling.row (e.part (s (left_mem_Icc.mpr y.le)).2.1 (s (right_mem_Icc.mpr y.le)).2.2)
       (j _ _ (s.trans (inter_subset_inter_left _ inter_subset_left)) y z t)
       (k _ _ (s.trans (inter_subset_inter_left _ inter_subset_right)) y z t)⟩
  · exact (e.generic.all _ u l r).frequently_regular
  intro z j
  have x := e.generic.all _ u l r
  obtain ⟨U, p, Y, q, s⟩ := locally_thin (g _ u) (x.countable _ j) (x.visible _ j)
  obtain ⟨V, v, Z, h, o⟩ := locally_isolated e u (c := z)
  obtain ⟨_, _, _, f, n⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem q h)
  refine ⟨_, f, fun iy i iZ d _ y _ r t => ?_⟩
  refine ⟨_, inter_mem (inter_mem p v) (((g _ u).eventually_regularFiber r).and
        ((g _ u).eventually_regularFiber t)), ?_⟩
  intro i' j' l w t k
  have jh := (l (left_mem_Icc.mpr w.le)).2
  have ih := (l (right_mem_Icc.mpr w.le)).2
  have a := g.part jh.1 ih.2
  have b := e.part jh.1 ih.2
  have X := (Icc_subset_Icc i.1 d.2).trans n
  have thin := s i' j' _ _ (fun _ t => (l t).1.1.1)
      (X.trans inter_subset_left)
  obtain ⟨_, _, _, til⟩ := exists_tiling_of_thin a w y thin (fun _ m => (l m).1.2.1)
      (fun _ m => (l m).1.2.2) (fun _ _ => t _) (fun _ _ => k _)
  have K := o _ _ (fun _ m => ⟨(l m).1.1.2, (l m).2⟩)
      _ _ (X.trans inter_subset_right)
  by_cases m : Disjoint D.markedValues (Ioo iy iZ)
  · exact ⟨_, _, _, til, b.respectsMarking til.realizesMap m⟩
  obtain ⟨_, qq, pi⟩ := not_disjoint_iff.mp m
  obtain ⟨rfl, g, _, _, _, _, r, s⟩ := K _ pi qq
  exact respectsMarking_crossing b til thin a t k pi qq (fun _ m y => (K _ m y).1) g r s

lemma exists_marked_tiling :
  ∃ (p : ClosedMap)(l r : ℝ), Encloses (σ o) a b l r ∧ TiledMap true (σ o) a b l r p ∧
    D.RespectsMarking ((σ o).slice a).curve (m a) ((σ o).slice b).curve (m b) l r p := by
 obtain ⟨l, r, v, d, w⟩ := Encloses.exists_bounds g
 have p := boundaryStrands_of_empty_fiber (vacancy_left d)
 have q := boundaryStrands_of_empty_fiber (vacancy_right w)
 have n := e.generic
 obtain ⟨_, _, _, t, j⟩ := interval_induction (C := (σ o).genericSlice)
    (P:=fun x y=>HasMarkedTiling D m (σ o) x y l r) a b n.span n.first n.last
    (fun _ _ _ _ y z => y.v z)
    n.often (by
      intro t i
      obtain ⟨V, k, h⟩ :=
        MarkedLocus.locally_tileable e g i v (p.regularSide _ i) (q.regularSide _ i)
      obtain ⟨_, _, _, v, x⟩ := exists_Icc_mem_subset_of_mem_nhds k
      exact ⟨_, v, fun _ d _ w l k b => h _ _
        (subset_inter ((Icc_subset_Icc d.1 w.2).trans x) (Icc_subset_Icc l b)) k⟩)
 cases p.boundary_eq t.realizesMap.west n.span.le
 cases q.boundary_eq t.realizesMap.east n.span.le
 exact ⟨_, _, _, ⟨d, w⟩, t, j⟩

end MarkedCrossings.MarkedLocus

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace MarkedCrossings
variable {W : FramedSurface} {a b : ℝ} {m : ℝ→Space→TransversePlane}

def crossingLocus (E:Set Space) : MarkedLocus := ⟨E,{x|∃y z:TransversePlane,(x,y)∈E ∧ (x,z)∈E ∧ y.1=z.1 ∧ y.2<z.2}⟩

lemma CrossingLocus.anchored (S : OrientedCurve) :
    ContainsCrossings (crossingLocus S.support).markedValues S := by
  intro c y z v w e d
  rcases lt_trichotomy y.2 z.2 with j|j|j
  exacts[⟨_, _, v, w, e, j⟩, (d (Prod.ext e j)).elim, ⟨_, _, w, v, e.symm, j⟩]

open MarkedLocus

structure MarkedLoop (W : FramedSurface) (a b : ℝ) (m : ℝ→Space→TransversePlane) : Prop where
  start : ∀v ∈ (W.slice a).support, m a v = v.2
  last : ∀v ∈ (W.slice a).support, m b v = v.2
  same : (W.slice a).curve = (W.slice b).curve
  fiberIsotopy : FiberIsotopy (crossingLocus (W.slice a).support) m W a b
  generic : W.GenericMovie a b
  crossings_fixed : ∀ x y z, (x, y) ∈ (W.slice a).support →(x, z) ∈ (W.slice a).support→y.1 = z.1→y.2 < z.2→
      PersistentCrossing (crossingLocus (W.slice a).support) m W a b x y z

theorem MarkedLoop.identity_map (s : AdmissibleMovie W a b) (h : MarkedLoop W a b m) :
   ∃x : ClosedWord, ClosedMovieMap W a b (MovieMap.identity x) := by
 let D := crossingLocus (W.slice a).support
 let σ : ℝ→FramedSurface := fun _ => W

 have pin : ∀x, GenericFiberAt (framedSlices σ) (0, a) x := fun x =>
     (s.regularSlab _ (left_mem_Icc.mpr h.generic.span.le)).genericFiberAt _ (h.generic.first x)
 have ac : ContainsCrossings D.markedValues (W.slice a).curve := CrossingLocus.anchored _
 have k : IsotopyWithPersistentCrossings D m W a b := by
   have dec : ∀x ∈ D.markedValues,¬(W.slice a).separated x := by
      rintro x ⟨_, _, q, d, t, j⟩ f
      exact j.ne (congrArg Prod.snd (f q d t))
   exact ⟨h.fiberIsotopy, h.generic, (GenericFiberAt.defects pin h.fiberIsotopy.compact).subset
     (fun _ k c => dec _ k (regularFiber_params c).2),
     fun {x} m => MarkedLocus.finiteLocalBranches (σ := framedSlices σ) (p := (0, a)) (show D.support = _ from rfl) (pin x) (fun z p f => dec _ m ((pin x).generic.fold _ p f).2.2.2),
     by
      rintro x ⟨_, _, c, u, v, n⟩; exact ⟨_, _, h.crossings_fixed _ _ _ c u v n⟩⟩

 obtain ⟨j, l, r, w, x, q⟩ := exists_marked_tiling k s.regularSlab
 obtain ⟨e, d⟩ := h.fiberIsotopy.degree_and_coeff x.realizesMap
 have v : j.target = j.source :=
   ReadsStates.word_eq (h.same ▸ (show ReadsMovie (W.slice b).curve _ _
         _ from x.realizesMap.north) : ReadsMovie (W.slice a).curve _ _ j.target) x.realizesMap.south
 have no := RespectsMarking.cancel rfl h.start h.last ac x.realizesMap.south v.symm
   (Word.connectedCube _) e d (h.same.symm ▸ q)
 exact ⟨_, no ▸ ClosedTiling.closedMovieMap ⟨_, _, w, x⟩ s⟩

end MarkedCrossings

end

end OAI.Geometry.Skein.Projection
