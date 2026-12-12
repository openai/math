import OAI.Geometry.Skein.Projection.ClosedMovieMap
import OAI.Geometry.Skein.Projection.ColorDetermination

/-!
Transport resolutions and branch colors along an isotopy of a crossing diagram and compare the
resulting closed movie maps.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E : D.Realization} {l r a : ℝ} {A : OrientedBoundary}
  {b : Projection.Resolution}

lemma extends_constant_colors (p : Orientations A.n) (w : RegularStrip E.curve l r A) :
    ∃f, E.CompatibleColoring l r b f ∧ E.colorsAt f l A = p ∧ E.colorsAt f r A = p := by
 obtain ⟨q, s, h, g⟩ := w.colorCorrespondence.exists_coloring (a := p) (b := p) rfl
 refine ⟨q∘E.toCurve, ⟨s.comp (E.continuousOn_toCurve.mono (t := (E.strip l r).visibleArcs)
         (fun _ i => i.1.1))
    (fun _ i => ⟨E.mapsTo_curve i.1.1, uIcc_of_lt w.lt ▸ i.2⟩), fun j i => ?_⟩,
     ?_, ?_⟩
 · exact (E.regular_ne_crossing ⟨_, _, w.sorted_on_Icc (E.mem_strip_crossings.mp i).2⟩
       (E.mem_strip_crossings.mp i).1 rfl).elim
 · unfold colorsAt; rw [←h];unfold fiberColors
   rw [(w.sorted_on_Icc (left_mem_Icc.mpr w.lt.le)).orderedPoint_eq]
   exact funext fun _ => congrArg q (E.invOn.2 ((w.sorted_on_Icc (left_mem_Icc.mpr w.lt.le)).mem _))
 unfold colorsAt; rw [←g];unfold fiberColors
 rw[w.sorted_right.orderedPoint_eq]; exact funext fun _ => congrArg q (E.invOn.2 (w.sorted_right.mem _))

lemma agree_at_cut {q f : StrandColoring} {x : ℝ} {p : Fin A.n → TransversePlane}
    (s : OrderedFiber E.curve x A p)
     (h : E.colorsAt q x A = E.colorsAt f x A)
     {y : Space} (t : y ∈ D.support) (z : (E.toCurve y).1 = x) : q y = f y := by
    have g := colors_eq s h (E.toCurve y).2
    subst x
    exact E.invOn.1 t ▸ g (E.mapsTo_curve t)

lemma glue_colorings {f g} {p} (cl : RegularFiber E.curve l) (cr : RegularFiber E.curve r)
  (u : l ≤ a) (v : a ≤ r) (s : OrderedFiber E.curve a A p)
  (h : E.CompatibleColoring l a b f)
  (k : E.CompatibleColoring a r b g)
  (z : E.colorsAt f a A = E.colorsAt g a A) : ∃m, E.CompatibleColoring l r b m ∧
    EqOn f m (E.strip l a).visibleArcs ∧ EqOn g m (E.strip a r).visibleArcs := by
 let m := (E.strip l a).visibleArcs.piecewise f g
 have n : EqOn g m (E.strip a r).visibleArcs := by
    intro x e
    by_cases t : x ∈ (E.strip l a).visibleArcs
    · exact (agree_at_cut s z e.1.1 (le_antisymm t.2.2 e.2.1)).symm.trans
        ((E.strip l a).visibleArcs.piecewise_eq_of_mem _ _ t).symm
    exact (piecewise_eq_of_notMem _ _ _ t).symm
 have e : EqOn f m (E.strip l a).visibleArcs := fun _ t => (piecewise_eq_of_mem _ _ _ t).symm
 exact ⟨m, (E.union_compatibleColoring ⟨_, _, s⟩ u v).mpr ⟨E.congr_coloring cl ⟨_, _, s⟩ h
       (eqOn_refl ..) e,
   E.congr_coloring ⟨_, _, s⟩ cr k (eqOn_refl ..) n⟩, e, n⟩

lemma expand {α β} {B : OrientedBoundary}
  (k : l ≤ r) (w : RegularStrip E.curve α l A)(v : RegularStrip E.curve r β B) {f b}
  (h : E.CompatibleColoring l r b f) :
  ∃m, E.CompatibleColoring α β b m ∧ EqOn f m (E.strip l r).visibleArcs := by
 have r' := v.sorted_on_Icc (left_mem_Icc.mpr v.lt.le)
 have m : RegularFiber E.curve α := ⟨_, _, w.sorted_on_Icc (left_mem_Icc.mpr w.lt.le)⟩
 obtain ⟨q, g, _, s⟩ := extends_constant_colors (b := b) (E.colorsAt f l A) w
 obtain ⟨t, d, _, p⟩ := Realization.glue_colorings m ⟨_, _, r'⟩ w.lt.le k w.sorted_right g h s
 obtain ⟨q, g, s, _⟩ := extends_constant_colors (b := b) (E.colorsAt t r B) v
 obtain ⟨n, y, z, _⟩ :=
   Realization.glue_colorings m ⟨_, _, v.sorted_right⟩ (w.lt.le.trans k) v.lt.le r' d g s.symm
 exact ⟨n, y, p.trans (z.mono (E.above ⟨_, _, w.sorted_right⟩ w.lt.le k|>.2.2.1 ▸
         subset_union_right))⟩

end CrossingDiagram.Realization

/-- Horizontally persistent projection. -/
structure DiagramIsotopy (D : CrossingDiagram) (W : FramedSurface) (a b : ℝ)
   (m : ℝ→D.Realization) : Prop where
   curve_eq_slice (u : ℝ) (e : u ∈ Icc a b) : (m u).curve = (W.slice u).curve
   cont : ContinuousOn (fun z => (m z.1).toCurve z.2) (Icc a b ×ˢ D.support)
   home : ContinuousOn (fun z : SpaceTime => (m z.1).fromCurve z.2) (W.slab a b)

namespace DiagramIsotopy
open CrossingDiagram.Realization
variable {D : CrossingDiagram} {m : ℝ→D.Realization} {W : FramedSurface} {a b t x l r c d e g : ℝ}
variable (h : DiagramIsotopy D W a b m)
include h

lemma continuousOn_boundaryPath {A : OrientedBoundary}
    (j : a ≤ c)(i : d ≤ b)
    (u : BoundaryStrands W c d x A) (s : Fin A.n) :
      ContinuousOn (fun z => (m z).fromCurve (x, boundaryPoint W x A z s)) (Icc c d) ∧
       ∀k ∈ Icc c d, (m k).fromCurve (x, boundaryPoint W x A k s) ∈ D.offCrossings ∧
         x = ((m k).toCurve ((m k).fromCurve (x, boundaryPoint W x A k s))).1 := by
  refine ⟨h.home.comp (continuousOn_id.prodMk (continuousOn_const.prodMk (u.cont s)))
       (fun _ t => ⟨Icc_subset_Icc j i t, (u.all _ t).mem _⟩), fun k t => ?_⟩
  have l : OrderedFiber (m k).curve x A (boundaryPoint W x A k) :=
    (h.curve_eq_slice _ (Icc_subset_Icc j i t)) ▸ u.all _ t
  exact ⟨(m _).mem_offCrossings ⟨_, _, l⟩ (l.mem s), congrArg Prod.fst
      ((m k).invOn.2 (l.mem s)).symm⟩

def continuousOn_sweptSet (m : ℝ→D.Realization) (c d l r : ℝ) (b : Projection.Resolution)
    (f : StrandColoring) :=
  ContinuousOn f (⋃t ∈ Icc c d, ((m t).strip l r).visibleArcs) ∧
  ∀t ∈ Icc c d, ∀j ∈ ((m t).strip l r).crossings, D.RespectsResolution f b j

lemma sharedColoring {A B : OrientedBoundary} {w f}
    (j : a ≤ c)(i : d ≤ b) (cd : c ≤ d)(lr : l ≤ r)
    (p : BoundaryStrands W c d l A) (q : BoundaryStrands W c d r B)
    (v : continuousOn_sweptSet m c d l r w f) :
     SharedColoring (m c) (m d) A B l r w f := by
  have k t (s : t ∈ Icc c d) : ((m t).CompatibleColoring l r w f) :=
   ⟨v.1.mono (subset_iUnion₂ (s := fun t _ => ((m t).strip l r).visibleArcs) (i := t) (j := s) ..), v.2 t s⟩
  have o := left_mem_Icc.mpr cd
  have n := right_mem_Icc.mpr cd
  suffices g :
      ∀x ∈ Icc l r, ∀A, BoundaryStrands W c d x A → (m c).colorsAt f x A = (m d).colorsAt f x A from
     ⟨k _ o, k _ n, g _ (left_mem_Icc.mpr lr) _ p, g _ (right_mem_Icc.mpr lr) _ q⟩
  intro x y A e;ext u
  have z := continuousOn_boundaryPath h j i e u
  have b := (isPreconnected_Icc (a := c) (b := d)).constant
    (v.1.comp z.1 (fun t s => mem_iUnion₂.mpr ⟨t, s, (z.2 t s).1, (show ((m t).toCurve ((m t).fromCurve _)).1 ∈ Icc l r from Eq.mp (congrArg (·∈Icc l r) (z.2 t s).2) y)⟩)) o n
  unfold colorsAt fiberColors; rw[h.curve_eq_slice _ (Icc_subset_Icc j i o), h.curve_eq_slice _ (Icc_subset_Icc j i n)]
  exact b

lemma extendsToShared {A B : OrientedBoundary}
    (j : a ≤ c)(i : d ≤ b) (cd : c ≤ d)(lr : l ≤ r)
    (p : BoundaryStrands W c d l A) (q : BoundaryStrands W c d r B)
    {t} (_ : t ∈ Icc c d)
    {X Y : OrientedBoundary}
    (w : RegularStrip (m t).curve e l X)(v : RegularStrip (m t).curve r g Y)
    (bnd : ∀z ∈ Icc c d, ∀u ∈ D.support, ((m z).toCurve u).1 ∈ Icc l r → ((m t).toCurve u).1 ∈
        Icc e g) :
   ∀y f, (m t).CompatibleColoring l r y f → ∃z, SharedColoring (m c) (m d) A B l r y z ∧
     EqOn f z ((m t).strip l r).visibleArcs := by
 intro y f n
 obtain ⟨z, k, u⟩ := expand lr w v n
 refine ⟨z, sharedColoring h j i cd lr p q ⟨k.cont.mono (iUnion₂_subset fun _ s _ r => ⟨r.1,
         bnd _ s _ r.1.1 r.2⟩), ?_⟩, u⟩
 rintro n s ⟨x, z⟩ r
 obtain ⟨a, b⟩ := (m n).mem_strip_crossings.mp r
 exact k.uses _ ((m t).mem_strip_crossings.mpr ⟨a, bnd _ s _ ((m n).crossing_iff.mp a).1 b⟩)

lemma compatible_both {A B : OrientedBoundary}
    (j : a ≤ c)(i : d ≤ b) (cd : c ≤ d)(lr : l ≤ r)
    (p : BoundaryStrands W c d l A) (q : BoundaryStrands W c d r B)
    (w : ∀t ∈ Icc c d, ∃X Y, Nonempty (RegularStrip (W.slice t).curve e l X) ∧
        Nonempty (RegularStrip (W.slice t).curve r g Y))
    (bnd : ∀z ∈ Icc c d, ∀t ∈ Icc c d, ∀u ∈ D.support, ((m z).toCurve u).1 ∈ Icc l r →
        ((m t).toCurve u).1 ∈ Icc e g) :

   ((m c).strip l r).crossings = ((m d).strip l r).crossings ∧ ExtendsToShared (m c) (m d) A B l r ∧ ExtendsToShared (m d) (m c) A B l r := by
 have o := left_mem_Icc.mpr cd
 have n := right_mem_Icc.mpr cd
 have ww :
     ∀t (s : t ∈ Icc c d), ∃X Y, Nonempty (RegularStrip (m t).curve e l X) ∧
       Nonempty (RegularStrip (m t).curve r g Y) := by
    intro t s; rw[h.curve_eq_slice _ (Icc_subset_Icc j i s)];exact w _ s
 obtain ⟨_, _, ⟨v⟩, ⟨k⟩⟩ := ww _ o
 obtain ⟨_, _, ⟨v'⟩, ⟨k'⟩⟩ := ww _ n
 refine ⟨?_, extendsToShared h j i cd lr p q o v k (fun _ s => bnd _ s _ o), ?_⟩
 · have force {s t} (u : s ∈ Icc c d) (y : t ∈ Icc c d) :
       ((m s).strip l r).crossings ⊆ ((m t).strip l r).crossings := by
     rintro ⟨x, z⟩ e
     obtain ⟨x', z'⟩ := (m _).mem_strip_crossings.mp e
     have g := bnd _ u _ y _ ((m s).crossing_iff.mp x').1 z'
     obtain ⟨_, _, ⟨w⟩, ⟨j⟩⟩ := ww _ y
     exact (m _).mem_strip_crossings.mpr ⟨x',
        not_lt.mp fun i => ((m t).regular_ne_crossing ⟨_, _, w.sorted_on_Icc ⟨g.1, i.le⟩⟩ x') rfl,
        not_lt.mp fun i => ((m t).regular_ne_crossing ⟨_, _, j.sorted_on_Icc ⟨i.le, g.2⟩⟩ x') rfl⟩
   exact Finset.Subset.antisymm (force o n) (force n o)
 intro y f a
 obtain ⟨_, z, s⟩ := extendsToShared h j i cd lr p q n v' k' (fun _ s => bnd _ s _ n) _ _ a
 exact ⟨_, ⟨z.target, z.source, z.left_eq.symm, z.right_eq.symm⟩, s⟩

lemma uniform_bound (L : e < l) (R : r < g) (x : ℝ) :
  ∃U∈𝓝 x, ∀z ∈ U∩Icc a b, ∀t ∈ U∩Icc a b, ∀u ∈ D.support, ((m z).toCurve u).1 ∈ Icc l r →
    ((m t).toCurve u).1 ∈ Icc e g := by
 obtain ⟨d, p, w⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod D.compact).uniformContinuousOn_of_continuous h.cont.fst) _
       (lt_min (sub_pos.mpr L) (sub_pos.mpr R))
 refine ⟨Metric.ball _ _, Metric.ball_mem_nhds x (half_pos p), fun y z t i u n h => ?_⟩
 have k := w (y, u) ⟨z.2, n⟩ (t, u) ⟨i.2, n⟩ (by
   have v := dist_triangle_right y t x
   simp only [Prod.dist_eq, dist_self, max_lt_iff]
   exact ⟨by linarith [Metric.mem_ball.mp z.1, Metric.mem_ball.mp i.1],p⟩)
 simp [Real.dist_eq, abs_lt] at k
 exact ⟨by linarith[h.1, k.1.2], by linarith[h.2, k.2.1]⟩

end DiagramIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E F : D.Realization}

def IdentifiesStates (E F : D.Realization) (l r : ℝ) {A B : OrientedBoundary} (p : MovieMap A B) :
    Prop :=
   E.StateCorrespondence l r p.source ∧ F.StateCorrespondence l r p.target ∧ 0 ≤ p.q ∧
   (p.q = 0→ ∀b f, GlobalColoring D b f → ∀ i j, p.f j i ≠ 0 →
     E.Encodes l r p.source i b f → F.Encodes l r p.target j b f)

variable {l r s : ℝ}
open Lee Lee.Complexes

lemma trans {A B : OrientedBoundary} {p q : MovieMap A B} {G : D.Realization}
    (u : IdentifiesStates E F l r p) (v : IdentifiesStates F G l r q)
    (w : p.target = q.source) : IdentifiesStates E G l r (p.vcomp q) := by
 cases p;cases q; cases w
 rename_i x y k h _ z a g _
 rw [MovieMap.vcomp_mk]
 rcases u with ⟨e, t, m, u⟩;rcases v with ⟨d, c, n, v⟩; dsimp only at m n
 refine ⟨e, c, add_nonneg m n, ?_⟩
 intro (o : k+a = 0) b f h' i j w l
 change (g*h) j i ≠ 0 at w; rw [Matrix.mul_apply] at w
 obtain ⟨_, _, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero w
 exact v (by show a = 0;omega) b f h' _ _ (left_ne_zero_of_mul z)
    (u (by show k = 0;omega) _ _ h' _ _ (right_ne_zero_of_mul z) l)

lemma row {A B C : OrientedBoundary} {p : MovieMap A B} {q : MovieMap B C}
    (u : IdentifiesStates E F l s p) (v : IdentifiesStates E F s r q) :
      IdentifiesStates E F l r (p.horizontalComp q) := by
  rcases u with ⟨a, b, m, w⟩
  rcases v with ⟨c, d, n, i⟩
  refine ⟨a.append c, b.append d, add_nonneg m n, ?_⟩
  intro (y : p.q+q.q = 0) r f h x j z t
  rw [MovieMap.horizontal_apply] at z
  obtain ⟨s, t⟩ := a.unpair c t
  have u := (w (by omega) _ _ h _ _ (left_ne_zero_of_mul z) s).append F b.readings d.readings
    (i (by omega) _ _ h _ _ (right_ne_zero_of_mul z) t) (Word.shared ..)
  have k:p.target.glueStates q.target (p.target.firstState q.target j) (p.target.secondState q.target j) (Word.shared ..)=j:= (p.target.cat q.target).state_ext ((Word.left_glueStates ..).trans (p.target.first q.target j).symm)
     ((p.target.pair_glueStates ..).2.2.trans ((p.target.pair_components q.target j).2.2).symm)
  rwa[k]at u

end CrossingDiagram.Realization

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
    {σ : J→FramedSurface} {o : J}
namespace DiagramIsotopy
open CrossingDiagram.Realization
variable {D : CrossingDiagram} {m : ℝ→D.Realization} {W : FramedSurface} {a b c d t l r x : ℝ}
  {A B : OrientedBoundary}

variable (m) in
def HasCompatibleTiling W a b l r :=
  ∃(A B : OrientedBoundary)(p : MovieMap A B), TiledMap true W a b l r p ∧ IdentifiesStates (m a)
    (m b) l r p

lemma HasCompatibleTiling.v (u : HasCompatibleTiling m W a t l r)
    (v : HasCompatibleTiling m W t b l r) :
    HasCompatibleTiling m W a b l r := by
 obtain ⟨_, _, _, f, p⟩ := u
 obtain ⟨_, _, _, g, q⟩ := v
 cases (f.realizesMap.west.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.west.all _ g.boundaryReadings.start_mem)
 cases (f.realizesMap.east.all _ f.boundaryReadings.end_mem).boundary_eq (g.realizesMap.east.all _ g.boundaryReadings.start_mem)
 exact ⟨_, _, _, f.v g, CrossingDiagram.Realization.trans p q (f.boundaries_match g)⟩

lemma HasCompatibleTiling.row (u : HasCompatibleTiling m W a b l x)
    (v : HasCompatibleTiling m W a b x r) :
    HasCompatibleTiling m W a b l r := by
 obtain ⟨_, _, _, f, p⟩ := u
 obtain ⟨_, _, _, g, q⟩ := v
 cases f.realizesMap.east.boundary_eq g.realizesMap.west f.lt.le
 exact ⟨_, _, _, f.row g, CrossingDiagram.Realization.row p q⟩

def GenericFraming (D : CrossingDiagram) (E : D.Realization) (L : FramedCurve) :=
    (∀x, L.GenericAt x) ∧ CompatibleFraming D E L

lemma compatible_tiling {p : MovieMap A B}
 (t : TiledMap true (σ o) c d l r p) (s : AdmitsProjection (σ o) c d l r)
 (h : RegularSlab σ o c d) (v : DiagramIsotopy D (σ o) a b m)
 (k : GenericFraming D (m c) ((σ o).slice c)) (y : GenericFraming D (m d) ((σ o).slice d))
 (i : a ≤ c)(j : d ≤ b)
 (u : (m c).BoundaryDeterminesColors l r) (w : (m d).BoundaryDeterminesColors l r)

 (g : ((m c).strip l r).crossings = ((m d).strip l r).crossings ∧ ExtendsToShared (m c) (m d) A B l r ∧ ExtendsToShared (m d) (m c) A B l r) :
       HasCompatibleTiling m (σ o) c d l r := by
 have cd := t.lt.le
 have a := t.boundaryReadings
 have b := (k.2)
 have x : (m c).StateCorrespondence l r p.source :=
   correspondence_step (σ := framedSlices σ) (p := (o, c)) b
      ((v.curve_eq_slice _ ⟨i, cd.trans j⟩) ▸ (show ReadsMovie ((σ o).slice c).curve _ _ _ from t.realizesMap.south)) (fun x =>
         (h _ a.start_mem).genericFiberAt _ (k.1 x))
 have z : (m d).StateCorrespondence l r p.target :=
   correspondence_step (σ := framedSlices σ) (p := (o, d)) y.2
      ((v.curve_eq_slice _ ⟨i.trans cd, j⟩) ▸ (show ReadsMovie ((σ o).slice d).curve _ _ _ from t.realizesMap.north)) (fun x =>
         (h _ a.end_mem).genericFiberAt _ (y.1 x))
 have e := thin x u
 have m' := thin z w
 have Q := rectangleEulerCount h a.regularBoundary s a.eulerCount_boundary
 have F := a.colorRelation_degree Q
 rw [←t.realizesMap.q_eq] at F
 have q := (DegreeBounds.nonneg _ _ e m' F).1
 by_cases l : p.q = 0
 · obtain ⟨f, fm, η, y⟩ := exists_compatible_map x z u w g.1 g.2.1 g.2.2
   have k:p.Homotopic ⟨p.source,p.target,p.q,f, l ▸ fm⟩:=.mk <|
     (a.exists_chainMap s).unique F p.isChainMap (l ▸ fm)
        ((t.realizesMap.base_coeff (a.uniqueExtension Q)).trans η.symm) (fun _ _ =>
          (DegreeBounds.nonneg _ _ e m' F).2 l _)
   exact ⟨_, _, _, t.eqv k, x, z, q, fun _ b f o => y _ _
    (sharedColoring v i j cd a.wide.le a.west a.east
        ⟨o.1.mono (iUnion₂_subset fun _ _ _ t => t.1),
           fun _ _ _ j => o.2 _ ((m _).mem_strip_crossings.mp j).1⟩)⟩
 exact ⟨_, _, _, t, x, z, q, fun k => (l k).elim⟩

lemma locally_regularStrip (s : RegularSlice σ o t) (h : RegularFiber ((σ o).slice t).curve x) :
  ∃l r, l < x ∧ x < r ∧ ∀ᶠ u in 𝓝 t, ∃A, Nonempty (RegularStrip ((σ o).slice u).curve l x A) ∧
      Nonempty (RegularStrip ((σ o).slice u).curve x r A) := by
 obtain ⟨A, v, k⟩ := s.exists_stableGraphs h
 obtain ⟨U, h, e, _⟩ := exists_interval k.eventually_sorted
 obtain ⟨a, b, ⟨x, y⟩, h'⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
 obtain ⟨l, w, j⟩ := exists_between x
 obtain ⟨r, n, d⟩ := exists_between y

 have W {c g : ℝ} (d : c < g)(b : Icc c g ⊆ U) :
     ∀ᶠ u in 𝓝 t, Nonempty (RegularStrip ((σ o).slice u).curve c g A) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually e] with y E
    have j := (E _ (b (right_mem_Icc.mpr d.le))).1
    exact ⟨⟨⟨fun r => v ((o, y), r), d.ne,
       continuousOn_branches (uIcc_of_lt d ▸ b) (fun x h => (E x h).2), j.mem,
       fun _ h _ => (E _ (b (uIcc_of_lt d ▸ h))).1⟩, d, j⟩⟩

 exact ⟨l, r, j, n, ((W j ((Icc_subset_Ioo w y).trans h')).and
      (W n ((Icc_subset_Ioo x d).trans h'))).mono fun _ e => ⟨_, e⟩⟩

structure GenericIsotopy (D : CrossingDiagram) (m : ℝ→D.Realization) (W : FramedSurface) (a b : ℝ) :
    Prop
  extends DiagramIsotopy D W a b m where
  localArc : ∀v ∈ D.support, ColorDetermination.LocalArc D.support v
  lt : a < b
  start_generic : GenericFraming D (m a) (W.slice a)
  end_generic : GenericFraming D (m b) (W.slice b)
  frequently_generic : ∀t ∈ Ico a b, ∃ᶠ v in 𝓝[>] t, GenericFraming D (m v) (W.slice v)
  projectable : ∀t ∈ Icc a b, W.projectableSlice t

def LocallyTileable (W : FramedSurface) (m : ℝ→D.Realization) (a b t l r : ℝ) :=
 ∃c e, c < t ∧ t < e ∧
    ∀s u, c ≤ s→u ≤ e→a ≤ s→s < u→u ≤ b → GenericFraming D (m s) (W.slice s) →
      GenericFraming D (m u) (W.slice u) → HasCompatibleTiling m W s u l r

variable (v : GenericIsotopy D m (σ o) a b) (h : RegularSlab σ o a b)
include v h
lemma locally_tileable (u : l < r) (s : t ∈ Icc a b)
 (p : RegularFiber ((σ o).slice t).curve l) (q : RegularFiber ((σ o).slice t).curve r) :
 LocallyTileable (σ o) m a b t l r := by
  have e := v.projectable _ s l r
  apply interval_induction (P := LocallyTileable (σ o) m a b t) l r u p q
  · rintro x y i j _ _ ⟨s, f, g, k, w⟩ ⟨s', f', g', k', w'⟩
    exact ⟨max s s', min f f', max_lt g g', lt_min k k',

      fun _ _ v z a b c p q =>
       (w _ _ (le_max_left _ _ |>.trans v) (z.trans (min_le_left ..)) a b c p q).row
       (w' _ _ (le_max_right _ _|>.trans v) (z.trans (min_le_right ..)) a b c p q)⟩
  · exact e.frequently_regular
  intro z g
  obtain ⟨U, w, V, n, f⟩ := locally_thin (h _ s) (e.countable _ g) (e.visible _ g)
  obtain ⟨P, k, c⟩ := ColorDetermination.locally_determined_by_boundary m v.localArc
     (T := Icc a b)
     (fun _ i => (v.cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ u => ⟨u, i⟩) _ s))
     (by rw [v.curve_eq_slice _ s]; exact e.countable _ g)
  obtain ⟨D, d, y⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp c
  obtain ⟨x, r, _, l, o⟩ := exists_Icc_mem_subset_of_mem_nhds (inter_mem n k)
  refine ⟨_, l, ?_⟩
  intro i h₁ j h₂ _ ij _ vi vj
  have sub := (Icc_subset_Icc h₁.1 h₂.2).trans o
  obtain ⟨n, _, e, _, u⟩ := locally_regularStrip (h _ s) vi
  obtain ⟨_, z, _, g, f'⟩ := locally_regularStrip (h _ s) vj
  obtain ⟨T, j', b'⟩ := v.uniform_bound e g t

  obtain ⟨r, δ, a', b'', c⟩ := exists_Icc_mem_subset_of_mem_nhds

     (inter_mem (inter_mem w d) (inter_mem j' ((u.and f').and (((h _ s).eventually_regularFiber vi).and ((h _ s).eventually_regularFiber vj)))))
  have hz : t ∈ interior (Icc r δ) := mem_interior_iff_mem_nhds.mpr b''
  rw [interior_Icc] at hz
  refine ⟨r, δ, hz.1, hz.2, fun w z i₁ j₂ l p q kw kz => ?_⟩
  have d := Icc_subset_Icc l q
  have g := (Icc_subset_Icc i₁ j₂).trans c
  have e := f w z i j ((g.trans inter_subset_left).trans inter_subset_left)
      (sub.trans inter_subset_left)

  obtain ⟨A, B, t, x⟩ := exists_tiling_of_thin (h.part l q) p ij e
        (fun _ u => (g u).2.2.2.1) (fun _ u => (g u).2.2.2.2)
        (fun _ _ => kw.1 _) (fun _ _ => kz.1 _)
  have N (j') (m' : j' ∈ Icc w z) := y (a := j') ⟨(g m').1.2, d m'⟩
      i (o h₁).2 j (o h₂).2 ij
  exact compatible_tiling x e (h.part l q) v.toDiagramIsotopy kw kz l q
    (N _ (left_mem_Icc.mpr p.le))
    (N _ (right_mem_Icc.mpr p.le))
    (v.compatible_both l q p.le ij.le x.realizesMap.west x.realizesMap.east
       (fun _ m =>
         let s := (g m).2.2.1
         ⟨_, _, s.1.choose_spec.1, s.2.choose_spec.2⟩)
       (fun x k y l => b' _ ⟨(g k).2.1, d k⟩ _ ⟨(g l).2.1, d l⟩))

theorem exists_closed_tiling :
    ∃(p : ClosedMap) (l r : ℝ), Encloses (σ o) a b l r ∧ TiledMap true (σ o) a b l r p ∧
      IdentifiesStates (m a) (m b) l r p := by
 obtain ⟨l, r, e, d, w⟩ := Encloses.exists_bounds h
 have p := boundaryStrands_of_empty_fiber (vacancy_left d)
 have q := boundaryStrands_of_empty_fiber (vacancy_right w)
 obtain ⟨_, _, _, k, f⟩ := interval_induction (C := fun t => GenericFraming D (m t) ((σ o).slice t))
     (P := fun x y => HasCompatibleTiling m (σ o) x y l r)
     a b v.lt v.start_generic v.end_generic (fun _ _ _ _ s t => s.v t)
     v.frequently_generic (fun t y =>
        let g := DiagramIsotopy.locally_tileable v h e y (p.regularSide _ y) (q.regularSide _ y)
        ⟨_, Icc_mem_nhds g.choose_spec.choose_spec.1 g.choose_spec.choose_spec.2.1,
           fun x h₁ y h₂ => g.choose_spec.choose_spec.2.2 x y h₁.1 h₂.2⟩)
 cases p.boundary_eq k.realizesMap.west v.lt.le
 cases q.boundary_eq k.realizesMap.east v.lt.le
 exact ⟨_, _, _, ⟨d, w⟩, k, f⟩

end DiagramIsotopy

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology
namespace DiagramIsotopy
open CrossingDiagram.Realization
open OAI.Topology.AlexanderSpanier
variable {D : CrossingDiagram} {m : ℝ→D.Realization} {W : FramedSurface} {a b c d t l r x : ℝ}
  {A B : OrientedBoundary}
variable (v : GenericIsotopy D m W a b)

def sliceHomeomorph (h : DiagramIsotopy D W a b m) {c} (e : c ∈ Icc a b) :
 D.support ≃ₜ ((W.slice c).support) := by
 have n : (m c).curve.support = (W.slice c).support := congrArg OrientedCurve.support (h.curve_eq_slice _ e)
 rw[←n]
 exact {
   toFun t := ⟨_, (m c).mapsTo_curve t.prop⟩
   invFun t := ⟨_, (m c).mapsTo_support t.prop⟩
   left_inv p := Subtype.ext ((m c).invOn.1 p.prop)
   right_inv p := Subtype.ext ((m c).invOn.2 p.prop)
   continuous_toFun := (m c).continuousOn_toCurve.domRestrict.subtype_mk _
   continuous_invFun := (m c).continuousOn_fromCurve.domRestrict.subtype_mk _
 }

def movieHomeomorph (h : DiagramIsotopy D W a b m) :
   Icc a b × D.support ≃ₜ W.slab a b where
 toFun t := ⟨(_, (m t.1).toCurve t.2), t.1.prop,
    by
      change _ ∈ (W.slice t.1).curve.support
      rw [←h.curve_eq_slice _ t.1.prop]; exact (m t.1).mapsTo_curve t.2.prop⟩
 invFun t := (⟨t.val.1, t.prop.1⟩, ⟨_, (m _).mapsTo_support ((h.curve_eq_slice t.val.1 t.prop.1) ▸ (show t.val.2 ∈ (W.slice t.val.1).curve.support from t.prop.2))⟩)
 left_inv u := Prod.ext rfl (Subtype.ext ((m u.1).invOn.1 u.2.prop))
 right_inv u := Subtype.ext (Prod.ext rfl
     ((m u.val.1).invOn.2 ((h.curve_eq_slice u.val.1 u.prop.1) ▸
       show u.val.2 ∈ (W.slice u.val.1).curve.support from u.prop.2)))
 continuous_toFun :=
   ((continuous_subtype_val.comp continuous_fst).prodMk
      (h.cont.comp_continuous
         ((continuous_subtype_val.comp continuous_fst).prodMk
           (continuous_subtype_val.comp continuous_snd)) (fun x => ⟨x.1.prop, x.2.prop⟩))).subtype_mk _
 continuous_invFun :=
   (continuous_subtype_val.fst.subtype_mk _).prodMk ((continuousOn_iff_continuous_domRestrict.mp h.home).subtype_mk _)

lemma euler_eq (h : DiagramIsotopy D W a b m) (ye : a ≤ b) :
    χ (W.slab a b) = χ ((W.slice a).support) := by
   let : Nonempty (Icc a b) := ⟨⟨_, left_mem_Icc.mpr ye⟩⟩
   let : CompactSpace D.support := isCompact_iff_compactSpace.mp D.compact
   let : ContractibleSpace (Icc a b) := (convex_Icc ..).contractibleSpace ⟨_, left_mem_Icc.mpr ye⟩
   calc
     _ = χ (Icc a b × D.support) := Complex.euler_equiv (homeomorphEquiv ((movieHomeomorph h).symm))
     _ = χ D.support := Complex.euler_equiv fun i => (LinearEquiv.ofBijective _ (bijective_snd ℚ D.support (Y := Icc a b) _)).symm
     _ = _ := Complex.euler_equiv (homeomorphEquiv (sliceHomeomorph h (left_mem_Icc.mpr ye)))

lemma degree_zero (h : DiagramIsotopy D W a b m) {i : ClosedMap}
    (e : Encloses W a b l r)
    (w : TiledMap true W a b l r i) : i.q = 0 := by
   obtain ⟨x, j, t⟩ := ReadsStates.eulerCount w.realizesMap.south
   have E : ((W.slice a).curve.band l r) = (W.slice a).support :=
     inter_eq_left.mpr fun z t => by
       let m : (a, z) ∈ W.slab a b := ⟨left_mem_Icc.mpr w.lt.le, t⟩
       exact uIcc_of_lt w.wide ▸ (show z.1 ∈ Icc _ _ from ⟨(e.1 _ m).le, (e.2 _ m).le⟩)
   rw [E] at j
   have S : ClosedTiling true W a b i := ⟨_, _, e, w⟩
   have r := -i.q
   have z := S.degree.euler_eq
   rw [DiagramIsotopy.euler_eq h w.lt.le, j.euler_eq] at z
   change 2*x = (0 : ℕ)+(0 : ℤ) at t
   omega

lemma start_coeff (h : DiagramIsotopy D W a b m) {i : ClosedMap}
 (e : Encloses W a b l r) (w : TiledMap true W a b l r i) :
     coeff i i.source.basedComplex.baseState i.target.basedComplex.baseState = 1 := by
   apply w.realizesMap.base_coeff
   intro i j f g s t
   have v :=
     ((w.boundaryReadings.states_eq_iff_agree_boundary (s.cont.mono sdiff_subset)
           (t.cont.mono sdiff_subset)
      s.bottom s.top t.bottom t.top).mp ⟨rfl, rfl⟩)
   rw [e.rectangle_eq_slab]
   let H := movieHomeomorph h
   rintro x t'
   obtain ⟨⟨n, z⟩, en⟩ := H.surjective ⟨x, t'⟩
   have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
   have k {y : SurfaceColoring} (m : ContinuousOn y (W.rectangle a b l r)) :
      y (H (n, z)) = y (H (⟨a, w.boundaryReadings.start_mem⟩, z)) :=
     ((isPreconnected_univ (α := (Icc a b))).constant
       ((((show ContinuousOn y (W.slab a b) from e.rectangle_eq_slab ▸ m).domRestrict).comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn)
          (mem_univ n) (mem_univ _))
   have q : (H (⟨a,w.boundaryReadings.start_mem⟩,z)).val ∈ W.rectangle a b l r:=Set.Subset.rfl (s:=W.slab a b) |>.trans (e.rectangle_eq_slab.ge) <| (H _).prop
   rw [←show _ = x from congrArg Subtype.val en, k s.cont, k t.cont]
   exact v ⟨q, fun b => (lt_irrefl a) b.1.1⟩

variable {E : D.Realization}

def WithinStrip (E : D.Realization) l r := ∀x ∈ E.curve.support, x.1 ∈ Icc l r

lemma connectedCube {x : Word A B} (h : E.StateCorrespondence l r x) {L}
    (t : CompatibleFraming D E L) :
    x.basedComplex.complex.ConnectedCube := by
 apply h.sign.connectedCube h.exists_coloring
 intro b
 suffices n : E.CompatibleColoring l r b (fun _ => false) from h.exists_state n
 refine ⟨continuousOn_const, fun j i w => ?_⟩
 have c {x : Space} (p : x ∈ D.support) (q : x ∉ D.offCrossings) (w) :
     D.branchColor (fun _ => false) x w = false := by
     have := (t.branch_eq p q w).1
     simp [CrossingDiagram.branchColor, this.ne]
 have m := (E.crossing_iff.mp (E.mem_strip_crossings.mp i).1)
 have v := c m.1 (fun t => t.2 (.inl ⟨_, (E.mem_strip_crossings.mp i).1, rfl⟩))
 have n := c m.2.1 (fun t => t.2 (.inr ⟨_, (E.mem_strip_crossings.mp i).1, rfl⟩))
 simp only [CrossingDiagram.HasBranchColor, v, n, and_true]
 exact ⟨Eventually.of_forall fun _ => trivial, Eventually.of_forall fun _ => trivial⟩

lemma exists_globalColoring {x : Word A B} (h : E.StateCorrespondence l r x) (v : WithinStrip E l r)
    (i) :
   ∃k y, GlobalColoring D k y ∧ E.Encodes l r x i k y := by
 obtain ⟨b, y, p⟩ := h.exists_coloring i
 exact ⟨b, y, ⟨p.compatibleColoring.cont.mono (fun u t => ⟨t, v _ (E.mapsTo_curve t.1)⟩),
    fun j t => p.compatibleColoring.uses _ (E.mem_strip_crossings.mpr ⟨t, v _ (E.mapsTo_curve (E.crossing_iff.mp t).1)⟩)⟩, p⟩

def IdentifiesClosedStates (E F : D.Realization) (p : ClosedMap) :=
  ∃l r, WithinStrip E l r ∧ WithinStrip F l r ∧ IdentifiesStates E F l r p ∧ p.q = 0 ∧
  coeff p p.source.basedComplex.baseState p.target.basedComplex.baseState = 1

open Lee.Complexes in
lemma identity_of_loop {p} {L}
    (k : CompatibleFraming D E L)
    (u : IdentifiesClosedStates E E p) :
     p = MovieMap.identity p.source := by
 obtain ⟨l, r, y, _, a, z, g⟩ := u
 cases p
 rename_i h
 cases z
 cases a.1.readings.word_eq a.2.1.readings
 exact MovieMap.eq_mk rfl
   (ChainComplex.diagonal_unique (connectedCube a.1 k)
       (fun j i n => by
          by_contra! v
          obtain ⟨_, _, p, x⟩ := exists_globalColoring a.1 y i
          exact n ((a.2.2.2 rfl _ _ p _ _ v x).eq E x))
       h g)

include v in
theorem exists_closedMovieMap (g : AdmissibleMovie W a b) :
   ∃p, ClosedMovieMap W a b p ∧ IdentifiesClosedStates (m a) (m b) p := by
   obtain ⟨p, l, r, t, y, d⟩ :=
     exists_closed_tiling v (σ := fun (_ : ℝ) => W) (o := 0) g.regularSlab
   have e := v.toDiagramIsotopy
   have f (t') (i : t' ∈ Icc a b) : WithinStrip (m t') l r := fun x h =>
      let n : (t', x) ∈ W.slab a b :=
        ⟨i, show x ∈ (W.slice t').curve.support from (v.curve_eq_slice _ i ▸ h)⟩
      ⟨(t.1 _ n).le, (t.2 _ n).le⟩
   exact ⟨_, ⟨W, ⟨_, fun p _ => g.sits, rfl, rfl⟩, _, _, t, y⟩,
    _, _, f _ y.boundaryReadings.start_mem, f _ y.boundaryReadings.end_mem, d, degree_zero e t y, start_coeff e t y⟩

end DiagramIsotopy

end

end OAI.Geometry.Skein.Projection
