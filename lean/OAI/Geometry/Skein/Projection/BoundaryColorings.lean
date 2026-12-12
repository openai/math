import OAI.Geometry.Skein.Lee.CubeEquivalence
import OAI.Geometry.Skein.Lee.ElementaryMovies
import OAI.Geometry.Skein.Projection.EulerCharacteristic
import OAI.Topology.AlexanderSpanier.Quasicomponent

/-!
A coloring of a surface rectangle specifies states on its horizontal edges. Extension across the
rectangle determines the support and normalization of the associated map.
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

variable {u v : Word A B}

abbrev HorizontalReading (W : FramedSurface) t l r (u : Word A B) :=
   ReadsMovie (W.slice t).curve l r u

abbrev ColoredSlice (W : FramedSurface) (t l r : ℝ) (u : Word A B) (f : SurfaceColoring)
    (i : u.basedComplex.IsolatedState) :=
   ColoredReading (W.slice t).curve (fun z => f (t, z)) l r u i

lemma mem_horizontalSide_iff (d : l ≤ r) {v : Space} :
     v ∈ (W.slice t).curve.band l r ↔ (t, v) ∈ W.horizontalSide t l r := by
  simp [FramedCurve.curve, FramedSurface.slice, OrientedCurve.band, OrientedCurve.restrict,
      FramedSurface.horizontalSide, uIcc_of_le d]

lemma continuousOn_band (d : l ≤ r) (c : ContinuousOn f (W.horizontalSide t l r)) :
   ContinuousOn (fun x => f (t, x)) ((W.slice t).curve.band l r) :=
  c.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ e => (mem_horizontalSide_iff d).mp e

lemma HorizontalReading.color (h : HorizontalReading W t l r u) (i : u.basedComplex.IsolatedState) :
   ∃f, ContinuousOn f (W.horizontalSide t l r) ∧ ColoredSlice W t l r u f i := by
 obtain ⟨f, j, k⟩ := h.realizes_state i
 exact ⟨f ∘ Prod.snd, k.comp continuous_snd.continuousOn
     (fun z a => (mem_horizontalSide_iff h.ends.1.le).mpr
    (by rw [←a.1,Prod.mk.eta] at *; exact ⟨rfl,a.2⟩)),j⟩

lemma HorizontalReading.point (h : HorizontalReading W t l r u)
    (c : ContinuousOn f (W.horizontalSide t l r)) :
    ∃i, ColoredSlice W t l r u f i := h.exists_coloredReading (continuousOn_band h.ends.1.le c)

variable {i j : u.basedComplex.IsolatedState}

lemma ColoredSlice.full
    (d : ColoredSlice W t l r u f i) (e : ColoredSlice W t l r u g j)
    (p : ContinuousOn f (W.horizontalSide t l r)) (q : ContinuousOn g (W.horizontalSide t l r)) :
    i = j ↔ EqOn f g (W.horizontalSide t l r) := by
  have h := d.1.ends.1.le
  rw [ColoredReading.state_eq_iff_colors_eq d (continuousOn_band h p) e (continuousOn_band h q)]
  exact ⟨fun v=>by rintro ⟨_,_⟩ ⟨rfl,b,c⟩;exact v ((mem_horizontalSide_iff h).mpr ⟨rfl,b,c⟩),
    fun v _ a => v ((mem_horizontalSide_iff h).mp a)⟩

lemma ColoredSlice.goes (h : ColoredSlice W t l r u f i) (e : EqOn f g (W.horizontalSide t l r)) :
    ColoredSlice W t l r u g i := ColoredReading.congr h fun _ a => e
      ((mem_horizontalSide_iff h.1.ends.1.le).mp a)

abbrev cornerColors (W : FramedSurface) (t x : ℝ) (A : OrientedBoundary) (f : SurfaceColoring) :=
  fiberColors (W.slice t).curve x A (fun z => f (t, z))

lemma BoundaryStrands.cornerColors_constant (p : BoundaryStrands W a b x A)
    (c : ContinuousOn f (W.verticalSide a b x))
   {s : ℝ} (u : t ∈ Icc a b) (v : s ∈ Icc a b) :
    cornerColors W t x A f = cornerColors W s x A f := by
  funext i
  exact isPreconnected_Icc.constant (f := fun t => f (t, x, boundaryPoint W x A t i))
    (c.comp (continuousOn_id.prodMk (continuousOn_const.prodMk (p.cont _)))
       (fun r h => ⟨⟨h, (p.all r h).mem _⟩, rfl⟩)) u v

lemma BoundaryStrands.agree_on_side (p : BoundaryStrands W a b x A) (u : t ∈ Icc a b)
   (e : cornerColors W t x A f = cornerColors W t x A g)
   (m : ContinuousOn f (W.verticalSide a b x)) (n : ContinuousOn g (W.verticalSide a b x)) :
   EqOn f g (W.verticalSide a b x) := by
  rintro ⟨s, y, z⟩ ⟨⟨v, d⟩, j⟩
  change y = x at j; subst y
  obtain ⟨i,rfl⟩: (z ∈ range (boundaryPoint W x A s)) := by rw [←(p.all _ v).range_eq_fiber];exact d
  exact congrFun (((p.cornerColors_constant m v u).trans e).trans (p.cornerColors_constant n u v)) i

lemma BoundaryStrands.exists_coloring (p : BoundaryStrands W a b x A) (d : a < b)
    (z : Orientations A.n) :
   ∃ f, ContinuousOn f (W.verticalSide a b x) ∧ ∀t ∈ Icc a b, cornerColors W t x A f = z := by
 let S := W.verticalCurve x
 have valid {t} (j : t ∈ Icc a b) : OrderedFiber S t A (boundaryPoint W x A t) :=
    let q := p.all t j;⟨q.range_eq_fiber, q.strictMono_y, q.directions⟩
 let m := left_mem_Icc.mpr d.le
 have w : RegularStrip S a b A :=
    ⟨⟨boundaryPoint W x A, d.ne, fun i => uIcc_of_lt d ▸ p.cont i,
       fun _ => (valid (right_mem_Icc.mpr d.le)).mem _,
       fun _ h _ => valid (uIcc_of_lt d ▸ h)⟩, d, valid (right_mem_Icc.mpr d.le)⟩
 obtain ⟨f, q, h, k⟩ := w.colorCorrespondence.exists_coloring (rfl : z = z)
 let g := fun y : SpaceTime => f (y.1, y.2.2)
 have v : ContinuousOn g (W.verticalSide a b x) :=
  q.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn
    (by rintro ⟨s, y, z⟩ ⟨⟨j, c⟩, r⟩; change y = x at r; cases r; exact ⟨c, uIcc_of_lt d ▸ j⟩)
 unfold fiberColors at h; rw [(valid m).orderedPoint_eq] at h
 exact ⟨_, v, fun _ j => (p.cornerColors_constant v j m).trans h⟩

lemma BoundaryStrands.agree_on_corner (p : BoundaryStrands W a b x A) (t)
   (h : t ∈ Icc a b)
   (e : cornerColors W t x A f = cornerColors W t x A g) :
   EqOn f g (W.horizontalSide t l r ∩ W.verticalSide a b x) := by
  rintro ⟨s, y, z⟩ ⟨⟨rfl, _⟩, ⟨_, d⟩, j⟩
  change y = x at j; subst y
  obtain ⟨i,rfl⟩: (z ∈ range (boundaryPoint W x A s)) := by rw [←(p.all _ h).range_eq_fiber];exact d
  exact congrFun e i

variable {S T U D : Set SpaceTime}

lemma glue_boundary_colors {s p : SurfaceColoring}
    (u : IsCompact U)(v : IsCompact D)
    (k : IsCompact S)(l : IsCompact T)
    (x : Disjoint S T) (y : Disjoint U D)
    (a : ContinuousOn f S)(b : ContinuousOn g T)
    (e : ContinuousOn s U) (m : ContinuousOn p D)
    (h : EqOn f s (S∩U)) (i : EqOn f p (S∩D))
    (z : EqOn g s (T∩U)) (c : EqOn g p (T∩D)) :
    ∃w, ContinuousOn w (U∪D∪(S∪T)) ∧ EqOn f w S ∧ EqOn g w T := by
  obtain ⟨d, cd, d₁, d₂⟩ := glue_colorings k.isClosed l.isClosed a b (x.inter_eq ▸ eqOn_empty _ _)
  obtain ⟨t, ct, t₁, t₂⟩ := glue_colorings u.isClosed v.isClosed e m (y.inter_eq ▸ eqOn_empty _ _)

  have r : EqOn t d ((U∪D)∩(S∪T)) := by
    rintro b ⟨o|o,q|q⟩
    exacts [by rw [t₁ o,d₁ q,h ⟨q,o⟩],by rw [t₁ o,d₂ q,z ⟨q,o⟩],by rw [t₂ o,d₁ q,i ⟨q,o⟩],
      by rw [t₂ o,d₂ q,c ⟨q,o⟩]]
  obtain ⟨w, n, _, p⟩ := glue_colorings (u.union v).isClosed (k.union l).isClosed ct cd r
  exact ⟨w, n, d₁.symm.trans (p.symm.mono subset_union_left), d₂.symm.trans
      (p.symm.mono subset_union_right)⟩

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

variable {u v : Word A B}

structure BoundaryReadings (W : FramedSurface) (a b l r : ℝ) (u v : Word A B) : Prop where
 time_lt : a < b
 west : BoundaryStrands W a b l A
 east : BoundaryStrands W a b r B
 south : HorizontalReading W a l r u
 north : HorizontalReading W b l r v
 bottom_transverse : W.timeTransverse a l r
 top_transverse : W.timeTransverse b l r

namespace BoundaryReadings
variable (p : BoundaryReadings W a b l r u v)
include p
lemma wide : l < r := p.south.ends.1

lemma start_mem : a ∈ Icc a b := left_mem_Icc.mpr p.time_lt.le

lemma end_mem : b ∈ Icc a b := right_mem_Icc.mpr p.time_lt.le

include p
lemma border_eq :
  W.border a b l r = W.verticalSide a b l ∪W.verticalSide a b r∪(W.horizontalSide a l
      r∪W.horizontalSide b l r) := by
    have := p.time_lt; have := p.wide
    ext;simp [FramedSurface.border, FramedSurface.rectangle, FramedSurface.slab, core, FramedSurface.verticalSide, FramedSurface.horizontalSide]
    grind

lemma border_l : W.verticalSide a b l ⊆ W.border a b l r :=
  p.border_eq ▸ subset_union_left.trans subset_union_left

lemma border_r : W.verticalSide a b r ⊆ W.border a b l r :=
  p.border_eq ▸ subset_union_right.trans subset_union_left

lemma border_a : W.horizontalSide a l r ⊆ W.border a b l r :=
  p.border_eq ▸ subset_union_left.trans subset_union_right

lemma border_b : W.horizontalSide b l r ⊆ W.border a b l r :=
  p.border_eq ▸ subset_union_right.trans subset_union_right

lemma compact_west : W.verticalSide a b l ⊆ W.rectangle a b l r := p.border_l.trans sdiff_subset

lemma compact_east : W.verticalSide a b r ⊆ W.rectangle a b l r := p.border_r.trans sdiff_subset

lemma compact_south : W.horizontalSide a l r ⊆ W.rectangle a b l r := p.border_a.trans sdiff_subset

lemma compact_north : W.horizontalSide b l r ⊆ W.rectangle a b l r := p.border_b.trans sdiff_subset

lemma eulerCount_boundary : EulerBound (W.border a b l r) 2 0 :=
  border_count p.time_lt p.west p.east p.south p.north

lemma exists_boundary_coloring (i : u.basedComplex.CompatiblePairs v.basedComplex) :
   ∃f, ContinuousOn f (W.border a b l r) ∧ ColoredSlice W a l r u f i.val.1 ∧
           ColoredSlice W b l r v f i.val.2 := by
 obtain ⟨f, h, m⟩ := p.south.color i.val.1
 obtain ⟨g, d, n⟩ := p.north.color i.val.2
 obtain ⟨s, k, y⟩ := p.west.exists_coloring p.time_lt (LeftColors u i.val.1)
 obtain ⟨t, h', j⟩ := p.east.exists_coloring p.time_lt (RightColors u i.val.1)
 rw [p.border_eq]
 obtain ⟨w, c, lf, lg⟩ :=
   glue_boundary_colors (p.west.eulerCount p.time_lt).compact (p.east.eulerCount p.time_lt).compact
     p.south.post.choose_spec.1.compact p.north.post.choose_spec.1.compact

    (disjoint_left.mpr fun _ y z => p.time_lt.ne (y.1.symm.trans z.1))
    (disjoint_left.mpr fun _ y z => p.wide.ne (y.2.symm.trans z.2))
    h d k h'
    (p.west.agree_on_corner _ p.start_mem (m.2.symm.trans (y _ p.start_mem).symm))
    (p.east.agree_on_corner _ p.start_mem ((ColoredReading.right m).symm.trans (j _ p.start_mem).symm))
    (p.west.agree_on_corner _ p.end_mem (n.2.symm.trans ((congrArg (toBoundaryColors _) i.prop.1).symm.trans (y _ p.end_mem).symm)))
    (p.east.agree_on_corner _ p.end_mem ((ColoredReading.right n).symm.trans ((congrArg (toBoundaryColors _) i.prop.2).symm.trans (j _ p.end_mem).symm)))
 exact ⟨_, c, m.goes lf, n.goes lg⟩

variable {i i' : u.basedComplex.IsolatedState} {j j' : v.basedComplex.IsolatedState}

lemma fits (h : ContinuousOn f (W.border a b l r))
    (m : ColoredSlice W a l r u f i) (n : ColoredSlice W b l r v f j) :
    u.basedComplex.Compatible v.basedComplex i j :=
  ⟨(toBoundaryColors _).injective ((m.2.trans (p.west.cornerColors_constant
          (h.mono p.border_l) p.start_mem p.end_mem)).trans n.2.symm),
   (toBoundaryColors _).injective (((ColoredReading.right m).trans (p.east.cornerColors_constant (h.mono p.border_r) p.start_mem p.end_mem)).trans (ColoredReading.right n).symm)⟩

lemma states_eq_iff_agree_boundary
   (af : ContinuousOn f (W.border a b l r))
   (ag : ContinuousOn g (W.border a b l r))
   (df : ColoredSlice W a l r u f i) (ef : ColoredSlice W b l r v f j)
   (dg : ColoredSlice W a l r u g i') (eg : ColoredSlice W b l r v g j') :
   i = i' ∧ j = j' ↔ EqOn f g (W.border a b l r) := by
 let hs := df.full dg (af.mono p.border_a) (ag.mono p.border_a)
 let hn := ef.full eg (af.mono p.border_b) (ag.mono p.border_b)
 refine ⟨fun d => ?_, fun d => ⟨hs.mpr (d.mono p.border_a), hn.mpr (d.mono p.border_b)⟩⟩
 obtain ⟨rfl, rfl⟩ := d
 rw [p.border_eq]
 exact ((p.west.agree_on_side p.start_mem (df.2.symm.trans dg.2) (af.mono p.border_l)
    (ag.mono p.border_l)).union
   (p.east.agree_on_side p.start_mem ((ColoredReading.right df).symm.trans (ColoredReading.right dg)) (af.mono p.border_r)
     (ag.mono p.border_r))).union ((hs.mp rfl).union (hn.mp rfl))

end BoundaryReadings

structure ExtendsColors (W : FramedSurface) (a b l r : ℝ) (u v : Word A B) (f : SurfaceColoring)
    (i : u.basedComplex.IsolatedState) (j : v.basedComplex.IsolatedState) : Prop where
 cont : ContinuousOn f (W.rectangle a b l r)
 bottom : ColoredSlice W a l r u f i
 top : ColoredSlice W b l r v f j

lemma card_surfaceColorings (U : Set SpaceTime) {K : Type} (color : SurfaceColoring→K→Prop)
   (h : ∀f, ContinuousOn f U→ ∃k, color f k)
   (d : ∀k, ∃ f, ContinuousOn f U ∧ color f k)
   (u : ∀{f g i j}, ContinuousOn f U→ContinuousOn g U→color f i→color g j→(i = j ↔ EqOn f g U)) :
    Nat.card K = Nat.card (BoolMap U) := by
 choose g a y using d
 let e : K → BoolMap U := fun i => ⟨_, (a i).domRestrict⟩
 exact Nat.card_congr (Equiv.ofBijective e ⟨fun {i j} z => (u (a _) (a _) (y _) (y _)).mpr
   fun _ k => DFunLike.congr_fun z ⟨_, k⟩, fun f => by
     have t : ContinuousOn f.extend U := continuousOn_iff_continuous_domRestrict.mpr
      ((show domRestrict U f.extend = (⇑f) from funext fun x => f.extend_apply x.prop) ▸ f.continuous)
     obtain ⟨i, v⟩ := h _ t
     exact ⟨_, DFunLike.ext _ _ fun x =>
       ((u (a _) t (y _) v).mp (rfl : i = i) x.prop).trans (f.extend_apply _)⟩⟩)

def colorRelation (W : FramedSurface) a b l r (u v : Word A B)
    (x : u.basedComplex.CompatiblePairs v.basedComplex) :=
    ∃f, ExtendsColors W a b l r u v f x.val.1 x.val.2

namespace BoundaryReadings

lemma states (p : BoundaryReadings W a b l r u v) (h : ContinuousOn f (W.border a b l r)) :
   ∃i : u.basedComplex.CompatiblePairs v.basedComplex, ColoredSlice W a l r u f i.val.1 ∧
     ColoredSlice W b l r v f i.val.2 := by
  obtain ⟨i, d⟩ := p.south.point (h.mono p.border_a)
  obtain ⟨j, e⟩ := p.north.point (h.mono p.border_b)
  exact ⟨⟨⟨_, _⟩, p.fits h d e⟩, d, e⟩

variable (p : BoundaryReadings W a b l r u v)
  (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
include m p
lemma border_card :
    Fintype.card (u.basedComplex.CompatiblePairs v.basedComplex) = 2^b0 (W.border a b l r) := by
   rw [←m.2.2.1, ←Nat.card_eq_fintype_card]
   apply card_surfaceColorings _ _ (fun f h => p.states h) p.exists_boundary_coloring
   rintro f g i j h k ⟨x, y⟩ ⟨z, w⟩
   rw [Subtype.ext_iff, Prod.ext_iff]
   exact p.states_eq_iff_agree_boundary h k x y z w

lemma card_colorRelation : Fintype.card {x//colorRelation W a b l r u v x} = 2^b0 (W.rectangle a b l r) := by
   rw [←m.2.1, ←Nat.card_eq_fintype_card]
   apply card_surfaceColorings _ (fun f i => ExtendsColors W a b l r u v f i.val.val.1 i.val.val.2)

   · intro f d
     obtain ⟨x, y, z⟩ := p.states (d.mono sdiff_subset)
     exact ⟨⟨x, _, d, y, z⟩, d, y, z⟩
   · exact fun i => ⟨_, i.prop.choose_spec.cont, i.prop.choose_spec⟩
   intro f g i j h k x y
   rw [Subtype.ext_iff, Subtype.ext_iff, Prod.ext_iff,
     p.states_eq_iff_agree_boundary (h.mono sdiff_subset) (k.mono sdiff_subset) x.bottom x.top y.bottom y.top]
   exact ⟨m.2.2.2 _ _ h k, fun d => d.mono sdiff_subset⟩

end BoundaryReadings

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

variable {u v : Word A B}
open Fintype

abbrev boundaryCard (A B : OrientedBoundary) :=
  BasedResolution.boundaryCard A.basedBoundary B.basedBoundary

lemma two_mul_boundaryCard (u : Word A B) : 2*boundaryCard A B = A.n+(B.n : ℤ) := by
   have a := card_congr (endpointEquiv A.n)
   have b := card_congr (endpointEquiv B.n)
   let i := u.basedComplex.baseState.val.1

   have d := card_congr (u.basedComplex.complex.gradedSum.resolution i).strands
   simp only [Lee.Tangle.Boundary.Points, card_sum, card_fin] at a b d
   show (2 : ℤ)*(card ((boundary A.n).incoming ⊕ (boundary B.n).outgoing) : ℤ) = _
   rw [card_sum]
   omega

lemma BoundaryStrands.regularSide (p : BoundaryStrands W a b x A) : W.regularSide a b x :=
  fun _ h => ⟨_, _, p.all _ h⟩

lemma BoundaryReadings.regularBoundary (e : BoundaryReadings W a b l r u v) :
    RegularBoundary W a b l r := ⟨e.time_lt, e.wide, e.west.regularSide, e.east.regularSide,
        e.bottom_transverse, e.top_transverse⟩

def UniqueExtension (W : FramedSurface) (a b l r : ℝ) (u v : Word A B) :=
 ∀i j f g, ExtendsColors W a b l r u v f i j → ExtendsColors W a b l r u v g i j→EqOn f g
   (W.rectangle a b l r)

variable (e : BoundaryReadings W a b l r u v)
   (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))

include e m in
lemma BoundaryReadings.uniqueExtension : UniqueExtension W a b l r u v :=
  fun _ _ _ _ h k => m.2.2.2 _ _ h.cont k.cont
   ((e.states_eq_iff_agree_boundary (h.cont.mono sdiff_subset) (k.cont.mono sdiff_subset) h.bottom
         h.top k.bottom k.top).mp ⟨rfl, rfl⟩)

lemma ExtendsColors.fits (d : BoundaryReadings W a b l r u v) {i j}
    (h : ExtendsColors W a b l r u v f i j) :
    u.basedComplex.Compatible v.basedComplex i j :=
    d.fits (h.cont.mono sdiff_subset) h.bottom h.top

abbrev zeroSurfaceColor : SurfaceColoring := fun _ => false

lemma BoundaryReadings.extends_zero_colors (e : BoundaryReadings W a b l r u v) :
   ExtendsColors W a b l r u v zeroSurfaceColor u.basedComplex.baseState v.basedComplex.baseState :=
   ⟨continuousOn_const, ⟨e.south, (fiberColors_off (r := r)).1⟩,
     ⟨e.north, (fiberColors_off (r := r)).1⟩⟩

include e m in
lemma BoundaryReadings.colorRelation_degree :
   SupportDegree u.basedComplex v.basedComplex (boundaryCard A B)
     (boundaryCard A B-χ (W.rectangle a b l r))
     (colorRelation W a b l r u v) := by
  refine ⟨⟨_, e.extends_zero_colors⟩, ?_, ⟨_, _, e.border_card m, e.card_colorRelation m, by rw [m.1.euler_eq]; ring⟩⟩
  rintro x y ⟨f, k⟩ ⟨g, l⟩
  let h : (SpaceTime→Bool) := fun z => nand (f z) (g z)
  exact ⟨h, (continuous_of_discreteTopology (f := fun p :
          Bool×Bool => nand p.1 p.2)).comp_continuousOn
    (k.cont.prodMk l.cont),
    e.south.nand k.bottom (continuousOn_band e.wide.le (k.cont.mono e.compact_south)) l.bottom (continuousOn_band e.wide.le (l.cont.mono e.compact_south)),
    e.north.nand k.top (continuousOn_band e.wide.le (k.cont.mono e.compact_north)) l.top (continuousOn_band e.wide.le (l.cont.mono e.compact_north))⟩

lemma BoundaryReadings.exists_chainMap (e : BoundaryReadings W a b l r u v)
   (p : AdmitsProjection W a b l r) :
   SupportRigidity u.basedComplex v.basedComplex (boundaryCard A B) := by
 obtain ⟨d, w⟩ := p
 have j := left_mem_Icc.mpr e.wide.le
 have k := right_mem_Icc.mpr e.wide.le
 obtain ⟨i, h⟩ :=
   exists_depth_order (e.west.all _ e.start_mem) (distinctDepth_of_embed w e.start_mem j)
 obtain ⟨u, g⟩ :=
   exists_depth_order (e.east.all _ e.start_mem) (distinctDepth_of_embed w e.start_mem k)
 exact Word.supportRigidity _ _ (e.south.order (fun _ h => distinctDepth_of_embed w e.start_mem h) h
     g)
       (e.north.order (fun _ h => distinctDepth_of_embed w e.end_mem h) (e.west.order_invariant (fun _ h => distinctDepth_of_embed w h j) e.time_lt.le h)
          (e.east.order_invariant (fun _ h => distinctDepth_of_embed w h k) e.time_lt.le g))

abbrev IsUniqueExtension (W : FramedSurface) a b l r (u v : Word A B) i j f :=
   ∀g, ExtendsColors W a b l r u v g i j→ EqOn g f (W.rectangle a b l r)

abbrev homDegree (u : Word A B) (i : u.basedComplex.IsolatedState) :=
  u.basedComplex.complex.gradedSum.h i.val.1

abbrev coeff (p : MovieMap A B) (i : p.source.basedComplex.IsolatedState)
    (j : p.target.basedComplex.IsolatedState) :=
   p.f j.val i.val

lemma compatible_of_coeff_ne_zero {p : MovieMap A B} {i j} (h : coeff p i j ≠ 0) :
   p.source.basedComplex.Compatible p.target.basedComplex i j :=
     BasedComplex.same_fill p.isChainMap h

structure RealizesMap (W : FramedSurface) (a b l r : ℝ) (p : MovieMap A B) : Prop
     extends BoundaryReadings W a b l r p.source p.target where
  eulerCount : EulerBound (W.rectangle a b l r) 3 (boundaryCard A B-p.q)
  support {i j} : coeff p i j ≠ 0 → ∃f, ExtendsColors W a b l r p.source p.target f i j
  unique_coeff {i j f} : ExtendsColors W a b l r p.source p.target f i j →
     IsUniqueExtension W a b l r p.source p.target i j f →
      coeff p i j ≠ 0 ∧ (i = p.source.basedComplex.baseState → j = p.target.basedComplex.baseState → coeff p i j = 1)
  degree_eq {i j f} : ExtendsColors W a b l r p.source p.target f i j → homDegree p.source i = homDegree p.target j

include e m in
theorem BoundaryReadings.exists_realizingMap (p : AdmitsProjection W a b l r) :
  ∃k : MovieMap A B, k.source = u ∧ k.target = v ∧ RealizesMap W a b l r k := by
 obtain ⟨f, h, y, z⟩ := (e.exists_chainMap p).exists_normalized_map (e.colorRelation_degree m)
 let b' : MovieMap A B := ⟨u, v, boundaryCard A B-χ (W.rectangle a b l r), f, h⟩
 have q {i j g} (n : ExtendsColors W a b l r u v g i j) : f j.val i.val ≠ 0 :=
    (z ⟨(i, j), n.fits e⟩).mpr ⟨_, n⟩
 refine ⟨b', rfl, rfl, e, ?_, ?_, fun {i j g} n _ => ⟨q n, ?_⟩, ?_⟩
 · rw [show b'.q = _ from rfl, sub_sub_cancel]
   exact ⟨m.1.compact, (m.1.weaken (show 2 ≤ 3 by omega)).finiteBelow, rfl⟩
 · intro i j a
   exact (z ⟨(i, j), compatible_of_coeff_ne_zero a⟩).mp a
 · rintro rfl rfl; exact y
 intro i j g k
 have v := (Lee.Complexes.ChainComplex.hom_support h (q k)).height
 rw [zero_add] at v
 exact v.symm

namespace RealizesMap
variable {s t : MovieMap A B}

abbrev boundaryReadings (p : RealizesMap W a b l r s) := p.toBoundaryReadings

lemma base_coeff (k : RealizesMap W a b l r s) (n : UniqueExtension W a b l r s.source s.target) :
    coeff s s.source.basedComplex.baseState s.target.basedComplex.baseState = 1 :=
    (k.unique_coeff k.boundaryReadings.extends_zero_colors
        (fun _ h => n _ _ _ _ h k.boundaryReadings.extends_zero_colors)).2 rfl rfl

lemma q_eq (k : RealizesMap W a b l r s) : s.q = boundaryCard A B-χ (W.rectangle a b l r) := by
  rw [k.eulerCount.euler_eq, sub_sub_cancel]

lemma equivalent (j : RealizesMap W a b l r s) (k : RealizesMap W a b l r t)
    (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
      (n : AdmitsProjection W a b l r) :
    s.Homotopic t := by
 cases s; cases t; cases j.south.word_eq k.south; cases j.north.word_eq k.north;cases (j.q_eq.trans k.q_eq.symm)
 apply MovieMap.Homotopic.mk
 have h := j.boundaryReadings.colorRelation_degree m
 rw [←j.q_eq] at h
 exact (j.boundaryReadings.exists_chainMap n).unique h ‹_› ‹_›
   ((j.base_coeff (j.boundaryReadings.uniqueExtension m)).trans (k.base_coeff (k.boundaryReadings.uniqueExtension m)).symm)
   fun _ e => e.elim (fun x => j.support x) (fun x => k.support x)

lemma transport (j : RealizesMap W a b l r s) (p : s.Homotopic t) : RealizesMap W a b l r t := by
   cases p
   rename_i h
   exact ⟨j.boundaryReadings, j.eulerCount, fun {i k} x => j.support fun y => x
       ((h.eq_on_isolated i.prop k.prop).symm.trans y),
    fun {i k f} g p => by
      have w := j.unique_coeff g p
      exact ⟨fun x => w.1 ((h.eq_on_isolated i.prop k.prop).trans x),

         fun l t => (h.eq_on_isolated i.prop k.prop).symm.trans (w.2 l t)⟩, j.degree_eq⟩

end RealizesMap

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open Lee.Complexes Lee.Complexes.ChainComplex
open OAI.Topology.AlexanderSpanier
variable {W : FramedSurface} {a b l r : ℝ} {A B : OrientedBoundary} {u v : Word A B}

namespace BoundaryReadings
variable (e : BoundaryReadings W a b l r u v)
  (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
  (n : AdmitsProjection W a b l r)
include e m n

theorem realizesMap_iff_colorRelation
    {q} (w : q = boundaryCard A B - Topology.AlexanderSpanier.χ (W.rectangle a b l r))
    {f : u.basedComplex.complex.Matrices v.basedComplex.complex}
    (i : f ∈ u.basedComplex.complex.Hom v.basedComplex.complex 0 q) :
    RealizesMap W a b l r (MovieMap.mk u v q f i) ↔
    atBoth f (u.basedComplex.basePair v.basedComplex) = 1 ∧
      ∀ x, atBoth f x ≠ 0 → colorRelation W a b l r u v x := by
  constructor
  · intro d
    exact ⟨d.base_coeff (e.uniqueExtension m), fun _ h => d.support h⟩
  intro h
  obtain ⟨⟨_, _, c, g, j⟩, y, z, k⟩ := e.exists_realizingMap m n
  dsimp at y z
  cases y
  cases z
  cases w.trans k.q_eq.symm
  apply k.transport
  exact .mk ((e.exists_chainMap n).unique (A := colorRelation W a b l r u v)
      ((show boundaryCard A B - Topology.AlexanderSpanier.χ (W.rectangle a b l r) =
          c from k.q_eq.symm) ▸ e.colorRelation_degree m) j i
    ((k.base_coeff (e.uniqueExtension m)).trans h.1.symm) fun _ y => y.elim (fun l => k.support l) (h.2 _))

omit n in

theorem colorRelation_full
    (d : b0 (W.rectangle a b l r) = b0 (W.border a b l r))
    (x : u.basedComplex.CompatiblePairs v.basedComplex) : colorRelation W a b l r u v x := by
  classical
  by_contra w
  have h := Fintype.card_subtype_lt w
  rw [e.border_card m, e.card_colorRelation m, d] at h
  exact (Nat.lt_irrefl _) h

end BoundaryReadings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Set Filter _root_.Topology
open scoped Matrix Classical
open Lee.BasedTangle Lee.Diagram
open OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
variable {W : FramedSurface} {a b l r : ℝ} {A B : OrientedBoundary} {u v : Word A B}

namespace BoundaryReadings

variable (e : BoundaryReadings W a b l r u v)
include e

local notation "Fence" => W.border a b l r
local notation "Court" => W.rectangle a b l r

abbrev boundaryColoring (x : u.basedComplex.CompatiblePairs v.basedComplex) : BoolMap Fence := by
 classical
 exact BoolMap.ofContinuousOn _ (e.exists_boundary_coloring x).choose_spec.1

omit e in
theorem boundary_subset (_e : BoundaryReadings W a b l r u v) :
    W.border a b l r ⊆ W.rectangle a b l r :=
  (sdiff_subset : W.border a b l r ⊆ W.rectangle a b l r)

theorem colorRelation_iff_extends (x : u.basedComplex.CompatiblePairs v.basedComplex) :
    colorRelation W a b l r u v x ↔
      ∃ g : BoolMap Court, BoolMap.restrict g e.boundary_subset = e.boundaryColoring x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, n⟩
    let s : BoolMap Court := BoolMap.ofContinuousOn f n.cont
    have h := (e.states_eq_iff_agree_boundary (n.cont.mono sdiff_subset)
      (e.exists_boundary_coloring x).choose_spec.1 n.bottom n.top
      (e.exists_boundary_coloring x).choose_spec.2.1 (e.exists_boundary_coloring x).choose_spec.2.2).mp ⟨rfl, rfl⟩
    refine ⟨s, ContinuousMap.ext fun t => ?_⟩
    exact Eq.trans (BoolMap.extend_apply s (e.boundary_subset t.prop)) (h t.prop)
  rintro ⟨g, d⟩
  have h : EqOn (e.exists_boundary_coloring x).choose g.extend Fence := by
    intro t p
    exact congrArg (fun v : BoolMap Fence => v ⟨t, p⟩) d.symm
  refine ⟨g.extend, BoolMap.continuousOn_extend _, ?_, ?_⟩
  · exact ColoredSlice.goes (e.exists_boundary_coloring x).choose_spec.2.1 (h.mono e.border_a)
  exact ColoredSlice.goes (e.exists_boundary_coloring x).choose_spec.2.2 (h.mono e.border_b)

variable (m : RectangleEulerCount (W.rectangle a b l r) (W.border a b l r))
include m

omit e in
theorem finite_surface_colors : Finite (BoolMap Court) :=
  Nat.finite_of_card_ne_zero (by rw [m.2.1]; positivity)

omit e in
theorem finite_boundary_colors : Finite (BoolMap Fence) :=
  Nat.finite_of_card_ne_zero (by rw [m.2.2.1]; positivity)

/-- Exact support criterion. -/
theorem colorRelation_iff_test (x : u.basedComplex.CompatiblePairs v.basedComplex) :
    letI := finite_boundary_colors m
    letI := finite_surface_colors m
    colorRelation W a b l r u v x ↔ ∀ i j, Quasicomponent.inclusion e.boundary_subset i =
      Quasicomponent.inclusion e.boundary_subset j →
      boolMapEquiv (e.boundaryColoring x) i = boolMapEquiv (e.boundaryColoring x) j := by
 let := finite_boundary_colors m
 let := finite_surface_colors m
 exact (e.colorRelation_iff_extends x).trans (extends_iff _ _)

/-- Pointwise version avoiding local instance arguments entirely. -/
theorem colorRelation_iff_points (x : u.basedComplex.CompatiblePairs v.basedComplex) :
    colorRelation W a b l r u v x ↔ ∀ i j : Fence,
      Quasicomponent.mk Court (Set.inclusion e.boundary_subset i) = Quasicomponent.mk Court
        (Set.inclusion e.boundary_subset j) →
      e.boundaryColoring x i = e.boundaryColoring x j := by
  let := finite_surface_colors m
  let := finite_boundary_colors m
  apply Iff.trans (e.colorRelation_iff_test m x)
  refine ⟨fun h i j q => h (Quasicomponent.mk Fence i) (Quasicomponent.mk Fence j) ?_,
      fun k i j h => ?_⟩
  · simpa only [Quasicomponent.inclusion_mk] using q
  obtain ⟨i, rfl⟩ := mk_surjective i
  obtain ⟨j, rfl⟩ := mk_surjective j
  exact k _ _ (by simpa only [Quasicomponent.inclusion_mk] using h)

variable (n : AdmitsProjection W a b l r)
include n

lemma realizesMap_iff_component_condition
    {q} (w : q = boundaryCard A B - χ Court) {f : u.basedComplex.complex.Matrices
        v.basedComplex.complex}
    (i : f ∈ u.basedComplex.complex.Hom v.basedComplex.complex 0 q) :
    RealizesMap W a b l r (MovieMap.mk u v q f i) ↔
    atBoth f (u.basedComplex.basePair v.basedComplex) = 1 ∧
      ∀ (x : u.basedComplex.CompatiblePairs v.basedComplex), atBoth f x ≠ 0 → ∀ S T : Fence,
       Quasicomponent.mk Court (Set.inclusion e.boundary_subset S) = Quasicomponent.mk Court
         (Set.inclusion e.boundary_subset T) → e.boundaryColoring x S = e.boundaryColoring x T := by
  exact (e.realizesMap_iff_colorRelation m n w i).trans (and_congr_right fun _ => forall₂_congr
      fun x _ => e.colorRelation_iff_points m x)

end BoundaryReadings

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace SignedColorCount
variable {A B : OrientedBoundary} {n : ℕ}

def sum (A : OrientedBoundary) (F : Bool→Bool→ℤ) (v w : Orientations A.n) :=
   ∑i, (if A.directions i = true then F (v i) (w i) else - F (v i) (w i))

open Lee.Diagram.Position

lemma sum_insertPair {i : Position n} {x y : _} (F) {a b c d}
   (h : CupDirections i x y) (e : FoldColors i a b) (u : FoldColors i c d) :
   sum ⟨_, x⟩ F a c = sum ⟨_, y⟩ F b d := by
 unfold sum
 obtain ⟨g, rfl⟩ := h
 obtain ⟨rfl, v⟩ := e
 obtain ⟨rfl, w⟩ := u
 rw[←(i.insertPairEquiv.sum_comp)]
 have hin (k : Fin n) : i.insertPairEquiv (.inl k) = i.skipPair k := rfl
 have ht : i.insertPairEquiv (.inr true) = i.top := rfl
 have hb : i.insertPairEquiv (.inr false) = i.bot := rfl
 simp [Fintype.sum_sum_type, hin, ht, hb, g, w, v]

 cases y i.top<;>simp

lemma sum_fold (F) (s : Step A B) {a b c d} (p : stepColors s a b) (q : stepColors s c d) :
    sum A F a c = sum B F b d := by
 cases s
 · exact sum_insertPair _ ‹_› p q
 · exact (sum_insertPair _ ‹_› p q).symm
 cases p;cases q
 rename_i n i e x y g
 subst y
 unfold sum
 exact (Equiv.sum_comp (Permutation.swap i) _).symm

lemma sum_invariant (F) (x : Word A B) (i j) :
  sum A F (LeftColors x i) (LeftColors x j) = sum B F (RightColors x i) (RightColors x j) := by
 induction x
 · rename_i A
   exact congrArg₂ (sum A F) ((uniqueColorExtension_nil A).2 ..|>.mpr ⟨_, rfl, rfl⟩)
     ((uniqueColorExtension_nil A).2 ..|>.mpr ⟨_, rfl, rfl⟩)
 rename_i A D B s x ih
 obtain ⟨i, rfl⟩ := (concatState (singletonWord s) x).surjective i
 obtain ⟨j, rfl⟩ := (concatState (singletonWord s) x).surjective j
 simp only [concatState_left, concatState_right]
 rw[←ih, sum_fold _ s ((uniqueColorExtension_singleton s).2 .. |>.mpr ⟨_, rfl, rfl⟩)
     ((uniqueColorExtension_singleton s).2 ..|>.mpr ⟨_, rfl, rfl⟩)]
 unfold LeftColors RightColors
 exact congrArg₂ (sum D F) (congrArg _ (BasedComplex.middle_colors_eq ..))
   (congrArg _ (BasedComplex.middle_colors_eq ..))

def inputs (A : OrientedBoundary) (b : Bool) : Finset (Fin A.n) :=
  Finset.univ.filter fun i => A.directions i = b

lemma count (A : OrientedBoundary) (F) (v w) :
   sum A F v w = ∑i ∈ inputs A true, F (v i) (w i) -
       ∑i ∈ inputs A false, F (v i) (w i) := by
 unfold inputs sum
 rw [Finset.sum_filter, Finset.sum_filter, ←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl; intro i _
 cases A.directions i<;>simp

variable (x : Word A B)

lemma card_split : (A.n : ℤ) = (inputs A true).card+((inputs A false).card : ℤ) := by
 have t : Disjoint (inputs A true) (inputs A false) := Finset.disjoint_left.mpr (by simp [inputs])
 rw[←Nat.cast_add, ←Finset.card_union_of_disjoint t,
    show _ ∪ _ = Finset.univ by ext i;cases h:A.directions i<;>simp [inputs,h]]
 simp

include x
lemma card_inputs_eq_boundaryCard :
    (inputs A true).card + ((inputs B false).card : ℤ) = boundaryCard A B := by
 have t := sum_invariant (fun _ _ => 1) x x.basedComplex.baseState x.basedComplex.baseState
 rw[count, count] at t
 simp at t
 linarith [@card_split A, @card_split B, two_mul_boundaryCard x]

omit x in
lemma agree_on_inputs (a b : Orientations n) (s : Finset (Fin n))
   (h : (∑i ∈ s, if a i = b i then (0 : ℤ) else 1) = 0) : ∀i ∈ s, a i = b i := by
 have u:∀i∈s, 0≤ if a i=b i then (0:ℤ) else 1:=by intros;split<;>simp
 simpa using (Finset.sum_eq_zero_iff_of_nonneg u).mp h

lemma boundary_colors_eq (i j : x.basedComplex.IsolatedState)
   (u : ∀k ∈ inputs A true, LeftColors x i k = LeftColors x j k)
   (v : ∀k ∈ inputs B false, RightColors x i k = RightColors x j k) :
   leftColors i.val = leftColors j.val ∧ rightColors i.val = rightColors j.val := by
 have t := sum_invariant (fun x y => if x = y then 0 else 1) x i j
 rw [count, count] at t
 have p {n} {a b : Orientations n}(s : Finset _)(e : ∀i ∈ s, a i = b i) :
     (∑i ∈ s, if a i = b i then (0 : ℤ) else 1) = 0 := Finset.sum_eq_zero (fun _ k => ite_eq_left (e _ k))
 rw[p _ u, p _ v, sub_zero, zero_sub] at t
 have m {a b:ℤ} (q:-a=b) (x:0≤a)(y:0≤b) : a=0∧b=0:=by omega
 have nn {n} (a b : Orientations n)(s : Finset _) :
     0 ≤ (∑i ∈ s, if a i = b i then (0 : ℤ) else 1) :=
    Finset.sum_nonneg fun i _=> by split<;>simp

 obtain ⟨q, r⟩ := m t (nn ..) (nn ..)
 constructor
 · exact (toBoundaryColors _).injective (funext fun k => if h : A.directions k =
       true then u k (by simp [inputs, h]) else
    agree_on_inputs _ _ _ q _ (by simpa [inputs] using h))
 exact (toBoundaryColors _).injective (funext fun k => if h : B.directions k =
     false then v k (by simp [inputs, h]) else
    agree_on_inputs _ _ _ r _ (by simpa [inputs] using h))

lemma card_states_le (h : BasedEquiv.Thin x.basedComplex) :
   Fintype.card x.basedComplex.IsolatedState ≤ 2^(boundaryCard A B).toNat := by
 let f (i : x.basedComplex.IsolatedState) : (inputs A true⊕inputs B false)→Bool :=
    Sum.elim (fun k => LeftColors x i k.val) (fun k => RightColors x i k.val)
 have j := Fintype.card_le_of_injective f (fun i j t => h _ _ (boundary_colors_eq _ _ _
   (fun k e => congrFun t (.inl ⟨_, e⟩)) (fun k e => congrFun t (.inr ⟨_, e⟩))))
 rw [←card_inputs_eq_boundaryCard x, ←Nat.cast_add, Int.toNat_natCast]; simpa using j

end SignedColorCount

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Lee.Diagram Lee.BasedTangle Set Filter
open scoped Classical _root_.Topology

namespace DegreeBounds
open Lee Lee.Complexes Lee.Tangle Lee.Complexes.Matching Lee.Complexes.ChainComplex
variable {A B : OrientedBoundary} (x y : Word A B)
variable {q : ℤ} {r : x.basedComplex.CompatiblePairs y.basedComplex →Prop}

lemma nonneg (d : BasedEquiv.Thin x.basedComplex) (t : BasedEquiv.Thin y.basedComplex)
    (h : SupportDegree x.basedComplex y.basedComplex (boundaryCard A B) q r) :
   0 ≤ q ∧ (q = 0→ ∀z, r z) := by
 obtain ⟨c, k, m, n, v⟩ := h.card_degree
 have e :
     Fintype.card (x.basedComplex.CompatiblePairs y.basedComplex) ≤
       Fintype.card x.basedComplex.IsolatedState :=
    Fintype.card_le_of_injective (fun p => p.val.1) (by
      rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i, l⟩, y⟩ rfl
      cases t j l ⟨x.1.symm.trans y.1, x.2.symm.trans y.2⟩;rfl)
 have m1 : c ≤ (boundaryCard A B).toNat := (Nat.pow_le_pow_iff_right (by decide)).mp
      (m ▸ (e.trans (SignedColorCount.card_states_le _ d)))
 have m2 : Fintype.card {z//r z} ≤ Fintype.card (x.basedComplex.CompatiblePairs y.basedComplex) :=
   Fintype.card_le_of_injective _ Subtype.val_injective
 rw[m, n] at m2
 have m3 : k ≤ c := (Nat.pow_le_pow_iff_right (by decide)).mp m2
 have w := SignedColorCount.card_inputs_eq_boundaryCard x
 refine ⟨by omega, fun l z => ?_⟩
 have p:Fintype.card {z//r z}= Fintype.card (x.basedComplex.CompatiblePairs y.basedComplex):=by rw[n,m,show c=k by omega]

 obtain ⟨⟨a, v⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card Subtype.val).mpr
      ⟨Subtype.val_injective, p⟩).surjective z
 exact v

lemma maps_equivalent {r f g} (h : f ∈ Hom x.basedComplex.complex y.basedComplex.complex 0 0)
    (b : g ∈ Hom x.basedComplex.complex y.basedComplex.complex 0 0)
    (u : f y.basedComplex.baseState.val x.basedComplex.baseState.val =
        g y.basedComplex.baseState.val x.basedComplex.baseState.val)
    (d : BasedEquiv.Thin x.basedComplex) (t : BasedEquiv.Thin y.basedComplex)
    (a : SupportDegree x.basedComplex y.basedComplex (boundaryCard A B) 0 r)
      (w : SupportRigidity x.basedComplex y.basedComplex (boundaryCard A B)) :
    Homotopic x.basedComplex.complex y.basedComplex.complex 0 0 f g :=
     w.unique a h b u fun z _ => (nonneg _ _ d t a).2 rfl z

lemma preserves_start
 (p : x.State≃y.State)
 {u : GradedEquiv x.basedComplex.complex.gradedSum y.basedComplex.complex.gradedSum 0 0}
   (h : u.forwardMap ∈ Hom x.basedComplex.complex y.basedComplex.complex 0 0) (g : u.stateEquiv = p)
   (t : BasedEquiv.Thin y.basedComplex) :
   p x.basedComplex.baseState.val = y.basedComplex.baseState.val := by
 subst p
 have i := x.basedComplex.baseState.prop

 have e : (y.basedComplex.complex.d*u.forwardMap) = (u.forwardMap*x.basedComplex.complex.d) := by
    have a := sub_eq_zero.mp ((mem_hom_iff ..).mp h).2
    simpa using a
 have m (i j) :
     y.basedComplex.complex.d (u.stateEquiv i) (u.stateEquiv j)*u.scale j.fst =
       u.scale i.fst*x.basedComplex.complex.d i j :=
   ((WeightedEmbedding.mul_matrix ..).symm.trans (congrFun (congrFun e _) j)).trans
     (WeightedEmbedding.matrix_mul x.basedComplex.complex.d u.stateEquiv.toEmbedding _ j i)
 have v :
     Contraction.Isolated y.basedComplex.complex.d (u.stateEquiv x.basedComplex.baseState.val) := by
    constructor
    · intro p; obtain ⟨p, rfl⟩ := u.stateEquiv.surjective p
      have q := m p x.basedComplex.baseState.val
      rw [i.1, mul_zero] at q
      exact (mul_eq_zero.mp q).resolve_right (u.scale_ne_zero _)
    intro p; obtain ⟨p, rfl⟩ := u.stateEquiv.surjective p
    have q := m x.basedComplex.baseState.val p
    rw [i.2, mul_zero] at q
    exact (mul_eq_zero.mp q).resolve_right (u.scale_ne_zero _)
 have s :=
   BasedComplex.same_fill (x := x.basedComplex.baseState) (y := ⟨_, v⟩) h
     (u.forward_apply _ ▸ u.scale_ne_zero _)
 exact congrArg Subtype.val (t ⟨_, v⟩ y.basedComplex.baseState
    ⟨(s.1.symm.trans x.basedComplex.left).trans y.basedComplex.left.symm, (s.2.symm.trans x.basedComplex.right).trans y.basedComplex.right.symm⟩)

end DegreeBounds

end

end OAI.Geometry.Skein.Projection
