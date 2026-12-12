import OAI.Geometry.Skein.Projection.SurfaceCharts
import OAI.Topology.AlexanderSpanier.PlanarEuler

/-!
Compute Euler characteristics of strips, boundary strands and projected rectangles by gluing along
fibers.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open scoped Classical
open OAI.Topology.AlexanderSpanier
open Lee.Diagram

variable {A B : OrientedBoundary} {l r c : ℝ} {S : OrientedCurve} {f : StrandGraphs S l c A}

lemma OrientedCurve.eulerCount (S : OrientedCurve) {c : ℝ} {s : ℤ}
    (h : EulerBound (S.fiber c) 1 s) :
   EulerBound (S.band c c) 1 s := by
 convert h.image (f := fun w => (c, w)) (continuous_const.prodMk continuous_id).continuousOn
   (fun _ _ _ _ v => congrArg Prod.snd v)
 ext ⟨x, y, z⟩; simp [band, OrientedCurve.restrict, OrientedCurve.fiber, eq_comm, and_comm]; grind

lemma StrandGraphs.eulerCount (f : StrandGraphs S l c A) {s : ℤ} (h : EulerBound (S.fiber c) 1 s) :
  EulerBound (S.band l c) 2 s := by
 let u := uIcc l c
 let g i v : Space := (v, f.graph v i)
 let K (R : Finset (Fin A.n)) := S.band c c ∪ ⋃i ∈ R, g i '' u
 suffices ∀R, EulerBound (K R) 2 s by
   convert this .univ
   ext ⟨x, y⟩
   by_cases d : x = c
   · subst x
     simp [K, g, OrientedCurve.band, OrientedCurve.restrict, u]
     exact fun i m => m ▸ f.limit_mem _
   simp [K, g, u, OrientedCurve.band, OrientedCurve.restrict, d]
   constructor
   · rintro ⟨a, b⟩
     obtain ⟨i, e⟩ := (f.sorted _ b d).range_eq_fiber ▸ (show y ∈ S.fiber x from a)
     exact ⟨b, i, e⟩
   rintro ⟨b, i, rfl⟩; exact ⟨(f.sorted _ b d).mem _, b⟩
 intro R
 induction R using Finset.induction_on with
 | empty=>simpa [K] using (S.eulerCount h).weaken (m:=2) (by decide)
 | @insert i R ne ih=>
    have a : EulerBound (g i '' u) 1 1 :=
       (EulerBound.convex isCompact_uIcc (convex_Icc ..) ⟨_, left_mem_uIcc⟩).image
          (continuous_id.continuousOn.prodMk (f.continuousOn i)) (fun _ _ _ _ v => congrArg Prod.fst v)
    have b : K R∩g i '' u = {g i c} := by
       refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨.inl (by simp [OrientedCurve.band, OrientedCurve.restrict, g];exact f.limit_mem _), c, right_mem_uIcc, rfl⟩)
       rintro _ ⟨v, x, h, rfl⟩; by_cases d : x = c
       · subst x;simp
       exfalso;rcases v with v|v
       · apply d;simpa using v.2
       obtain ⟨j, y, z, _, eq⟩ := Set.mem_iUnion₂.mp v
       have p : z = x := congrArg Prod.fst eq
       subst z
       exact ne (((f.sorted _ h d).strictMono_y.injective (congrArg (fun a : Space => a.2.1) eq)) ▸
           y)
    rw [show K (insert i R) = K R∪g i '' u from by simp [K, union_comm, union_left_comm]]
    convert ih.union (a.weaken (m := 2) (by decide)) (b.symm ▸ (EulerBound.singleton _)) using 1; omega

lemma OrientedCurve.eulerCount_union {e v u : ℤ}
    (j : l < c) (k : c < r) (t : EulerBound (S.band l c) 2 e) (h : EulerBound (S.band c r) 2 v)
    (b : EulerBound (S.fiber c) 1 u) :
   EulerBound (S.band l r) 2 (e+v-u) := by
 have q : S.band l c∩S.band c r = S.band c c := by
    simp [band, OrientedCurve.restrict, uIcc_of_lt j, uIcc_of_lt k]
    ext; simp; grind
 convert t.union h (q.symm ▸ S.eulerCount b)
 simp [band, OrientedCurve.restrict, uIcc_of_lt j, uIcc_of_lt k, uIcc_of_lt (j.trans k)]
 ext;simp; grind

lemma eulerCount_fiber {n} {f : Fin n→TransversePlane} (e : S.fiber c = range f) (j : Injective f) :
    EulerBound (S.fiber c) 1 n := by
 rw [e]; simpa [ncard_range_of_injective j] using EulerBound.finiteSet (finite_range f)

lemma OrderedFiber.eulerCount {p} (s : OrderedFiber S c A p) : EulerBound (S.fiber c) 1 A.n :=
   eulerCount_fiber s.range_eq_fiber fun _ _ z => s.strictMono_y.injective (congrArg Prod.fst z)

lemma FoldLimits.eulerCount {a b : ℝ} {n} {i : Position n} {x y} {f : StrandGraphs S a c ⟨n, x⟩}
    {g : StrandGraphs S b c ⟨n+2, y⟩}
    (h : FoldLimits i f g) :
    EulerBound (S.fiber c) 1 ((n : ℤ)+1) := by
 let p := g.graph c
 let J := ({i.bot} : Set (Fin (n+2)))ᶜ
 have j : InjOn p J := by
    intro a la b lb d
    rcases lt_trichotomy a b with w|w|w
    exacts [(lb (h.unique_pair w d).2).elim, w, (la (h.unique_pair w d.symm).2).elim]
 have s : p '' J = S.fiber c := by
   rw [h.fiber_eq_range]
   refine Subset.antisymm (image_subset_range ..) ?_
   rintro _ ⟨x, rfl⟩
   by_cases e : x = i.bot
   · subst x; exact ⟨i.top, i.top_ne_bot, h.fold⟩
   exact ⟨_, e, rfl⟩
 rw [←s]
 convert EulerBound.finiteSet ((Set.toFinite J).image p) using 1
 rw [j.ncard_image, show J = _ from rfl, ncard_compl]
 simp

lemma ElementaryStrip.eulerCount {x : Word A B} (s : ElementaryStrip S l r x) :
   ∃k : ℤ, EulerBound (S.band l r) 2 k ∧ 2*k = A.n+B.n := by
 cases s with
 | regularStrip f=> exact ⟨_,f.toStrandGraphs.eulerCount f.sorted_right.eulerCount,by omega⟩
 | @box _ c f s o =>
   suffices ∃k : ℤ, EulerBound (S.fiber c) 1 k ∧ 2*k = A.n+B.n by
      obtain ⟨_, g, e⟩ := this
      exact ⟨_, OrientedCurve.eulerCount_union f.lower f.upper (f.left.eulerCount g)
        ((show S.band r c = S.band c r from by simp [OrientedCurve.band, uIcc_comm]) ▸ f.right.eulerCount g) g,
        by omega⟩
   cases s with
   | cup => exact ⟨_,FoldLimits.eulerCount o, by simp;omega⟩
   | cap => exact ⟨_,FoldLimits.eulerCount o, by simp;omega⟩
   | cross =>
     exact ⟨_, eulerCount_fiber (CrossingLimits.fiber_eq_range o) (CrossingLimits.inj o), by simp;omega⟩

lemma ReadsStates.eulerCount {x : Word A B} {f} {j} (s : ReadsStates S f l r x j) :
   ∃k : ℤ, EulerBound (S.band l r) 2 k ∧ 2*k = A.n+B.n := by
 induction s with
 | box p=> exact p.eulerCount
 | chain y z h t =>
   obtain ⟨_, h, u⟩ := h; obtain ⟨_, t, v⟩ := t
   exact ⟨_, OrientedCurve.eulerCount_union y.ends.1 z.ends.1 h t y.ends.2.2.choose_spec.eulerCount,
       by omega⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open scoped Classical
open OAI.Topology.AlexanderSpanier
open Lee.Diagram

namespace FramedSurface

def verticalSide (W:FramedSurface) (a b x:ℝ) := W.slab a b ∩ {v|v.2.1=x}

def horizontalSide (W:FramedSurface) (t l r:ℝ) : Set SpaceTime:= {v|v.1=t ∧ v∈W.support ∧ v.2.1∈Icc l r}

def verticalCurve (W : FramedSurface) (x : ℝ) : OrientedCurve where
 support:={v|(v.1,x,v.2)∈W.support}
 direction v := (W.slice v.1).curve.direction (x, v.2)

end FramedSurface
variable {W : FramedSurface} {A B : OrientedBoundary} {a b l r x t : ℝ}

lemma BoundaryStrands.eulerCount (d : a < b) (p : BoundaryStrands W a b x A) :
    EulerBound (W.verticalSide a b x) 2 A.n := by
 let T := W.verticalCurve x
 let f:StrandGraphs T a b A:=⟨boundaryPoint W x A,d.ne,by rw [uIcc_of_lt d];exact p.cont,
    fun _ => (p.all _ (right_mem_Icc.mpr d.le)).mem _,
    fun _ h _ =>
       let s := p.all _ (uIcc_of_lt d ▸ h)
       ⟨s.range_eq_fiber, s.strictMono_y, s.directions⟩⟩
 have v : EulerBound (T.band a b) 2 A.n :=
   f.eulerCount (p.all _ (right_mem_Icc.mpr d.le)).eulerCount
 convert v.image (f := fun v : Space => (v.1, x, v.2)) (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
    (fun _ _ _ _ t => Prod.ext (congrArg (fun w : SpaceTime => w.1) t) (congrArg (fun w : SpaceTime => w.2.2) t))

 ext ⟨y, z, w, s⟩;simp [FramedSurface.verticalSide, FramedSurface.slab, T, FramedSurface.verticalCurve, OrientedCurve.band, OrientedCurve.restrict, uIcc_of_lt d]; grind

lemma BoundaryStrands.eulerCount_corner (d : l ≤ x ∧ x ≤ r) (m : t ∈ Icc a b)
    (p : BoundaryStrands W a b x A) :
   EulerBound (W.verticalSide a b x∩W.horizontalSide t l r) 1 A.n := by
 convert (p.all t m).eulerCount.image (f := fun y : TransversePlane => (t, x, y))
   (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
   (fun _ _ _ _ v => congrArg (fun u : SpaceTime => u.2.2) v)
 ext ⟨y, z, w, s⟩;simp [FramedSurface.verticalSide, FramedSurface.slab, FramedSurface.horizontalSide, OrientedCurve.fiber, FramedCurve.curve, FramedSurface.slice]; grind

lemma ReadsMovie.post {y : Word A B} (j : ReadsMovie (W.slice t).curve l r y) :
    ∃k : ℤ, EulerBound (W.horizontalSide t l r) 2 k ∧ 2*k = A.n+B.n := by
 obtain ⟨_, u, c⟩ := j.eulerCount
 refine ⟨_, ?_, c⟩
 convert u.image (f := fun y => (t, y)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ _ _ z => congrArg Prod.snd z)
 ext ⟨v, x, y, z⟩;simp [OrientedCurve.band, OrientedCurve.restrict, FramedCurve.curve, FramedSurface.slice, FramedSurface.horizontalSide, uIcc_of_lt j.ends.1]; grind

lemma BoundaryStrands.eulerCount_endpoints (d : (l ≤ x ∧ x ≤ r)) (p : BoundaryStrands W a b x A)
   (j : a < b) :
 EulerBound (W.verticalSide a b x ∩ (W.horizontalSide a l r ∪ W.horizontalSide b l r)) 1
   (A.n+(A.n : ℤ)) := by
 rw [Set.inter_union_distrib_left]
 exact (p.eulerCount_corner d (left_mem_Icc.mpr j.le)).disjoint_union
    (p.eulerCount_corner d (right_mem_Icc.mpr j.le))
    (disjoint_left.mpr fun _ y z => j.ne (y.2.1.symm.trans z.2.1))

lemma border_count {m n : Word A B} (d : a < b)
   (p : BoundaryStrands W a b l A) (q : BoundaryStrands W a b r B)
   (h : ReadsMovie (W.slice a).curve l r m) (g : ReadsMovie (W.slice b).curve l r n) :
   EulerBound (W.border a b l r) 2 0 := by
 let U := W.verticalSide a b l; let V := W.verticalSide a b r
 let K := W.horizontalSide a l r; let L := W.horizontalSide b l r
 have x := h.ends.1
 have u : Disjoint U V := disjoint_left.mpr fun _ y z => x.ne (y.2.symm.trans z.2)
 have k : Disjoint K L := disjoint_left.mpr fun _ y z => d.ne (y.1.symm.trans z.1)
 have eq : W.border a b l r = U∪V∪(K∪L) := by
    ext;simp [FramedSurface.border, FramedSurface.rectangle, FramedSurface.slab, core, U, V, K, L, FramedSurface.verticalSide, FramedSurface.horizontalSide]
    grind
 rw [eq]
 obtain ⟨_, cp, cm⟩ := h.post
 obtain ⟨_, cq, cn⟩ := g.post
 have j : EulerBound ((U∪V) ∩ (K∪L)) 1 (((A.n : ℤ)+A.n)+(B.n+B.n)) := by
   rw [Set.union_inter_distrib_right]
   exact (p.eulerCount_endpoints ⟨le_rfl, x.le⟩ d).disjoint_union (q.eulerCount_endpoints
       ⟨x.le, le_rfl⟩ d)
     (u.mono inter_subset_left inter_subset_left)
 convert ((p.eulerCount d).disjoint_union (q.eulerCount d) u).union (cp.disjoint_union cq k) j using 1
 omega

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open Function Set _root_.Topology TopologicalSpace Filter
open scoped Classical
open OAI.Topology.AlexanderSpanier
open Lee.Diagram

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedSurface} {p : J} {a b l r : ℝ} {W : FramedSurface}

def RectangleEulerCount (S T : Set SpaceTime) : Prop :=
   EulerBound S 2 (2*(b0 S : ℤ)-b0 T) ∧ Nat.card (BoolMap S) = 2^b0 S ∧
   Nat.card (BoolMap T) = 2^b0 T ∧
   ∀f g : SurfaceColoring, ContinuousOn f S→ContinuousOn g S→EqOn f g T → EqOn f g S

open OAI.Topology.AlexanderSpanier

lemma rectangleEulerCount (h : RegularSlab σ p a b)
    (s : RegularBoundary (σ p) a b l r)
    (m : AdmitsProjection (σ p) a b l r)
    (bnd : EulerBound ((σ p).border a b l r) 2 0) :
    RectangleEulerCount ((σ p).rectangle a b l r) ((σ p).border a b l r) := by
 obtain ⟨d, e⟩ := m

 let S := (σ p).rectangle a b l r;let T := (σ p).border a b l r
 let K := d.projection '' S
 have j : InjOn d.projection S := fun _ i _ k v => e.2 ⟨i.1.2, i.1.1, i.2⟩ ⟨k.1.2, k.1.1, k.2⟩ v
 have c : IsCompact S := h.compact_rectangle.compact
 have δ : frontier K = d.projection '' T := frontier_image h s e
 have b : T ⊆ S := sdiff_subset
 have f : EulerBound (frontier K) 2 0 :=
   δ.symm ▸ bnd.image d.projection.continuous.continuousOn (j.mono b)
 let A : RegularRegion K :=
   ⟨c.image d.projection.continuous, closure_interior_image h s e, f.finiteBelow⟩
 have h := A.eulerBound_of_frontier_eq_zero f.euler_eq
 let eq {U : Set SpaceTime} (u : IsCompact U) (i : InjOn d.projection U) :
     U≃ₜ (d.projection '' U) :=
   letI := isCompact_iff_compactSpace.mp u
   (d.projection.continuous.continuousOn.domRestrict.isClosedEmbedding i.injective).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by ext; simp [image]))
 let w : S≃ₜK := eq c j
 have l := finiteBelow_homeomorph w.symm h.finiteBelow
 change RectangleEulerCount S T
 refine ⟨⟨c, l, ?_⟩, BoolMap.card c l, BoolMap.card bnd.compact bnd.finiteBelow, ?_⟩
 · unfold b0
   rw [betti_homeomorph w, betti_homeomorph ((eq bnd.compact (j.mono b)).trans
         (Homeomorph.setCongr δ.symm))]
   exact (hasEuler_homeomorph w.symm ⟨h.finiteBelow.finiteCohomology, h.euler_eq⟩).2
 intro g g' t t' m
 let k : BoolMap K := ⟨_, t.domRestrict.comp w.symm.continuous⟩
 let k' : BoolMap K := ⟨_, t'.domRestrict.comp w.symm.continuous⟩
 have q : k = k' := by
    apply RegularRegion.eq_of_eqOn_frontier A.compact
    rw [δ]
    rintro _ ⟨x, z, rfl⟩
    show k.extend (w ⟨x, b z⟩).val = k'.extend (w ⟨x, b z⟩).val
    rw [BoolMap.extend_apply _ (w ⟨x, b z⟩).prop,
        BoolMap.extend_apply _ (w ⟨x, b z⟩).prop]
    simp [k, k', m z]
 intro x j
 simpa [k, k'] using DFunLike.congr_fun q (w ⟨x, j⟩)

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

open Function Set _root_.Topology TopologicalSpace Filter
open scoped Classical
noncomputable section

open OAI.Topology.AlexanderSpanier
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedSurface} {p : J} {a b l r : ℝ} {W : FramedSurface}

theorem eulerCount_rectangle (h : RegularSlab σ p a b) (s : RegularBoundary (σ p) a b l r)
    (m : AdmitsProjection (σ p) a b l r) (bnd : EulerBound ((σ p).border a b l r) 2 0)
    {A B : Set SpaceTime} (i : (σ p).rectangle a b l r = A∪B) (u : IsCompact A) (v : IsCompact B)
      (e : Disjoint A B) :
 let T := (σ p).border a b l r ∩ A
 EulerBound A 2 (2*(b0 A : ℤ)-b0 T) ∧ EulerBound T 2 0 := by
 obtain ⟨d, ψ⟩ := m
 let Y := d.projection '' (σ p).rectangle a b l r
 have f : frontier Y = d.projection '' (σ p).border a b l r := frontier_image h s ψ
 have j : InjOn d.projection ((σ p).rectangle a b l r) :=
   fun _ i _ k e => ψ.2 ⟨i.1.2, i.1.1, i.2⟩ ⟨k.1.2, k.1.1, k.2⟩ e
 have c : EulerBound (frontier Y) 2 0 :=
   f.symm ▸ bnd.image d.projection.continuous.continuousOn (j.mono sdiff_subset)
 exact PlanarChart.eulerBound_slice bnd.compact sdiff_subset d.projection.continuous.continuousOn j
   ⟨h.compact_rectangle.compact.image d.projection.continuous, closure_interior_image h s ψ,
     c.finiteBelow⟩ f c.euler_eq i u v e

end

end OAI.Geometry.Skein.Projection
