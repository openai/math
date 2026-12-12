import OAI.Geometry.Skein.LeePhase.CoefficientFormula
import OAI.Geometry.Skein.Projection.BoundaryDegrees
import OAI.Geometry.Skein.Projection.ComponentColors
import OAI.Geometry.Skein.Projection.SlabPullback

/-!
Lee matrix entries are sums over surface colorings with prescribed boundary states, weighted using
the Euler characteristic of the colored part.
-/

/-! Connected-component combinatorial proof in the projected diagram. -/

namespace OAI.Geometry.Skein.Lee.ColoredMovie

open Function Equiv Fintype Set Filter _root_.Topology

open Lee Complexes Complexes.GradedSum Tangle Tangle.Boundary _root_.OAI.Geometry.Skein.Lee.Diagram Diagram.Position
  Complexes.ChainComplex ColoringSystem
open BasedTangle
open ExtremalSupport
open ExtremalSupport.SupportParity ExtremalSupport.SupportParity.FreeCoordinates
open scoped Matrix Classical _root_.Topology
open Projection OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
open Classical
noncomputable section
variable {m n : ℕ}

section
variable {X : Type}

def coloredPart (f : X→Bool) (s : Set X) := s∩f⁻¹' {true}

lemma coloredPart_congr {f g : X→Bool} {u : Set X} (h : EqOn f g u) :
    coloredPart f u = coloredPart g u :=
  Set.ext
    (fun
      x => by simp only [coloredPart, mem_inter_iff, mem_preimage, mem_singleton_iff]; exact and_congr_right fun v => (by rw [h v]))

def countTrue (p : Fin m→Bool) : ℕ:=∑ i, if p i then 1 else 0

end
section count
variable {a b c t : ℝ} {S : OrientedCurve} (f : Projection.Space→Bool)

def coloredFiber (S : OrientedCurve) (a : ℝ) (f : Projection.Space→Bool) :=
  coloredPart (fun x => f (a, x)) (S.fiber a)

lemma count_coloredFiber {A : OrientedBoundary} {p : Fin A.n→TransversePlane}
    (v : OrderedFiber S a A p) :
    EulerBound (coloredFiber S a f) 1 (countTrue (fun i => f (a, p i))) := by
 let W := Finset.univ.filter (fun i => f (a, p i))
 have t : coloredFiber S a f = p '' (W : Set (Fin A.n)) := by
   unfold coloredFiber coloredPart; rw [v.range_eq_fiber]; ext i;constructor
   · rintro ⟨⟨a, rfl⟩, b⟩; exact ⟨_, (by change a ∈ W; simp [W]; exact b), rfl⟩
   rintro ⟨x, h, rfl⟩; exact ⟨mem_range_self _, (show f _ = true from (Finset.mem_filter.mp h).2)⟩
 have u := EulerBound.finiteSet (W.finite_toSet.image p)
 rw [t];
 have H : Injective p := fun x y h => v.strictMono_y.injective (congrArg Prod.fst h)
 convert u using 1; rw [H.injOn.ncard_image, Set.ncard_coe_finset]; unfold countTrue;congr 1; rw [← Finset.sum_filter];simp [W]

lemma count_degenerateBand {a : ℝ} {k : ℤ} (j : EulerBound (coloredFiber S a f) 1 k) :
    EulerBound (coloredPart f (S.band a a)) 1 k := by
 convert j.image (f := fun x => (a, x)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ _ _ _ v => congrArg Prod.snd v)
 ext ⟨x, y, z⟩; simp [coloredPart, coloredFiber, OrientedCurve.band, OrientedCurve.restrict, OrientedCurve.fiber]; grind

lemma count_band_union {w} {n'} {u : ℤ} (j : a < b) (k : b < c)
    (e : EulerBound (coloredPart f (S.band a b)) 2 u)
    (v : EulerBound (coloredPart f (S.band b c)) 2 w) (x : EulerBound (coloredFiber S b f) 1 n') :
    EulerBound (coloredPart f (S.band a c)) 2 (u+w-n') := by
 have t:S.band a b∩S.band b c=S.band b b := by ext; simp [OrientedCurve.band, OrientedCurve.restrict, uIcc_of_lt j, uIcc_of_lt k];grind
 have z:coloredPart f (S.band a b)∩coloredPart f (S.band b c)=coloredPart f (S.band b b):=by unfold coloredPart;rw [←t]; ext; simp;tauto
 rw [OrientedCurve.band_union S j k, coloredPart, union_inter_distrib_right]; exact e.union v (z ▸ count_degenerateBand f x)

variable {A B : OrientedBoundary}
namespace RegularStrands

private lemma mem_band {g : StrandGraphs S a b A} (t : ℝ) (i : Fin A.n) (z : t ∈ uIcc a b) :
    (t, g.graph t i) ∈ S.band a b := by
 refine ⟨?_, z⟩; by_cases e : t = b
 · subst t; exact g.limit_mem i
 exact (g.sorted t z e).mem i

def endColor (g : StrandGraphs S a b A) := fun i => f (b, g.graph b i)

lemma color_constant (g : StrandGraphs S a b A) (h : ContinuousOn f (S.band a b)) (i : Fin A.n) {t}
    (q : t ∈ uIcc a b) :
    f (t, g.graph t i) = f (b, g.graph b i) :=
  isPreconnected_Icc.constant (f := fun t => f (t, g.graph t i))
    (h.comp (continuousOn_id.prodMk (g.continuousOn i)) (fun _ t => mem_band _ _ t)) q
    right_mem_uIcc

lemma count_initialFiber (g : StrandGraphs S a b A) (h : ContinuousOn f (S.band a b)) :
    EulerBound (coloredFiber S a f) 1 (countTrue (endColor f g)) := by
  convert count_coloredFiber f (g.sorted a left_mem_uIcc g.ne) using 1; rw [show endColor f g = (fun i => _) from Eq.symm (funext (fun i => color_constant f g h i left_mem_uIcc))]

lemma count_band (g : StrandGraphs S a b A) (h : ContinuousOn f (S.band a b)) {k : ℤ}
    (v : EulerBound (coloredFiber S b f) 1 k) :
    EulerBound (coloredPart f (S.band a b)) 2 k := by
 let u := uIcc a b; let M := (Finset.univ.filter (fun i => endColor f g i))
 let φ (i : Fin A.n)(t : ℝ) : Space := (t, g.graph t i)
 let K (R : Finset (Fin A.n)) := coloredPart f (S.band b b)∪ ⋃i ∈ R, φ i '' u
 have Q : K M = coloredPart f (S.band a b) := by
    ext ⟨x, y⟩; constructor
    · rintro (v|v)
      · obtain ⟨⟨H, r⟩, u⟩ := v
        change x ∈ uIcc b b at r; simp only [uIcc_self, mem_singleton_iff] at r; subst x
        exact ⟨⟨H, right_mem_uIcc⟩, u⟩
      obtain ⟨k, P, t, Q, c⟩ := Set.mem_iUnion₂.mp v
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      exact ⟨mem_band _ _ Q, Eq.trans (color_constant f g h k Q) (Finset.mem_filter.mp P).2⟩
    rintro ⟨⟨p, q⟩, s⟩
    by_cases r : x = b
    · subst x; exact .inl ⟨⟨p, right_mem_uIcc⟩, s⟩
    obtain ⟨i,rfl⟩: y∈range (g.graph x):= by rw [←(g.sorted _ q r).range_eq_fiber]; exact p
    exact .inr (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (color_constant f g h i (t := x) q).symm.trans s⟩, x, q, rfl⟩)
 rw [←Q]
 suffices ∀U ⊆ M, EulerBound (K U) 2 k from this M (by rfl)
 intro U
 induction U using Finset.induction with
 | empty=> intro e; rw [show K ∅= coloredPart f (S.band b b) from (by simp [K])]; exact (count_degenerateBand f v).weaken (by decide)
 | @insert i T n ih=>
   intro e
   specialize ih (Finset.Subset.trans (Finset.subset_insert ..) e)
   have d : endColor f g i := (Finset.mem_filter.mp (e (Finset.mem_insert_self _ _))).2
   have a : EulerBound (φ i '' u) 1 1 :=
     (EulerBound.convex isCompact_uIcc (convex_Icc ..) ⟨_, left_mem_uIcc⟩).image
       (continuous_id.continuousOn.prodMk (g.continuousOn i)) (fun _ _ _ _ v => congrArg Prod.fst v)
   have V : K T ∩φ i '' u = {φ i b} := by
      refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr
          ⟨.inl ⟨⟨g.limit_mem _, right_mem_uIcc⟩, d⟩, _, right_mem_uIcc, rfl⟩)
      rintro _ ⟨v, x, H, rfl⟩
      by_cases w : x = b
      · subst x; rfl
      exfalso;rcases v with v|v
      · apply w
        have t : x ∈ uIcc b b := v.1.2; simpa only [uIcc_self, mem_singleton_iff] using t
      obtain ⟨j, u, z, _, eq⟩ := Set.mem_iUnion₂.mp v
      have R : z = x := congrArg Prod.fst eq; subst z
      exact n (((g.sorted _ H w).strictMono_y.injective (congrArg (fun a => a.2.1) eq)) ▸ u)
   rw [show K (insert i T) = K T∪φ i '' u from by simp [K, union_comm, union_left_comm]]
   convert ih.union (a.weaken (m := 2) (by decide)) (V.symm ▸ (EulerBound.singleton _)) using 1; omega

end RegularStrands
namespace Fold
variable {x y} {F : StrandGraphs S a c ⟨n, x⟩} {G : StrandGraphs S b c ⟨n+2, y⟩}

lemma count_midFiber {i : Position n} (r : FoldLimits i F G) :
    ∃k : ℤ, EulerBound (coloredFiber S c f) 1 k ∧ 2*k = countTrue
      (RegularStrands.endColor f F) +((countTrue (RegularStrands.endColor f G) : ℤ)) := by
 let p := G.graph c
 let D := RegularStrands.endColor f G
 let V := (Finset.univ.filter fun j => decide (j ≠ i.bot) && D j)
 have h : ∀ j, j∈ V ↔ j≠Position.bot i ∧ D j := by intro i;simp [V]
 have E : p '' (V : Set (Fin (n+2))) = coloredFiber S c f := by
   unfold coloredFiber coloredPart; rw [r.fiber_eq_range]; ext x; constructor
   · rintro ⟨z, h', rfl⟩;exact ⟨mem_range_self _, ((h _).1 h').2⟩
   rintro ⟨⟨z, rfl⟩, y⟩; by_cases e : z = i.bot
   · subst z; exact ⟨_, (h (i.top)).2 ⟨top_ne_bot _, (congrArg (fun v => f (c, v)) r.fold).trans y⟩, r.fold⟩
   exact ⟨_, (h _).2 ⟨e, y⟩, rfl⟩
 have u : InjOn p (V : Set _) := by
   intro i q j w z
   rcases lt_trichotomy i j with m|m|m
   exacts [(((h _).1 w).1 (r.unique_pair m z).2).elim, m, (((h _).1 q).1 (r.unique_pair m z.symm).2).elim]
 rw [← E]; refine ⟨(V.card : ℤ), ?_, ?_⟩
 · convert EulerBound.finiteSet (V.finite_toSet.image p) using 1; rw [u.ncard_image, Set.ncard_coe_finset]
 let W := countTrue (RegularStrands.endColor f F)
 let c₀ := if D i.top then 1 else (0 : ℕ)
 have s : ∀ j, D (Position.skipPair i j) = RegularStrands.endColor f F j :=
   fun _ => congrArg (fun v => f (c, v)) (r.eq_off_fold _).symm
 have L : countTrue (RegularStrands.endColor f G) = c₀+(c₀+W) := by
     unfold countTrue; rw [Permutation.gap_sum i]; simp_rw [show RegularStrands.endColor f G = D from rfl, s, show D i.bot = D i.top from congrArg (fun v => f (c, v)) r.fold.symm]; rw [Nat.add_assoc]; rfl
 have q : V.card = c₀ + W := by
   rw [show V.card=∑ j : Fin (n+2), if (j ≠ i.bot ∧ D j) then 1 else (0 : ℕ) from ?_, Permutation.gap_sum i];
   · simp only [Position.not_bot, Position.top_ne_bot, true_and, not_false_eq_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero, s]; rfl
   rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
   congr;ext i; simp [V]
 change _ = _+_
 dsimp only [W] at *; omega

end Fold

namespace ElementarySlice

lemma count_band {w : Word A B} (k : ElementaryStrip S a b w) (c0 : ContinuousOn f (S.band a b)) :
    ∃ i j u : ℤ, EulerBound (coloredFiber S a f) 1 i ∧ EulerBound (coloredFiber S b f) 1 j ∧
      EulerBound (coloredPart f (S.band a b)) 2 u ∧ 2*u = i+j := by
 cases k with
 | regularStrip K=>
   let u := K.toStrandGraphs
   let h := RegularStrands.count_initialFiber f u c0
   have c := count_coloredFiber f K.sorted_right
   exact ⟨_, _, _, h, c, RegularStrands.count_band f u c0 c, (two_mul _) ⟩
 | @box B c G s h=>
   have T := OrientedCurve.band_union S G.lower G.upper
   have Y:S.band c b=S.band b c:=by rw [OrientedCurve.band,OrientedCurve.band,uIcc_comm]
   let η := G.left; let ζ := G.right
   have L : ContinuousOn f (S.band a c) := c0.mono (T ▸ subset_union_left)
   have R : ContinuousOn f (S.band b c) :=
     c0.mono (T.trans (congrArg (S.band a c ∪ ·) Y) ▸ subset_union_right)
   suffices ∃i :
       ℤ, EulerBound (coloredFiber S c f) 1 i ∧ 2*i = countTrue
         (RegularStrands.endColor f η)+(countTrue (RegularStrands.endColor f ζ) : ℤ) by
     obtain ⟨i, e, j⟩ := this
     exact ⟨_, _, _, RegularStrands.count_initialFiber f η L,
         RegularStrands.count_initialFiber f ζ R, count_band_union f G.lower G.upper
         (RegularStrands.count_band f η L e) (Y.symm ▸ RegularStrands.count_band f ζ R e) e,
         (by omega)⟩
   cases s with
   | cup => exact Fold.count_midFiber f h
   | cap => rw [add_comm (↑(countTrue _):ℤ)]; exact Fold.count_midFiber f h
   | cross i v A B w =>
     change CrossingLimits i v η ζ at h
     let V := Finset.univ.filter fun i => RegularStrands.endColor f η i
     let g := η.graph c
     have q : g '' (V : Set _) = coloredFiber S c f := by
       unfold coloredFiber coloredPart;rw [h.fiber_eq_range]; ext x
       constructor
       · rintro ⟨y, p, rfl⟩; exact ⟨mem_range_self _, (Finset.mem_filter.mp p).2⟩
       rintro ⟨⟨y, rfl⟩, p⟩;exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p⟩, rfl⟩
     rw [← q]
     have K:V.card=countTrue (RegularStrands.endColor f η):= by unfold countTrue;rw [←Finset.sum_filter];simp only [Finset.sum_const,smul_eq_mul,mul_one];rfl
     have d : RegularStrands.endColor f ζ = RegularStrands.endColor f η ∘ Permutation.swap i :=
       funext fun z => congrArg (fun y => f (c, y)) (h.eq_swap z)
     refine ⟨(V.card : ℤ), ?_, ?_⟩
     · convert EulerBound.finiteSet (V.finite_toSet.image g) using 1; rw [h.inj.injOn.ncard_image, Set.ncard_coe_finset]
     have Q:countTrue (RegularStrands.endColor f ζ)=countTrue (RegularStrands.endColor f η):= by rw [d]; unfold countTrue; exact Equiv.sum_comp (Permutation.swap i) (fun i=> if RegularStrands.endColor f η i then 1 else (0:ℕ))
     rw [Q, K]; omega

end ElementarySlice

variable {w : Word A B}

lemma count_scan {z t} (s : ReadsStates S z a b w t) (c0 : ContinuousOn f (S.band a b)) :
    ∃ i j v : ℤ, EulerBound (coloredFiber S a f) 1 i ∧ EulerBound (coloredFiber S b f) 1 j ∧
      EulerBound (coloredPart f (S.band a b)) 2 v ∧ 2*v = i+j := by
 induction s with
 | box s _ _ _=> exact ElementarySlice.count_band f s c0
 | chain k l a b =>
   rw [OrientedCurve.band_union S k.ends.1 l.ends.1] at c0
   obtain ⟨i, j, x, u, v, d, h⟩ := a (c0.mono subset_union_left)
   obtain ⟨g, m, y, w, a, r, L⟩ := b (c0.mono subset_union_right)
   exact ⟨_, _, _, u, a, count_band_union f k.ends.1 l.ends.1 d r v, by have q := v.euler_eq.symm.trans w.euler_eq; omega⟩

end count

variable {A B : OrientedBoundary} {W : FramedSurface} {a b c l r : ℝ}
open LeePhase.OrientationGauge (halfFlips boundaryFlips flipCount)
-- Orientation transforms count.
lemma countTrue_eq_flips (P : OrientedBoundary) (b : P.basedBoundary.Points→Bool) :
    countTrue (toBoundaryColors P b) = flipCount P.basedBoundary.base b := by
 unfold flipCount countTrue
 rw [← Equiv.sum_comp (endpointEquiv _).symm]
 refine Finset.sum_congr rfl (fun i _ => ?_)
 have H(k k' : (boundary P.n).Points→Bool) :
     k ((endpointEquiv _).symm i) = k' ((endpointEquiv _).symm i) ↔ toBoundaryColors P k i =
       toBoundaryColors P k' i := by
    let T(p q : Bool) :=
      !(Diagram.checkerboardColor (P.directions i) (Diagram.checkerboardColor p q))
    change _ ↔ T _ _ = T _ _; unfold T
    exact (show ∀c d p q : Bool, p = q ↔ (!(Diagram.checkerboardColor c
            (Diagram.checkerboardColor d p))) =
        (!(Diagram.checkerboardColor c (Diagram.checkerboardColor d q))) by decide) _ _ _ _
 have u : toBoundaryColors P P.basedBoundary.base i = false := by
   change twistByDirection P (colour _ ((colour _).symm _)) _ = false; rw [Equiv.apply_symm_apply];simp [twistByDirection, Diagram.checkerboardColor]
 have y := H b P.basedBoundary.base; rw [u] at y
 simp only [y]; cases toBoundaryColors P b i<;> rfl

lemma count_horizontalSlice {w : Word A B} (h : HorizontalReading W a l r w)
    (d : SurfaceColoring)(u : ContinuousOn d (W.horizontalSide a l r)){i :
        w.basedComplex.IsolatedState}(q : ColoredSlice W a l r w d i) :
      EulerBound (coloredPart d (W.horizontalSide a l r)) 2 (halfFlips w.basedComplex i) ∧
      (boundaryFlips w.basedComplex i : ℤ) = 2*(halfFlips w.basedComplex i : ℤ) := by
 let f (x : Projection.Space) := d (a, x)
 let S := (W.slice a).curve
 obtain ⟨m, n, v, M, N, Y, K⟩ := count_scan f h (continuousOn_band h.ends.1.le u)
 let e := q.1.ends
 have C :
     EulerBound (coloredFiber S l f) 1 (flipCount (w.basedComplex.leftColors
           w.basedComplex.baseState) (w.basedComplex.leftColors i)) := by
   rw [show w.basedComplex.leftColors w.basedComplex.baseState =
       A.basedBoundary.base from w.basedComplex.left, ← countTrue_eq_flips,
       show toBoundaryColors A (w.basedComplex.leftColors i) = _ from q.2]
   exact count_coloredFiber f (e.2.1.choose_spec.orderedPoint_eq ▸ e.2.1.choose_spec)
 have D :
     EulerBound (coloredFiber S r f) 1 (flipCount (w.basedComplex.rightColors
           w.basedComplex.baseState) (w.basedComplex.rightColors i)) := by
    rw [show w.basedComplex.rightColors _ = B.basedBoundary.base from w.basedComplex.right,
        ← countTrue_eq_flips, show toBoundaryColors B (w.basedComplex.rightColors i) =
        _ from ColoredReading.right q]
    exact count_coloredFiber f (e.2.2.choose_spec.orderedPoint_eq ▸ e.2.2.choose_spec)
 have A0 : 2*v = (boundaryFlips w.basedComplex i : ℤ) := K.trans (by rw [←M.euler_eq, C.euler_eq, ←N.euler_eq, D.euler_eq];unfold boundaryFlips;push_cast;rfl)
 have E: (halfFlips w.basedComplex i:ℤ)=v:=by unfold halfFlips;omega
 rw [E]
 refine ⟨?_, A0.symm⟩
 convert Y.image (f := fun y : Projection.Space => (a, y)) (continuous_const.prodMk continuous_id).continuousOn (fun _ _ _ _ t => congrArg Prod.snd t)
 ext ⟨t, x⟩; simp only [coloredPart, OrientedCurve.band, FramedCurve.curve, OrientedCurve.restrict, FramedSurface.slice, FramedSurface.horizontalSide, uIcc_of_lt h.ends.1, f]
 grind
-- #vertical strands switched at a pole.
lemma count_verticalSlice (d : a < b) (p : BoundaryStrands W a b l A) {f : SurfaceColoring}
    (u : ContinuousOn f (W.verticalSide a b l)) :
    EulerBound (coloredPart f (W.verticalSide a b l)) 2 (countTrue (cornerColors W a l A f)) := by
 let T := W.verticalCurve l
 let F(x : Projection.Space) := f (x.1, l, x.2)
 let V : StrandGraphs T b a A:=⟨boundaryPoint W l A,d.ne',by rw [uIcc_of_gt d];exact p.cont,fun _=>(p.all _ (left_mem_Icc.mpr d.le)).mem _,fun x h _=>
   let s := p.all x (uIcc_of_gt d ▸ h)
   ⟨s.range_eq_fiber, s.strictMono_y, s.directions⟩⟩
 let g := p.all a (left_mem_Icc.mpr d.le)
 have H : OrderedFiber T a A (V.graph a) := ⟨g.range_eq_fiber, g.strictMono_y, g.directions⟩
 have i := count_coloredFiber F H
 let k(y : Projection.Space) : SpaceTime := (y.1, l, y.2)
 have e : Continuous k := continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
 have Y : MapsTo k (T.band b a) (W.verticalSide a b l) := by
    rintro ⟨x, y⟩ ⟨f, v⟩; exact ⟨⟨(uIcc_of_gt d) ▸ v, f⟩, rfl⟩
 let w := RegularStrands.count_band F V (u.comp e.continuousOn Y) i
 convert w.image e.continuousOn (fun _ _ _ _ t => Prod.ext (show _ from congrArg (fun y : SpaceTime => y.1) t) (show _ from congrArg (fun y : SpaceTime => y.2.2) t)) using 1
 · ext ⟨x, y, z⟩;simp [k, F, FramedSurface.verticalSide, FramedSurface.slab, coloredPart, T, FramedSurface.verticalCurve, OrientedCurve.band, OrientedCurve.restrict, uIcc_of_gt d];grind
 rfl

end

end OAI.Geometry.Skein.Lee.ColoredMovie

namespace OAI.Geometry.Skein.Lee.ColoredMovie

open Function Set Filter _root_.Topology

open Lee Complexes Complexes.GradedSum Tangle Tangle.Boundary _root_.OAI.Geometry.Skein.Lee.Diagram Diagram.Position
  Complexes.ChainComplex ColoringSystem
open BasedTangle
open ExtremalSupport
open ExtremalSupport.SupportParity ExtremalSupport.SupportParity.FreeCoordinates
  OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
open scoped Matrix Classical _root_.Topology
open Projection Projection.RectangleMap Projection.RectangleMap.Colorings
open Classical
noncomputable section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t : J} {W : FramedSurface} {a b c l r : ℝ}
variable {A B C : OrientedBoundary}
local notation "φ" => Topology.AlexanderSpanier.χ

section X

variable {U : Set SpaceTime} (d : SurfaceColoring) (h : ContinuousOn d U)

private abbrev colorFiber (x : SurfaceColoring) (U : Set SpaceTime) (i : Bool) := U ∩ x⁻¹'{i}

lemma isCompact_colorFiber (k : IsCompact U) (v : ContinuousOn d U) (i : Bool) :
    IsCompact (colorFiber d U i) := by
  obtain ⟨w, f, n⟩ := continuousOn_iff_isClosed.mp v {i} isClosed_singleton;unfold colorFiber; rw [Set.inter_comm U, n];exact k.inter_left f

private lemma coloredPart_union_complement : coloredPart d U ∪ colorFiber d U false = U := by
  ext p; simp only [coloredPart, colorFiber, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff];cases d p<;>simp

private lemma disjoint_colorFibers : Disjoint (coloredPart d U) (colorFiber d U false) :=
  disjoint_left.mpr (fun _ ⟨_, p⟩ ⟨_, q⟩ => False.elim (Bool.noConfusion
        ((show d _ = true from p).symm.trans q)))

lemma count_coloredPart {m : ℕ} (k : IsCompact U) (u : FiniteBelow U m) (v : ContinuousOn d U) :
    EulerBound (coloredPart d U) m (φ ↑(coloredPart d U)) :=
  ⟨isCompact_colorFiber d k v true, (finiteBelow_of_union (isCompact_colorFiber d k v true)
        (isCompact_colorFiber d k v false) ((coloredPart_union_complement ..).symm ▸ u)
        (finiteBelow_inter_of_disjoint (disjoint_colorFibers ..))).1, rfl⟩

lemma rank_eq_bettiZero {m : ℕ} (k : IsCompact U) (x : FiniteBelow U m) [Finite (BoolMap U)]
    (v : BoolMap U) :
    Graph.countTrue v = b0 (coloredPart v.extend U) := by

 let A := coloredPart v.extend U;let B := colorFiber v.extend U false; have c := v.continuousOn_extend;let p := count_coloredPart v.extend k x c
 let j : A ⊆ U := inter_subset_left; let b := isCompact_colorFiber _ k c false
 have : Finite (BoolMap A) := Nat.finite_of_card_ne_zero (by rw [BoolMap.card p.compact p.finiteBelow];positivity)
 have H : Injective (Quasicomponent.inclusion j) := by
   intro x y e; obtain ⟨w, rfl⟩ := mk_surjective x; obtain ⟨f, rfl⟩ := mk_surjective y
   apply Subtype.ext; funext d
   rw [Quasicomponent.inclusion_mk, Quasicomponent.inclusion_mk] at e
   obtain ⟨g, p, l, s⟩ :=
     glue_colorings p.compact.isClosed b.isClosed d.continuousOn_extend
       (continuousOn_const (c := false)) ((disjoint_colorFibers v.extend).inter_eq ▸ eqOn_empty _ _)
   let k := BoolMap.ofContinuousOn g ((coloredPart_union_complement v.extend) ▸ p)
   have Q : (k ⟨w.val, j w.prop⟩ = k ⟨f.val, j f.prop⟩) :=
     congrArg (fun j : Quasicomponent.Space U => j.val k) e
   change d w = d f; exact (BoolMap.extend_apply _ _).symm.trans ((l w.prop).symm.trans (Q.trans ((l f.prop).trans (BoolMap.extend_apply _ _))))
 let E : Finset (Quasicomponent.Space U) := Finset.univ.filter fun i => boolMapEquiv v i
 have h : E = Finset.univ.image (Quasicomponent.inclusion j) := by
    ext k;simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and];constructor
    · intro v'
      obtain ⟨z, rfl⟩ := mk_surjective k
      exact ⟨Quasicomponent.mk A ⟨z.val, z.prop, (BoolMap.extend_apply _ z.prop).trans v'⟩,
          Quasicomponent.inclusion_mk ..⟩
    rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    rw [Quasicomponent.inclusion_mk, boolMapEquiv_mk]
    exact (BoolMap.extend_apply _ (j p.prop)).symm.trans p.prop.2
 change E.card = b0 A
 rw [h, Finset.card_image_of_injective _ H, Finset.card_univ, card_eq_betti p.compact p.finiteBelow]

end X

section platform
variable {u v : Word A B} (p : BoundaryReadings W a b l r u v)

local notation "M" => W.border a b l r
include p

include p in
noncomputable def boundaryColoring (k : u.basedComplex.CompatiblePairs v.basedComplex) :
    BoolMap M :=
  BoolMap.ofContinuousOn _ (p.exists_boundary_coloring k).choose_spec.1

variable {f : SurfaceColoring}

lemma boundaryColoring_unique (k : u.basedComplex.CompatiblePairs v.basedComplex)
    (c : ContinuousOn f M) (l' : ColoredSlice W a l r u f k.val.1)
    (r' : ColoredSlice W b l r v f k.val.2) :
    EqOn (boundaryColoring p k).extend f M := by
 let H := p.exists_boundary_coloring k
 let L := H.choose_spec
 intro x h; rw [BoolMap.extend_apply _ h]; exact (p.states_eq_iff_agree_boundary L.1 c L.2.1 L.2.2 l' r').mp ⟨rfl, rfl⟩ h

lemma bijective_boundaryColoring : Bijective (boundaryColoring p) := by
 constructor
 · intro i j k
   let I := (p.exists_boundary_coloring i).choose_spec; let J := (p.exists_boundary_coloring j).choose_spec
   exact Subtype.ext (Prod.ext_iff.mpr ((p.states_eq_iff_agree_boundary I.1 J.1 I.2.1 I.2.2 J.2.1
           J.2.2).mpr (fun x h => ContinuousMap.congr_fun k ⟨x, h⟩)))
 intro v; obtain ⟨d, e, g⟩ := p.states v.continuousOn_extend
 refine ⟨d, ContinuousMap.ext fun k => ?_⟩
 exact (BoolMap.extend_apply _ k.prop).symm.trans
   ((boundaryColoring_unique p d v.continuousOn_extend e g k.prop).trans (BoolMap.extend_apply _ _))

lemma finite_boundaryColorings : Finite (BoolMap M) :=
  Nat.finite_of_card_ne_zero
    (by rw [BoolMap.card p.eulerCount_boundary.compact p.eulerCount_boundary.finiteBelow]; positivity)

lemma ambientRank_eq_bettiZero (k : u.basedComplex.CompatiblePairs v.basedComplex)
    (c : ContinuousOn f M) (l' : ColoredSlice W a l r u f k.val.1)
    (r' : ColoredSlice W b l r v f k.val.2) :
    ambientRank k = b0 (coloredPart f M) := by
 let := finite_boundaryColorings p
 let E := Equiv.ofBijective _ (bijective_boundaryColoring p)
 let t := (E.trans boolMapEquiv)
 have b(x y) :
     t (u.basedComplex.nandPair v.basedComplex x y) = BasedTangle.pointwiseNand (fun _ => false)
       (t x) (t y) := by
    funext i; obtain ⟨d, rfl⟩ := mk_surjective i
    let A0 := (p.exists_boundary_coloring x).choose_spec; let b0 := (p.exists_boundary_coloring y).choose_spec
    let g(t : SpaceTime) :=
      nand ((p.exists_boundary_coloring x).choose t) ((p.exists_boundary_coloring y).choose t)
    change boundaryColoring p (u.basedComplex.nandPair v.basedComplex x y) d = basedNand false _ _
    have V : ContinuousOn g M :=
      (continuous_of_discreteTopology (f := fun t : Bool×Bool => nand t.1 t.2)).comp_continuousOn
        (A0.1.prodMk b0.1)
    have S : ColoredSlice W a l r u g (u.basedComplex.nandPair v.basedComplex x y).val.1 := p.south.nand A0.2.1 (continuousOn_band p.wide.le (A0.1.mono p.border_a)) b0.2.1 (continuousOn_band p.wide.le (b0.1.mono p.border_a));
    have T : ColoredSlice W b l r v g (u.basedComplex.nandPair v.basedComplex x y).val.2 := p.north.nand A0.2.2 (continuousOn_band p.wide.le (A0.1.mono p.border_b)) b0.2.2 (continuousOn_band p.wide.le (b0.1.mono p.border_b));
    rw [← BoolMap.extend_apply, boundaryColoring_unique p _ V S T d.prop]
    exact (show ∀i j, nand i j = basedNand false i j by decide) _ _
 rw [ambientRank, SupportParity.card_interval_map t b k, Graph.log_card_subsets]
 change Graph.countTrue (boundaryColoring p k) = _
 rw [rank_eq_bettiZero p.eulerCount_boundary.compact p.eulerCount_boundary.finiteBelow,
     coloredPart_congr (boundaryColoring_unique p k c l' r')]

lemma supportRank_eq_bettiZero (m : RectangleEulerCount (W.rectangle a b l r) M)
    (k : u.basedComplex.CompatiblePairs v.basedComplex)
    (e : ExtendsColors W a b l r u v f k.val.1 k.val.2) :
    supportRank (colorRelation W a b l r u v) k = b0 (coloredPart f (W.rectangle a b l r)) := by
 let s : Graph.CompatibleStates W a b l r u v := ⟨k, _, e⟩
 let := BoundaryReadings.finite_surface_colors m
 erw [Graph.turns_eq_countTrue p m s, rank_eq_bettiZero m.1.compact m.1.finiteBelow,
     coloredPart_congr (Graph.coloring_eqOn p m (z := s) e)]

end platform

local notation "θ"=> ModFour.phase

variable {S : Set SpaceTime} {x y : Word A B} {i : x.basedComplex.IsolatedState}
  {j : y.basedComplex.IsolatedState}

lemma rank_sub_twice_supportRank (p : BoundaryReadings (σ t) a b l r x y) (d : RegularSlab σ t a b)
    (v : AdmitsProjection (σ t) a b l r) (w : x.basedComplex.CompatiblePairs y.basedComplex)
    (f : SurfaceColoring) (h : ExtendsColors (σ t) a b l r x y f w.val.1 w.val.2) :
   (ambientRank w : ℤ)- 2 * supportRank (colorRelation (σ t) a b l r x y) w =
     -φ ↑(coloredPart f ((σ t).rectangle a b l r)) := by
 let k := rectangleEulerCount d p.regularBoundary v p.eulerCount_boundary
 rw [ambientRank_eq_bettiZero p w (h.cont.mono sdiff_subset) h.bottom h.top,
     supportRank_eq_bettiZero p k w h]
 let U := (σ t).rectangle a b l r
 have q : U = coloredPart f U∪ colorFiber f U false := (coloredPart_union_complement f).symm
 let i :=
   eulerCount_rectangle d p.regularBoundary v p.eulerCount_boundary q
     (isCompact_colorFiber _ k.1.compact h.cont true) (isCompact_colorFiber _ k.1.compact h.cont
       false) (disjoint_colorFibers _)
 let l' : (σ t).border a b l r ⊆ U := sdiff_subset
 have L : coloredPart f ((σ t).border a b l r)=(σ t).border a b l r∩ coloredPart f U:= by ext x; simp only [coloredPart,mem_inter_iff]; grind
 rw [i.1.euler_eq, L]; abel

open LeePhase.OrientationGauge (wordCoeffFormula_of_checks boundaryFlips halfFlips relativeCoeff)
open LeePhase.RelativePhase (phase)

def exponent (W : FramedSurface) (a b l r : ℝ) (s : BoolMap (W.rectangle a b l r))
    (k : x.basedComplex.IsolatedState) :
    ℤ :=
  (halfFlips x.basedComplex k : ℤ)- φ ↑(coloredPart s.extend (W.rectangle a b l r))

def weight (W : FramedSurface) (a b l r : ℝ) (v : x.basedComplex.IsolatedState)
    (k : y.basedComplex.IsolatedState) (s : BoolMap (W.rectangle a b l r)) :
    ℂ :=
  phase x v / phase y k * θ (exponent W a b l r s v)

lemma entry_eq_weight (w : MovieMap A B) (d : RegularSlab σ t a b)
    (v : AdmitsProjection (σ t) a b l r) (h : RealizesMap (σ t) a b l r w)
    (f : BoolMap ((σ t).rectangle a b l r)) {i j}
    (y : ExtendsColors (σ t) a b l r w.source w.target f.extend i j) :
   Projection.coeff w i j = weight (σ t) a b l r i j f := by
 let P := h.boundaryReadings; let K := rectangleEulerCount d P.regularBoundary v P.eulerCount_boundary
 have Q : ∃p q, w.source.CompatiblePermutations p q ∧ w.target.CompatiblePermutations p q := by
    obtain ⟨d, o⟩ := v
    have J := left_mem_Icc.mpr P.wide.le; have I := right_mem_Icc.mpr P.wide.le
    obtain ⟨p, H⟩ :=
      exists_depth_order (P.west.all _ P.start_mem) (distinctDepth_of_embed o P.start_mem J)
    obtain ⟨q, g⟩ :=
      exists_depth_order (P.east.all _ P.start_mem) (distinctDepth_of_embed o P.start_mem I)
    exact ⟨_, _, (P.south.order (fun _ h => distinctDepth_of_embed o P.start_mem h) H g),
        (P.north.order (fun _ h => distinctDepth_of_embed o P.end_mem h)
          (P.west.order_invariant (fun _ y => distinctDepth_of_embed o y J) P.time_lt.le H)
          (P.east.order_invariant (fun _ y => distinctDepth_of_embed o y I) P.time_lt.le g))⟩
 obtain ⟨p, q, g, t'⟩ := Q
 have u := P.colorRelation_degree K; erw [← h.q_eq] at u
 let Z : w.source.basedComplex.CompatiblePairs w.target.basedComplex := ⟨(i, j), y.fits P⟩
 have z :=
   wordCoeffFormula_of_checks g t' w.q _ u w.f w.isChainMap (fun _ h' => h.support h') Z ⟨_, y⟩
 have P0 : atBoth w.f (w.source.basedComplex.basePair w.target.basedComplex) = 1 :=
   h.base_coeff (P.uniqueExtension K)
 rw [P0, one_mul] at z; unfold relativeCoeff at z
 rw [rank_sub_twice_supportRank P d v Z f.extend y, ←sub_eq_neg_add] at z
 unfold weight exponent; have h := LeePhase.RelativePhase.phase_ne_zero w.target j;
 change Projection.coeff w i j* phase w.target j = _ at z
 field_simp; first | exact z| linear_combination z

end

end OAI.Geometry.Skein.Lee.ColoredMovie

namespace OAI.Geometry.Skein.Lee.ColoredMovie

open Function Set Filter _root_.Topology

open Lee Complexes Complexes.GradedSum Tangle Tangle.Boundary _root_.OAI.Geometry.Skein.Lee.Diagram Diagram.Position
  Complexes.ChainComplex ColoringSystem
open BasedTangle
open ExtremalSupport
open ExtremalSupport.SupportParity ExtremalSupport.SupportParity.FreeCoordinates
  OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
open scoped Matrix Classical _root_.Topology
open Projection Projection.RectangleMap Projection.RectangleMap.Colorings
open Classical
open LeePhase.OrientationGauge (halfFlips boundaryFlips)
open LeePhase.RelativePhase (phase)
noncomputable section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t : J} {W : FramedSurface} {a b c l r m : ℝ}
variable {A B C : OrientedBoundary}

local notation "θ" => ModFour.phase

section tint
variable {u v : Word A B} {i : u.basedComplex.IsolatedState} {j : v.basedComplex.IsolatedState}

abbrev CompatibleColoring (W : FramedSurface) (a b l r : ℝ) {u v : Word A B}
    (i : u.basedComplex.IsolatedState) (j : v.basedComplex.IsolatedState) :=
 {d : BoolMap (W.rectangle a b l r)// ExtendsColors W a b l r u v d.extend i j}

variable (p : BoundaryReadings W a b l r u v)

include p in
lemma compatible_congr {f g : SurfaceColoring} (h : ExtendsColors W a b l r u v f i j)
    (e : EqOn g f (W.rectangle a b l r)) :
    ExtendsColors W a b l r u v g i j :=
  ⟨h.cont.congr e, h.bottom.goes (e.symm.mono p.compact_south),
      h.top.goes (e.symm.mono p.compact_north)⟩

lemma restrict_eqOn {U V : Set SpaceTime} (e : U ⊆ V) (x : BoolMap V) :
    EqOn (BoolMap.extend (BoolMap.restrict x e)) x.extend U :=
  fun _ v => BoolMap.extend_apply _ v

lemma representative_eqOn {S : Set SpaceTime} {f : SurfaceColoring} (e : ContinuousOn f S) :
    EqOn (BoolMap.extend (BoolMap.ofContinuousOn f e)) f S :=
  fun _ v => BoolMap.extend_apply _ v

lemma coloredPart_union {U V : Set SpaceTime} (x : SurfaceColoring) :
    coloredPart x (U∪V) = coloredPart x U ∪ coloredPart x V :=
  Set.union_inter_distrib_right ..

lemma coloredPart_inter {U V S : Set SpaceTime} (x : SurfaceColoring) (g : U∩ V = S) :
    coloredPart x U ∩ coloredPart x V = coloredPart x S := by
  unfold coloredPart;rw [←g];ext;simp;tauto

end tint
section vert
variable {u v k : Word A B} {i : u.basedComplex.IsolatedState} {j : k.basedComplex.IsolatedState}
variable (p : BoundaryReadings W a b l r u v) (z : BoundaryReadings W b c l r v k)
local notation "U"=> CompatibleColoring W a c l r i j
include p z in
private theorem exists_middleState (d : U) :
    ∃s, ExtendsColors W a b l r u v d.val.extend i s ∧ ExtendsColors W b c l r v k d.val.extend s
      j :=
  VerticalComposition.cut p z d.prop

abbrev VerticalPair (W : FramedSurface) (a b c l r : ℝ) {u v k : Word A B}
    (i : u.basedComplex.IsolatedState) (j : k.basedComplex.IsolatedState) :=
  Σ s : v.basedComplex.IsolatedState, CompatibleColoring W a b l r i s ×
    CompatibleColoring W b c l r s j
local notation "V"=> VerticalPair (v:=v) W a b c l r i j
def splitVertical (d : U) : V := by
 let s := (exists_middleState p z d).choose
 let k := (exists_middleState p z d).choose_spec
 exact ⟨s, ⟨BoolMap.restrict d.val (VerticalComposition.low p z), compatible_congr p k.1
       (restrict_eqOn ..)⟩, BoolMap.restrict d.val (VerticalComposition.high p z),
     compatible_congr z k.2 (restrict_eqOn ..)⟩

private abbrev lowerColoring(p : V) := p.snd.1.val

private abbrev upperColoring(p : V) := p.snd.2.val

private lemma verticalPair_ext {d e : V} (u : d.fst = e.fst) (a : lowerColoring d = lowerColoring e)
    (b : upperColoring d = upperColoring e) :
    d = e := by
 rcases d with ⟨p, d⟩; rcases e with ⟨t, e⟩;change p = t at u; subst t; exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext a) (Subtype.ext b)))

lemma bijective_splitVertical (u : IsCompact (W.rectangle a b l r))
    (k : IsCompact (W.rectangle b c l r)) :
    Bijective (splitVertical p z (i := i) (j := j)) := by
 constructor
 · intro d e g; refine Subtype.ext (ContinuousMap.ext (fun x => ?_))
   rw [← BoolMap.extend_apply, ← BoolMap.extend_apply];
   have k:x.val∈W.rectangle a b l r ∪ W.rectangle b c l r := by rw [← (rectangle_verticalSplit W _ _ _ _ _ p.time_lt z.time_lt).1];exact x.prop
   rcases k with k|k
   · exact ContinuousMap.congr_fun (congrArg lowerColoring g) ⟨x.val, k⟩
   exact ContinuousMap.congr_fun (congrArg upperColoring g) ⟨x.val, k⟩
 rintro ⟨p0, x, y⟩
 obtain ⟨f, h, i0, j0⟩ := VerticalComposition.paste p u z k x.prop y.prop
 let d : U :=
   ⟨BoolMap.ofContinuousOn f h.cont, compatible_congr (p.vertical_comp z) h (representative_eqOn _)⟩
 let a' := (exists_middleState p z d).choose_spec
 have e₁ : EqOn d.val.extend x.val.extend (W.rectangle a b l r) :=
   ((representative_eqOn h.cont).mono (VerticalComposition.low p z)).trans i0
 have e₂ : EqOn d.val.extend y.val.extend (W.rectangle b c l r) :=
   ((representative_eqOn h.cont).mono (VerticalComposition.high p z)).trans j0
 refine ⟨d, verticalPair_ext ?_ (ContinuousMap.ext fun k => ?_ ) (ContinuousMap.ext fun k => ?_)⟩
 · exact ((ColoredSlice.full a'.1.top x.prop.top (d.val.continuousOn_extend.mono
           (p.compact_north.trans (VerticalComposition.low p z)))
         (x.val.continuousOn_extend.mono p.compact_north)).mpr (e₁.mono p.compact_north))
 · exact (e₁ k.prop).trans (BoolMap.extend_apply _ k.prop)
 exact (e₂ k.prop).trans (BoolMap.extend_apply _ k.prop)

lemma weight_splitVertical {n1} {n2} (μ : EulerBound (W.rectangle a b l r) 3 n1)
    (ι : EulerBound (W.rectangle b c l r) 3 n2) (u : U) :
 let T := splitVertical p z u
 weight W b c l r T.fst j (upperColoring T)* weight W a b l r i T.fst (lowerColoring T) =
   weight W a c l r i j u.val := by
 intro T
 have ξ :
     exponent W a b l r (lowerColoring T) i+exponent W b c l r (upperColoring T) T.fst =
       exponent W a c l r u.val i := by
   unfold exponent
   let S := W.rectangle a b l r; let V0 := W.rectangle b c l r
   let x := u.val.extend
   let g := VerticalComposition.low p z; let h := VerticalComposition.high p z
   have X := count_coloredPart x μ.compact μ.finiteBelow (u.val.continuousOn_extend.mono g); have Y := count_coloredPart x ι.compact ι.finiteBelow (u.val.continuousOn_extend.mono h)
   have D := (rectangle_verticalSplit W a b c l r p.time_lt z.time_lt)
   have H : ColoredSlice W b l r _ x T.fst := (exists_middleState p z u).choose_spec.1.top
   have E : coloredPart x S ∩ coloredPart x V0 = coloredPart x (W.horizontalSide b l r) :=
     coloredPart_inter x D.2
   erw [coloredPart_congr (restrict_eqOn (VerticalComposition.low p z) u.val), coloredPart_congr (restrict_eqOn (VerticalComposition.high p z) u.val), show coloredPart (BoolMap.extend u.val) (W.rectangle a c l r) = coloredPart x S∪coloredPart x V0 from (by change coloredPart x _ = _; erw [D.1, coloredPart_union x])];
   erw [(X.union Y (E.symm ▸ (count_horizontalSlice p.north x (u.val.continuousOn_extend.mono (p.compact_north.trans g)) H).1)).euler_eq];ring
 unfold weight; rw [←ξ, ModFour.phase_add]
 field_simp [LeePhase.RelativePhase.phase_ne_zero]

end vert

variable {u v : Word A B} {w x : Word B C}
variable (d : BoundaryReadings W a b l m u v) (q : BoundaryReadings W a b m r w x)
variable {j : (u.basedComplex⋆w.basedComplex).IsolatedState}
  {k : (v.basedComplex⋆x.basedComplex).IsolatedState}
local notation "Λ"=> CompatibleColoring W a b l r (concatState u w j) (concatState v x k)
local notation "K0"=> CompatibleColoring W a b l m (leftState j) (leftState k)
local notation "K1"=> CompatibleColoring W a b m r (rightState j) (rightState k)

def splitHorizontal (V:Λ) : K0 × K1 := by
 let e₀ := HorizontalComposition.cut d q V.prop
 let k := (BoolMap.restrict V.val (HorizontalComposition.low d q)); let l' := BoolMap.restrict V.val (HorizontalComposition.high d q)
 exact ⟨⟨k, compatible_congr d e₀.1 (restrict_eqOn ..)⟩, l', compatible_congr q e₀.2
     (restrict_eqOn ..)⟩

lemma bijective_splitHorizontal (h : IsCompact (W.rectangle a b l m))
    (r' : IsCompact (W.rectangle a b m r)) :
    Bijective (splitHorizontal d q (j := j) (k := k)) := by
 constructor
 · intro u v p
   refine Subtype.ext (ContinuousMap.ext fun x => ?_)
   rw [←BoolMap.extend_apply, ←BoolMap.extend_apply]
   have a0 : x.val ∈ W.rectangle a b l m ∪ W.rectangle a b m r :=
     (rectangle_horizontalSplit W _ _ _ _ _ d.wide q.wide).1 ▸ x.prop
   rcases a0 with t|t
   · exact ContinuousMap.congr_fun (congrArg (fun t => Subtype.val (Prod.fst t)) p) ⟨x.val, t⟩
   exact ContinuousMap.congr_fun (congrArg (fun t => Subtype.val (Prod.snd t)) p) ⟨x.val, t⟩
 rintro ⟨V, t⟩
 obtain ⟨s, w, l, v⟩ := HorizontalComposition.paste d h q r' V.prop t.prop
 let N:Λ :=
   ⟨BoolMap.ofContinuousOn s w.cont, compatible_congr (d.horizontal_comp q) w
       (representative_eqOn w.cont)⟩
 refine ⟨N, Prod.ext (Subtype.ext (ContinuousMap.ext fun i => ?_))
     (Subtype.ext (ContinuousMap.ext fun i => ?_))⟩
 · exact ((((representative_eqOn w.cont).mono (HorizontalComposition.low d q)).trans l)
       i.prop).trans (BoolMap.extend_apply _ i.prop)
 exact ((((representative_eqOn w.cont).mono (HorizontalComposition.high d q)).trans v) i.prop).trans
   (BoolMap.extend_apply _ i.prop)

-- Counts relation for the seam from openup.
include d q in
lemma flipCount_horizontal (U:Λ) :
    (boundaryFlips (u.cat w).basedComplex (concatState u w j) : ℤ) =
      (boundaryFlips u.basedComplex (leftState j) : ℤ)+(boundaryFlips w.basedComplex
        (rightState j) : ℤ)- 2*(countTrue (cornerColors W a m B U.val.extend) : ℕ) := by
 let k := (HorizontalComposition.cut d q U.prop)
 let F := k.1.bottom.right; let G := k.2.bottom.2
 have V{A' B' : OrientedBoundary}{x : Word A' B'} (i : x.basedComplex.IsolatedState) :
     boundaryFlips x.basedComplex i = countTrue (LeftColors x i)+countTrue (RightColors x i) := by
    rw [LeftColors, RightColors, countTrue_eq_flips, countTrue_eq_flips, boundaryFlips,
        show x.basedComplex.leftColors _ = A'.basedBoundary.base from x.basedComplex.left,
        show x.basedComplex.rightColors _ = B'.basedBoundary.base from x.basedComplex.right]
 rw [V (x := u), V (x := w), V (x := u.cat w), concatState_left, concatState_right, F, G]; unfold cornerColors
 push_cast;ring

include d q in
lemma halfFlipCount_horizontal (U:Λ) :
  (halfFlips (u.cat w).basedComplex (concatState u w j) : ℤ) = halfFlips u.basedComplex
    (leftState j)+(halfFlips w.basedComplex (rightState j) : ℤ) -
    countTrue (cornerColors W a m B U.val.extend) := by
 let g := (HorizontalComposition.cut d q U.prop); have z := flipCount_horizontal d q U
 rw [(count_horizontalSlice d.south _ (g.1.cont.mono d.compact_south) g.1.bottom).2,
     (count_horizontalSlice q.south _ (g.2.cont.mono q.compact_south) g.2.bottom).2,
     (count_horizontalSlice (d.horizontal_comp q).south _ (U.prop.cont.mono
         (d.horizontal_comp q).compact_south) U.prop.bottom).2] at z
 linarith

lemma weight_splitHorizontal {d'} {z'} (U:Λ) (V : EulerBound (W.rectangle a b l m) 3 d')
    (Q : EulerBound (W.rectangle a b m r) 3 z') :
 let T := splitHorizontal d q U
 weight W a b l m (leftState j) (leftState k) T.1.val * weight W a b m r (rightState j)
   (rightState k) T.2.val = weight W a b l r (concatState u w j) (concatState v x k) U.val := by
 intro T;have H : exponent W a b l r U.val (concatState u w j) = exponent W a b l m T.1.val (leftState j)+ exponent W a b m r T.2.val (rightState j) := by
    unfold exponent
    let S := W.rectangle a b l m; let Z := W.rectangle a b m r
    let p :=
      count_coloredPart U.val.extend V.compact V.finiteBelow (U.prop.cont.mono
          (HorizontalComposition.low d q))
    let z :=
      count_coloredPart U.val.extend Q.compact Q.finiteBelow (U.prop.cont.mono
          (HorizontalComposition.high d q))
    have Y := rectangle_horizontalSplit W a b l m r d.wide q.wide
    have V0 : EulerBound (coloredPart U.val.extend S ∩ coloredPart U.val.extend Z) 2 _ :=
      (coloredPart_inter U.val.extend Y.2).symm ▸ count_verticalSlice d.time_lt d.east
        (U.prop.cont.mono (d.compact_east.trans (HorizontalComposition.low d q)))
    erw [coloredPart_congr (restrict_eqOn (HorizontalComposition.low d q) U.val),
        coloredPart_congr (restrict_eqOn (HorizontalComposition.high d q) U.val)]
    let X := U.val.extend
    have m:coloredPart X (W.rectangle a b l r)=coloredPart X S∪coloredPart X Z:=by rw [Y.1,coloredPart_union]
    erw [halfFlipCount_horizontal d q U, m, (p.union z V0).euler_eq];ring
 unfold weight; rw [H, ModFour.phase_add, concatState, concatState, LeePhase.RelativePhase.phase_append, LeePhase.RelativePhase.phase_append]
 exact Eq.trans (mul_mul_mul_comm _ _ _ _) (congrArg (· *
       (θ (exponent W a b l m T.1.val (leftState j)) * θ (exponent W a b m r T.2.val
         (rightState j)))) (div_mul_div_comm (phase u (leftState j)) (phase v (leftState k))
       (phase w (rightState j)) (phase x (rightState k))))

end

end OAI.Geometry.Skein.Lee.ColoredMovie

/-! No all-width `Deck` hypothesis. -/

namespace OAI.Geometry.Skein.Lee.ColoredMovie

open Function Set Filter _root_.Topology

open Lee Complexes Complexes.GradedSum Tangle Tangle.Boundary _root_.OAI.Geometry.Skein.Lee.Diagram Diagram.Position
  Complexes.ChainComplex ColoringSystem
open BasedTangle
open ExtremalSupport
open ExtremalSupport.SupportParity ExtremalSupport.SupportParity.FreeCoordinates
  OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
open scoped Matrix Classical _root_.Topology
open Projection Projection.RectangleMap Projection.RectangleMap.Colorings
open Classical
open LeePhase.OrientationGauge (halfFlips boundaryFlips)
open LeePhase.RelativePhase (phase)
noncomputable section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t : J} {W : FramedSurface} {a b c l r m : ℝ}
variable {A B C : OrientedBoundary}

variable {d : MovieMap A B}

lemma finite_colorings (g : RealizesMap W a b l r d) : Finite (BoolMap (W.rectangle a b l r)) := by
  apply Nat.finite_of_card_ne_zero; rw [BoolMap.card g.eulerCount.compact g.eulerCount.finiteBelow]; positivity

def StateSumFormula (W : FramedSurface) (a b l r : ℝ) (k : MovieMap A B) : Prop :=
 ∀ i : k.source.basedComplex.IsolatedState, ∀j : k.target.basedComplex.IsolatedState,
   ∀ [Fintype (BoolMap (W.rectangle a b l r))], Projection.coeff k i j = ∑ m :
   CompatibleColoring W a b l r i j, weight W a b l r i j m.val

private lemma stateSum_thin (F : RegularSlab σ t a b) (p : RealizesMap (σ t) a b l r d)
    (g : AdmitsProjection (σ t) a b l r) :
    StateSumFormula (σ t) a b l r d := by
 let q := p.boundaryReadings
 let v := rectangleEulerCount F q.regularBoundary g p.boundaryReadings.eulerCount_boundary
 intro i j H
 let H := q.uniqueExtension v
 cases isEmpty_or_nonempty (CompatibleColoring (σ t) a b l r i j)
 case inl e=>
     rw [Fintype.sum_empty]
     by_contra t
     obtain ⟨x, u⟩ := p.support t
     exact isEmptyElim (α := CompatibleColoring _ _ _ _ _ i j) ⟨BoolMap.ofContinuousOn x u.cont,
         compatible_congr q u (representative_eqOn u.cont)⟩
 case inr h=>
     obtain ⟨m⟩ := h
     rw [Finset.sum_eq_single m]; exact entry_eq_weight _ F g p m.val m.prop
     · intro b s t'; exact False.elim (t' (Subtype.ext (ContinuousMap.ext fun z => by rw [← BoolMap.extend_apply, ← BoolMap.extend_apply]; exact (H i j _ _ b.prop m.prop z.prop))))
     simp

section
variable {U V K : Word A B} {p d : ℤ} {f : U.basedComplex.complex.Matrices V.basedComplex.complex}
  {g : V.basedComplex.complex.Matrices K.basedComplex.complex} {i j}

lemma stateSum_vertical (L : RealizesMap W a b l r ⟨U, V, p, f, i⟩)
    (R : RealizesMap W b c l r ⟨V, K, d, g, j⟩) (h : StateSumFormula W a b l r ⟨U, V, p, f, i⟩)
    (u : StateSumFormula W b c l r ⟨V, K, d, g, j⟩) :
    StateSumFormula W a c l r ((MovieMap.mk _ _ _ _ i).vcomp (MovieMap.mk _ _ _ _ j)) := by
 classical
 rw [MovieMap.vcomp_mk];
 intro x y _
 unfold Projection.coeff; dsimp only; rw [BasedComplex.mul_isolated_entry i j]
 let := finite_colorings L; let := finite_colorings R; let := Fintype.ofFinite (BoolMap (W.rectangle a b l r)); let := Fintype.ofFinite (BoolMap (W.rectangle b c l r))
 let E :=
   Equiv.ofBijective _ (bijective_splitVertical L.boundaryReadings R.boundaryReadings (i := x)
       (j := y) L.eulerCount.compact R.eulerCount.compact)
 let Φ(z : VerticalPair W a b c l r (v := V) x y) :=
   weight W b c l r z.1 y z.snd.2.val * weight W a b l r x z.1 z.snd.1.val
 trans ∑ z : VerticalPair W a b c l r (v := V) x y, Φ z
 · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun z _ => ?_
   rw [show g _ _ = _ from u z y, show f _ _ = _ from h x z, Fintype.sum_prod_type]
   simp_rw [Φ, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
 rw [← E.sum_comp Φ]; refine Finset.sum_congr rfl (fun k _ => ?_); exact weight_splitVertical L.boundaryReadings R.boundaryReadings L.eulerCount R.eulerCount k

end

lemma stateSum_horizontal {k : MovieMap B C} (L : RealizesMap W a b l m d)
    (R : RealizesMap W a b m r k) (v : StateSumFormula W a b l m d)
    (w : StateSumFormula W a b m r k) :
    StateSumFormula W a b l r (d.horizontalComp k) := by
 classical
 intro x y _
 obtain ⟨x, rfl⟩ := (concatState d.source k.source).surjective x;obtain ⟨y, rfl⟩ := (concatState d.target k.target).surjective y
 let := finite_colorings L; let := finite_colorings R; let := Fintype.ofFinite (BoolMap (W.rectangle a b l m)); let := Fintype.ofFinite (BoolMap (W.rectangle a b m r))
 let Z :=
   Equiv.ofBijective _ (bijective_splitHorizontal L.boundaryReadings R.boundaryReadings (j := x)
       (k := y) L.eulerCount.compact R.eulerCount.compact)
 let V := CompatibleColoring W a b l m (leftState x) (leftState y); let N := CompatibleColoring W a b m r (rightState x) (rightState y)
 let Φ(i : V×N) :=
   weight W a b l m (leftState x) (leftState y) i.1.val * weight W a b m r (rightState x)
     (rightState y) i.2.val
 trans ∑ i : V×N, Φ i
 · rw [coeff_horizontal, v (leftState x) (leftState y), w (rightState x) (rightState y), Fintype.sum_prod_type]; simp_rw [Finset.sum_mul, Finset.mul_sum];rfl
 rw [← Z.sum_comp Φ]; exact Finset.sum_congr rfl (fun i _ => weight_splitHorizontal L.boundaryReadings R.boundaryReadings _ L.eulerCount R.eulerCount)

theorem stateSum_tiles {z} (g : RegularSlab σ t a b) (h : TiledMap z (σ t) a b l r d) :
    StateSumFormula (σ t) a b l r d := by
 induction h with
 | single v w _=> exact ColoredMovie.stateSum_thin g v w
 | @v a b x l r o q e f s t A B=>
     obtain ⟨u, v, i, w, k⟩ := e; obtain ⟨z, g', v, s', o⟩ := f; cases s.boundaryReadings.north.word_eq t.boundaryReadings.south ; exact stateSum_vertical s.realizesMap t.realizesMap (A (g.part le_rfl t.lt.le)) (B (g.part s.lt.le le_rfl))
 | row l r h i=> exact stateSum_horizontal l.realizesMap r.realizesMap (h g) (i g)
 | eqv s a ih=>
     cases a; rename_i A B C h i j k t
     intro x y T; exact Eq.trans (t.eq_on_isolated x.prop y.prop).symm (ih g x y)

end

end OAI.Geometry.Skein.Lee.ColoredMovie

namespace OAI.Geometry.Skein.Lee.ColoredMovie

open Function Set Filter _root_.Topology

open Lee Complexes Complexes.GradedSum Tangle Tangle.Boundary _root_.OAI.Geometry.Skein.Lee.Diagram Diagram.Position
  Complexes.ChainComplex ColoringSystem
open BasedTangle
open ExtremalSupport
open ExtremalSupport.SupportParity ExtremalSupport.SupportParity.FreeCoordinates
  OAI.Topology.AlexanderSpanier OAI.Topology.AlexanderSpanier.Quasicomponent
open scoped Matrix Classical _root_.Topology
open Projection Projection.RectangleMap Projection.RectangleMap.Colorings
open Classical
open LeePhase.OrientationGauge (halfFlips boundaryFlips)
open LeePhase.RelativePhase (phase)
noncomputable section
variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {t : J} {W : FramedSurface} {a b c l r m : ℝ}
local notation "φ" => Topology.AlexanderSpanier.χ
local notation "θ" => ModFour.phase

local notation "Ω"=> Khovanov.ClosedTangles.emptyWord
private abbrev emptyState := Khovanov.ClosedTangles.emptyWord.basedComplex.baseState
local notation "ℇ"=> ColoredMovie.emptyState
lemma compatible_empty (p : BoundaryReadings W a b l r Ω Ω) (s : BoolMap (W.rectangle a b l r)) :
    ExtendsColors W a b l r Ω Ω s.extend ℇ ℇ := by
 have : Subsingleton Khovanov.ClosedTangles.emptyWord.basedComplex.IsolatedState :=
   ⟨fun i j => Subtype.ext (Tangle.identity_state_eq_iff.mpr (Subsingleton.elim _ _))⟩
 obtain ⟨i, h⟩ := p.south.point (s.continuousOn_extend.mono p.compact_south)
 obtain ⟨g, z⟩ := p.north.point (s.continuousOn_extend.mono p.compact_north)
 exact ⟨s.continuousOn_extend, (Subsingleton.elim i ℇ) ▸ h, (Subsingleton.elim g ℇ) ▸ z⟩

variable {F : Khovanov.ClosedTangles.emptyWord.basedComplex.complex.Matrices
    Khovanov.ClosedTangles.emptyWord.basedComplex.complex}

lemma closedMovie_entry {z} {q} (k : F ∈ Hom Khovanov.ClosedTangles.emptyWord.basedComplex.complex
      Khovanov.ClosedTangles.emptyWord.basedComplex.complex 0 q)
    (n : TiledMap z (σ t) a b l r ⟨Ω, Ω, q, F, k⟩) (h : RegularSlab σ t a b)
    [Fintype (BoolMap ((σ t).rectangle a b l r))] : F emptyState.val emptyState.val = ∑ p :
      BoolMap ((σ t).rectangle a b l r),
      θ (-φ ↑(coloredPart p.extend ((σ t).rectangle a b l r))) := by
 let S := (σ t).rectangle a b l r
 let V := (show StateSumFormula (σ t) a b l r ⟨Ω, Ω, q, F, k⟩ from stateSum_tiles h n) ℇ ℇ
 change F emptyState.val emptyState.val = _ at V
 refine V.trans ?_
 let f : CompatibleColoring (σ t) a b l r ℇ ℇ≃ BoolMap S := ⟨Subtype.val, fun v => ⟨v, compatible_empty n.boundaryReadings v⟩, fun _ => rfl, fun _ => rfl⟩;
 erw [← f.sum_comp (fun v : BoolMap S => θ (-φ ↑(coloredPart v.extend S)))]
 refine Finset.sum_congr rfl (fun i _ => ?_)
 have H:halfFlips Khovanov.ClosedTangles.emptyWord.basedComplex ℇ=0:=by simp [halfFlips,boundaryFlips,LeePhase.OrientationGauge.flipCount,emptyState];
 unfold weight exponent; rw [H]; simp only [emptyState, LeePhase.RelativePhase.phase_base, Nat.cast_zero, zero_sub, div_one, one_mul]; rfl

end

end OAI.Geometry.Skein.Lee.ColoredMovie
