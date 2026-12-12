import OAI.Geometry.Skein.Projection.ExchangingFactors

/-!
An isotopy interchanging two neighboring input links induces the swap of their factors.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {N : GenericLink} {W : FramedSurface} {l r : List LocatedLink}

lemma PositiveOrderedCones.slice_eq_near_zero (w : PositiveOrderedCones l N W) :
    ∀ᶠ a in 𝓝 (0 : ℝ), W.slice a = (LocatedLink.cones l).slice a := by
 obtain ⟨_, C, rfl, _, h⟩ := w.exists_orderedFamily
 rw [C.cones_locatedLinks.1]
 exact h.agrees_near_zero.mono fun _ h => h.ends

lemma exists_linkFamily {s : List LocatedLink} {k : ℕ} (q : s.length = k)
 (v : r.Pairwise LocatedLink.before) (h : r.Perm s) :
 ∃B : LinkFamily k, B.locatedLinks = s := by
 subst k
 have e : (s.map LocatedLink.x).Nodup :=
    (h.map LocatedLink.x).nodup_iff.mp (List.pairwise_map.mpr (v.imp fun h => ne_of_lt h))
 have j: (List.ofFn (LocatedLink.x ∘ s.get)).Nodup:= by rw [←List.map_ofFn,List.ofFn_get];exact e
 exact ⟨⟨fun i => (s.get i).1, fun i => (s.get i).2, List.nodup_ofFn.mp j⟩, List.ofFn_get _⟩

lemma LinkFamily.permute {n : ℕ} {B : LinkFamily n}
 (w : B.PositiveConicalMovie N W)(v : r.Pairwise LocatedLink.before)(h : r.Perm B.locatedLinks) :
     PositiveOrderedCones r N W :=
 ⟨⟨v, w.zeroOffSupport,
   fun _ u => w.regularOffVertices _ (fun i => u _ (h.mem_iff.mpr (List.mem_ofFn.mpr ⟨_, rfl⟩))),

   fun _ u=> by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp (h.mem_iff.mp u);exact w.agreesNearVertex i,
   w.agreesAtInfinity⟩, w.positive⟩

namespace CompactIsotopy
variable {f : ℝ→Space→Space} {s : List LocatedLink}

def translatesNear (f : Space→Space) (x y : LocatedLink) : Prop :=
   x.1 = y.1 ∧ ∀ᶠ v in 𝓝 x.2, f v = v-x.2+y.2

lemma translated_map (d : CompactIsotopy f) (y : PositiveOrderedCones l N W) {q : ClosedMap}
 (p : LimitingMovieMap W q)
 (h : List.Forall₂ (translatesNear (f 1)) l s)
 (v : r.Pairwise LocatedLink.before)(e : r.Perm s) :
 ∀ᶠ c in 𝓝[>] (0 : ℝ), SmoothInvertible.CompactlySupported (d.ambientInverse c 1) ∧
   PositiveOrderedCones r N (W.pullback (d.ambientInverse c 1)) ∧
   List.Forall₂ (matchesLocatedLink (d.ambientInverse c 1)) l s ∧
   ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀i, ClosedMovieMap (pullbackMovie (W.slice a)
      (Function.uncurry (d.inversePath c 1))) a c i →
       i.target = q.source ∧ LimitingMovieMap (W.pullback (d.ambientInverse c 1)) (i.vcomp q) := by

 obtain ⟨n, C, rfl, _, w⟩ := y.exists_orderedFamily
 obtain ⟨B, rfl⟩ := exists_linkFamily (show s.length = n by rw[←h.length_eq];simp[LinkFamily.locatedLinks]) v e
 have rel (i) : translatesNear (f 1) (C.links i, C.centers i) (B.links i, B.centers i) := by
    rcases i with ⟨i, z⟩

    simpa [LinkFamily.locatedLinks] using
      (List.forall₂_iff_get.mp h).2 i (by simpa [LinkFamily.locatedLinks]) (by simpa [LinkFamily.locatedLinks])
 have y : movesCenters C B f := ⟨funext fun _ => (rel _).1, fun _ => (rel _).2⟩
 filter_upwards [d.short_composition w y p, self_mem_nhdsWithin] with _ m v'
 refine ⟨⟨(d.ambientInverse_smooth _).invertible _, (d.ambientInverse_cocompact v').mono fun _
       n => n 1⟩,
   LinkFamily.permute (d.positiveConicalMovie w y v') v e, List.forall₂_iff_get.mpr ⟨h.length_eq, ?_⟩, ?_⟩
 · intro i a b
   simp only [LinkFamily.locatedLinks, List.get_eq_getElem, List.getElem_ofFn]
   exact ⟨(rel _).1, _, one_pos, agrees_at_vertex d y v' _⟩
 filter_upwards [m] with a j i p'
 obtain ⟨_, _, _, _, u, y, f, r⟩ := j
 have t := y.unique p'
 refine ⟨(show i.target = u.target by cases t;rfl).trans f,
    r.resp (MovieMap.Homotopic.vertical t (MovieMap.Homotopic.refl _) f)⟩

end CompactIsotopy

lemma PositiveOrderedCones.change {l r : List LocatedLink}
 (w : PositiveOrderedCones l N W) {i : ClosedMap}(h : LimitingMovieMap W i)
 (h₁ : r.Pairwise LocatedLink.before)(h₂ : l.map Prod.fst = r.map Prod.fst) :
 ∃f : SpaceTime→SpaceTime, SmoothInvertible.CompactlySupported f ∧ List.Forall₂
   (matchesLocatedLink f) l r ∧
      PositiveOrderedCones r N (W.pullback f) ∧ LimitingMovieMap (W.pullback f) i := by
 obtain ⟨n, C, rfl, on', q⟩ := w.exists_orderedFamily
 obtain ⟨B, rfl⟩ := exists_linkFamily (show r.length = n by
   simpa [LinkFamily.locatedLinks] using congrArg List.length h₂.symm)
   h₁ (List.Perm.refl _)
 have v : B.OrderedCenters :=
   (List.pairwise_ofFn (R := LocatedLink.before) (f := fun i => (B.links i, B.centers i))).mp h₁
 have y:C.links=B.links:=by rw[C.cones_locatedLinks.2,B.cones_locatedLinks.2] at h₂;exact List.ofFn_injective h₂
 obtain ⟨Z, z, ⟨f, m, d, k⟩, p⟩ := (LinkFamily.successive_of on' v y).at q h
 change W.pullback f = Z at k;subst Z
 refine ⟨_, m, List.forall₂_iff_get.mpr ⟨by simp [LinkFamily.locatedLinks], ?_⟩,
     z.positiveOrderedCones v, p⟩
 intro a u w
 simp only [LinkFamily.locatedLinks, List.get_eq_getElem, List.getElem_ofFn]
 exact ⟨congrFun y _, d _⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace ConeSwap
open CompactIsotopy
variable {T : Fin 2→Set Space} {f : ℝ→Space→Space}

def fixedOutsideStrip (R : ℝ) (f : ℝ→Space→Space) : Prop :=
   3<R ∧ ∀p v, R ≤ |v.1| → f p v=v

lemma exists_bounding_strip (d : CompactIsotopy f) : ∃R, fixedOutsideStrip R f := by
  obtain ⟨K, w, y⟩ := mem_cocompact.mp d.fixedAtInfinity
  obtain ⟨r,u⟩:=(w.image (show Continuous (fun v:Space=>|v.1|) from continuous_fst.abs)).bddAbove
  exact ⟨max (r+1) 4,by linarith [le_max_right (r+1) 4],fun _ v h=>
      y (show v ∉ K from fun n => by
        have e:|v.1|≤r:=u (mem_image_of_mem _ n)
        linarith[le_max_left (r+1) 4]) _⟩

variable {R c a : ℝ} {W : FramedSurface}

lemma Box.only (y : fixedOutsideStrip R f) (d : CompactIsotopy f) (z : W.ZeroOffSupport)
 (t:∀v∈(W.slice a).support, R< |v.1|):
 pullbackMovie (W.slice a) (Function.uncurry (d.inversePath c 1)) = constantMovie (W.slice a) := by
 let e := reparam_smooth (c := c) (p := 1) d
 rw [←inverse_reparam, ←pullback_constant_family e.back]
 let B := constantMovie (W.slice a)
 have n:B.ZeroOffSupport:=by rw[show B=constantMovie _ from rfl,←pullback_freezeTime];exact z.etch _
 have v : B.pullback (DiffeomorphismFamily.act DiffeomorphismFamily.id.inv) = B := by
    rw [show (DiffeomorphismFamily.act DiffeomorphismFamily.id.inv : SpaceTime→SpaceTime) =
        id from funext fun x => Prod.ext rfl (((DiffeomorphismFamily.id (E := Space)).invertible
            x.1).right_inv x.2)]
    exact FramedSurface.pullback_id _

 apply Eq.trans _ v
 exact FramedSurface.eq_of_agreeAt fun x => (e.inverse_pullbacks_agree DiffeomorphismFamily.id n
     (t := x.1)
    (fun _ h => (isOpen_lt continuous_const continuous_snd.fst.abs |>.eventually_mem
        (show R < |((_,_):SpaceTime).2.1| from t _ h)).mono fun _ i=>Prod.ext rfl (y.2 _ _ i.le))) _

lemma stationary_map (s : List LocatedLink) (w : s.Pairwise LocatedLink.before) (h : 0 < c) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ClosedMovieMap (constantMovie ((LocatedLink.cones s).slice a)) a c
   (MovieMap.identity (LocatedLink.concatenatedWord s)) := by
 obtain ⟨t, g, u⟩ := ((LocatedLink.identity_on_cones _ w).and self_mem_nhdsWithin).exists
 filter_upwards [Ioo_mem_nhdsGT (show 0 < t from u), Ioo_mem_nhdsGT h] with a p q
 have y := g a t p.1 p.2 le_rfl
 have e := y.admissible
 have z : ((LocatedLink.cones s).slice a).regular :=
   regular_of_slice (σ := fun _ : ℝ => LocatedLink.cones s)
    (e.regularSlab _ (left_mem_Icc.mpr p.2.le)) e.begin
 rw [show LocatedLink.concatenatedWord s = _ from y.ends.1]
 exact ClosedMovieMap.constantMovie ((LocatedLink.zeroOffSupport_cones s).framedCurve _) z e.begin
   q.2

variable {l r : List LocatedLink} {x y : GenericLink}

def originalList (l r : List LocatedLink) (x y : GenericLink) := l++leftLink x 0::rightLink y 0::r

def movedList (l r : List LocatedLink) (x y : GenericLink) := l++leftLink x 1::rightLink y 1::r

def swappedList (l r : List LocatedLink) (x y : GenericLink) := l++rightLink y 1::leftLink x 1::r

structure SeparatedLists (l r : List LocatedLink) (R : ℝ) : Prop where
 ordL : l.Pairwise LocatedLink.before
 ordR : r.Pairwise LocatedLink.before
 lh : ∀v ∈ l, v.x < -R
 rh : ∀v ∈ r, R < v.x

lemma SeparatedLists.left(s : SeparatedLists l r R) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀v ∈ ((LocatedLink.cones l).slice a).support, v.1 < -R :=
 (LocatedLink.localizes_near_centers (U := Iio (-R)) (fun _ m => gt_mem_nhds
       (s.lh _ m))).filter_mono nhdsWithin_le_nhds

lemma SeparatedLists.right(s : SeparatedLists l r R) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀v ∈ ((LocatedLink.cones r).slice a).support, R < v.1 :=
 (LocatedLink.localizes_near_centers (U := Ioi R) (fun _ m => lt_mem_nhds (s.rh _ m))).filter_mono
   nhdsWithin_le_nhds

lemma pair_shrinks (x y : GenericLink) (h : 3 < R) :
 ∀ᶠ a in 𝓝[>] (0:ℝ),∀v∈((pairOfCones x y 0).slice a).support, |v.1| < R:=by
  rw [show pairOfCones x y 0 = LocatedLink.cones [leftLink x 0,
        rightLink y 0] from by simp [pairOfCones, LocatedLink.cones]]
  apply (LocatedLink.localizes_near_centers (l := [leftLink x 0, rightLink y 0])
      (U := Ioo (-R) R) ?_).filter_mono nhdsWithin_le_nhds |>.mono
  · exact fun _ i _ y => abs_lt.mpr (i _ y)
  simp; constructor
  · apply Ioo_mem_nhds<;>norm_num [LocatedLink.x, leftLink, swapPath]<;>linarith
  apply Ioo_mem_nhds<;>norm_num [LocatedLink.x, rightLink, swapPath]<;>linarith

variable {N : GenericLink}

def insertSwap (l r : List LocatedLink) (j : ClosedMap) : ClosedMap :=
   (MovieMap.identity (LocatedLink.concatenatedWord l)).horizontalComp
     (j.horizontalComp (MovieMap.identity (LocatedLink.concatenatedWord r)))

lemma closed_swap_map (k : SwapIsotopy f T) (b : fixedOutsideStrip R f) (s : SeparatedLists l r R)
    (v : PositiveOrderedCones (originalList l r x y) N W)
    (n : 0 < c) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃j, SwapsFactors (closedWord y.curve) (closedWord x.curve) j ∧
   ClosedMovieMap (pullbackMovie (W.slice a) (Function.uncurry (k.inversePath c 1))) a c
     (insertSwap l r j) := by
 filter_upwards [s.left, s.right, pair_shrinks x y b.1,
    stationary_map _ s.ordL n, stationary_map _ s.ordR n, exists_swap_map x y k n,
    v.slice_eq_near_zero.filter_mono nhdsWithin_le_nhds] with a L H V u v t p
 obtain ⟨j, w, e⟩ := t
 refine ⟨_, e, ?_⟩
 let ll := constantMovie ((LocatedLink.cones l).slice a)
 let rr := constantMovie ((LocatedLink.cones r).slice a)
 let G := swapMovie x y k c a

 have la:ll.ZeroOffSupport:=by unfold ll;rw[←pullback_freezeTime];exact (LocatedLink.zeroOffSupport_cones l).etch (freezeTime a)
 have ra:rr.ZeroOffSupport:=by unfold rr;rw[←pullback_freezeTime];exact (LocatedLink.zeroOffSupport_cones r).etch (freezeTime a)
 have gg : G.ZeroOffSupport := by
    unfold G swapMovie;rw[←pullback_constant_family k.inversePath_smooth, ←pullback_freezeTime]
    exact (((GenericLink.zeroOffSupport_cone _ _).add (GenericLink.zeroOffSupport_cone _ _)).etch
        _).etch _
 have mid:∀z∈G.support, |z.2.1|<R:=by
   intro z h
   by_contra! y
   have q := V _ h
   have m : k.inversePath c 1 z.1 z.2 = z.2 :=
      (k.invertible _).bijective.1 (((k.invertible _).right_inv _).trans (b.2 _ _ y).symm)
   change |(k.inversePath c 1 z.1 z.2).1|<_ at q
   rw[m] at q;exact y.not_gt q
 rw [p, show LocatedLink.cones (originalList l r x y) =
     LocatedLink.cones l+(pairOfCones x y 0+LocatedLink.cones r)
     by simp[originalList,pairOfCones,LocatedLink.cones,add_assoc],←pullback_constant_family k.inversePath_smooth,←pullback_freezeTime,
       FramedSurface.pullback_add, FramedSurface.pullback_add, FramedSurface.pullback_add, FramedSurface.pullback_add,
       pullback_freezeTime, pullback_freezeTime, pullback_freezeTime, pullback_constant_family k.inversePath_smooth, pullback_constant_family k.inversePath_smooth, pullback_constant_family k.inversePath_smooth,
       Box.only b _ (LocatedLink.zeroOffSupport_cones l)
          (fun x e => ((show R < -x.1 by linarith[L x e]).trans_le (neg_le_abs _)) ),
       Box.only b _ (LocatedLink.zeroOffSupport_cones r) (fun x e => (H _ e).trans_le (le_abs_self _))]

 have z: -R<R:= by linarith[b.1]
 exact u.row la (gg.add ra)
     (w.row (m := R) gg ra v (fun _ h => (abs_lt.mp (mid _ h.2)).2) (fun _ h => H _ h.2))
     (m := -R) (fun _ h => L _ h.2)
     (fun _ h => h.2.elim (fun y => (abs_lt.mp (mid _ y)).1) (fun y => z.trans (H _ y)))

end ConeSwap

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace ConeSwap
open CompactIsotopy
variable {R : ℝ} {T : Fin 2→Set Space} {f : ℝ→Space→Space}
variable {l r : List LocatedLink} {x y : GenericLink} {N : GenericLink} {W : FramedSurface}

lemma ordered_append (s : SeparatedLists l r R) {a b : LocatedLink}
 (left:-R < a.x)(h : a.before b)(right : b.x < R) :
 (l++a::b::r).Pairwise LocatedLink.before := List.pairwise_append.mpr
    ⟨s.ordL, List.pairwise_cons.mpr
      ⟨fun v k => (List.mem_cons.mp k).elim (fun t => t ▸ h)
              (fun t => lt_trans h (right.trans (s.rh _ t))),
       List.pairwise_cons.mpr ⟨fun _ n=>right.trans (s.rh _ n),s.ordR⟩⟩,by
     intro i hi j hj
     rcases List.mem_cons.mp hj with t|u
     · rw[t];exact (s.lh _ hi).trans left
     rcases List.mem_cons.mp u with t|v
     · rw[t];exact (s.lh _ hi).trans (left.trans h)
     exact (s.lh _ hi).trans (left.trans (lt_trans h (right.trans (s.rh _ v))))⟩

lemma swap (k : SwapIsotopy f T) (b : fixedOutsideStrip R f) (s : SeparatedLists l r R)
    {p : ClosedMap}
 (v : PositiveOrderedCones (originalList l r x y) N W)(q : LimitingMovieMap W p) :

 ∃g : SpaceTime→SpaceTime, SmoothInvertible.CompactlySupported g ∧
  PositiveOrderedCones (swappedList l r x y) N (W.pullback g) ∧
  List.Forall₂ (matchesLocatedLink g) (originalList l r x y) (movedList l r x y) ∧

  ∃j, SwapsFactors (closedWord y.curve) (closedWord x.curve) j ∧
    LimitingMovieMap (W.pullback g) ((insertSwap l r j).vcomp p) := by

 have h(w:LocatedLink)(x:R < |w.x|):translatesNear (f 1) w w:=
   ⟨rfl, ((isOpen_lt continuous_const continuous_fst.abs).eventually_mem x).mono fun _ j => by
     rw[b.2 _ _ j.le];simp⟩
 have e : List.Forall₂ (translatesNear (f 1)) (originalList l r x y) (movedList l r x y) := by

    refine List.rel_append ((List.forall₂_same).mpr ?_)
      (.cons ?_ (.cons ?_ ((List.forall₂_same).mpr ?_)))
    · intro w m;exact h _ (by linarith [s.lh _ m, neg_le_abs w.x])
    · exact ⟨rfl, ((k.isOpen 0).eventually_mem (k.center_mem 0)).mono fun _ t => by rw[k.agreesOn _ _ one_mem_unitSegment t];simp [leftLink, MovingFrames.motion]⟩
    · exact ⟨rfl, ((k.isOpen 1).eventually_mem (k.center_mem 1)).mono fun _ t => by rw[k.agreesOn _ _ one_mem_unitSegment t];simp [rightLink, MovingFrames.motion]⟩
    intro w m;exact h _ ((s.rh _ m).trans_le (le_abs_self _))
 have u : (swappedList l r x y).Pairwise LocatedLink.before := by
    unfold swappedList
    apply ordered_append s<;>norm_num [leftLink, rightLink, swapPath, LocatedLink.x, LocatedLink.before]<;>linarith [b.1]
 obtain ⟨c, ⟨m, w, x, h⟩, y⟩ :=
   ((translated_map k.toCompactIsotopy v q e u
     (List.Perm.append_left _ (.swap _ _ _))).and self_mem_nhdsWithin).exists

 obtain ⟨a, k, j, n, b⟩ := (h.and (closed_swap_map k b s v y)).exists
 exact ⟨_, m, w, x, j, n, (k _ b).2⟩

lemma exists_placed_left(l : List LocatedLink) (v : ℝ) :
    ∃s : List LocatedLink, s.Pairwise LocatedLink.before ∧
       (∀i ∈ s, i.x < v) ∧ s.map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil=>exact ⟨[], by simp⟩
  | cons a l ih=>
    obtain ⟨s, n, d, j⟩ := ih
    obtain ⟨y, q⟩ := (Set.finite_range (LocatedLink.x ∘ s.get)).bddBelow
    let x : LocatedLink := (a.1, (min v y-1, 0))
    exact ⟨x::s, List.pairwise_cons.mpr ⟨fun i m => by
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp m
        exact lt_of_lt_of_le (lt_of_lt_of_le (sub_one_lt _) (min_le_right v y)) (q (Set.mem_range_self j)), n⟩,
        by simp;exact ⟨lt_of_lt_of_le (sub_one_lt _) (min_le_left _ _),fun _ _ _ _ j=>d _ j⟩,by simp [x,j]⟩

lemma exists_placed_right(r : List LocatedLink) (v : ℝ) :
    ∃s : List LocatedLink, s.Pairwise LocatedLink.before ∧
       (∀i ∈ s, v < i.x) ∧ s.map Prod.fst = r.map Prod.fst := by
  induction r generalizing v with
  | nil=>exact ⟨[], by simp⟩
  | cons a l ih=>
    obtain ⟨s, n, d, j⟩ := ih (v+1)
    let x : LocatedLink := (a.1, (v+1, 0))

    exact ⟨x::s, List.pairwise_cons.mpr ⟨d, n⟩,
         by simp; exact ⟨lt_add_one _, fun _ _ _ _ g=>(lt_add_one _).trans (d _ g)⟩,
         by simp [x,j]⟩

end ConeSwap

lemma forall₂_mono {ι α γ : Type*} {f : ι→α→Prop} {g : α→γ→Prop} {h : ι→γ→Prop}
 {l r s}(i : ∀x y z, f x y → g y z → h x z)
 (v : List.Forall₂ f l s) (w : List.Forall₂ g s r) : List.Forall₂ h l r := by
 induction v generalizing r with
 | nil=>cases w; constructor
 | cons _ _ m=>cases w; exact .cons (i _ _ _ ‹_› ‹_›) (m ‹_›)

lemma forall₂_of_append {ι α : Type*} {q : ι→α→Prop} {l l' r r'}
 (e : l.length = l'.length)
 (v : List.Forall₂ q (l++r) (l'++r')) :
   List.Forall₂ q l l' ∧ List.Forall₂ q r r' := by
 exact ⟨(by simpa [←e] using List.forall₂_take_append _ _ _ v),
        (by simpa [←e] using List.forall₂_drop_append _ _ _ v)⟩

lemma matchesLocatedLink.trans {f g : SpaceTime→SpaceTime} {x y z : LocatedLink}
 (c : Continuous g)(h : matchesLocatedLink f x y)(e : matchesLocatedLink g y z) :
   matchesLocatedLink (f ∘ g) x z :=
 ⟨h.1.trans e.1, @AgreesWithDilations.trans Unit (fun _ => GenericLink.vertex z.2)
   (fun _ => GenericLink.vertex y.2) (fun _ => GenericLink.vertex x.2)
      _ _ (fun _ => e.2) (fun _ => h.2) c ()⟩

namespace ConeSwap
variable {l r : List LocatedLink} {N : GenericLink} {W : FramedSurface}

theorem swapped {c d : LocatedLink} {p : ClosedMap}
 (v : PositiveOrderedCones (l++c::d::r) N W)(q : LimitingMovieMap W p) :
 ∃f : SpaceTime→SpaceTime, SmoothInvertible.CompactlySupported f ∧ ∃l' r' x y,
     List.Forall₂ (matchesLocatedLink f) (l++d::c::r) (l'++y::x::r') ∧
     PositiveOrderedCones (l'++y::x::r') N (W.pullback f) ∧
     ∃j, SwapsFactors (closedWord d.1.curve) (closedWord c.1.curve) j ∧
         LimitingMovieMap (W.pullback f) ((insertSwap l r j).vcomp p) := by

 obtain ⟨_, _, k⟩ := movingFrames.extend
 obtain ⟨R, b⟩ := exists_bounding_strip k.toCompactIsotopy
 obtain ⟨L, u, o, f⟩ := exists_placed_left l (-R)
 obtain ⟨D, a, i, g⟩ := exists_placed_right r R

 have s : SeparatedLists L D R := ⟨u, a, o, i⟩
 have y : (originalList L D c.1 d.1).Pairwise LocatedLink.before := by
   unfold originalList;apply ordered_append s<;>norm_num [leftLink, rightLink, swapPath, LocatedLink.before, LocatedLink.x]<;>linarith [b.1]

 obtain ⟨m, w, e, x, t⟩ := v.change q y (by simp [originalList, f, g, leftLink, rightLink])
 obtain ⟨j, h, p, z, A, jA, qA⟩ := swap k b s x t

 rw [pullback_comp _ (w.smooth.differentiable (by simp)) (h.smooth.differentiable (by simp))] at qA p
 refine ⟨m ∘ j, ⟨w.mul h.toSmoothInvertible, (w.large.and h.large).mono fun _ n => by rw [Function.comp_apply, n.2]; exact n.1⟩, _, _, _, _, ?_, p,
    _,jA,by simpa [insertSwap,LocatedLink.concatenatedWord,f,g] using qA⟩
 have d :=
   forall₂_mono (g := matchesLocatedLink j) (f := matchesLocatedLink m)
     (h := matchesLocatedLink (m ∘ j))
    (fun _ _ _ => matchesLocatedLink.trans h.smooth.continuous) e z
 unfold originalList movedList at d
 obtain ⟨a, h⟩ := forall₂_of_append (by simpa using congrArg List.length f.symm) d
 simp only [List.forall₂_cons] at h
 exact List.rel_append a (.cons h.2.1 (.cons h.1 h.2.2))

end ConeSwap

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

abbrev AmbientHomeomorph := SpaceTime ≃ₜ SpaceTime

variable {f g : AmbientHomeomorph} {x : SpaceTime}

namespace LocallyInvertible
variable {f g : SpaceTime→SpaceTime}

lemma differentiableAt (h : LocallyInvertible f x) : DifferentiableAt ℝ f x :=
  h.smoothNear.self_of_nhds.differentiableAt (by simp)

lemma comp (w : LocallyInvertible f (g x)) (k : LocallyInvertible g x) :
    LocallyInvertible (f ∘ g) x :=
 ⟨((k.differentiableAt.continuousAt.eventually w.smoothNear).and k.smoothNear).mono fun _
     i => i.1.comp _ i.2,
   by rw[fderiv_comp _ w.differentiableAt k.differentiableAt];exact w.surjective_deriv.comp k.surjective_deriv⟩

lemma congr (k : LocallyInvertible g x) (e : f=ᶠ[𝓝 x]g) : LocallyInvertible f x :=
  ⟨(k.smoothNear.and e.eventually.eventually_nhds).mono fun _ y => y.1.congr_of_eventuallyEq y.2,
   by rw[e.fderiv_eq];exact k.surjective_deriv⟩

lemma inverse {F : AmbientHomeomorph} (k : LocallyInvertible F x) :
    LocallyInvertible F.symm (F x) :=
  k.locallyInvertible_inverse (Eventually.of_forall F.symm_apply_apply)

lemma smoothInvertible {f : AmbientHomeomorph} (n : ∀x, LocallyInvertible f x) :
    SmoothInvertible f :=
  ⟨contDiff_iff_contDiffAt.mpr (fun _ => (n _).smoothNear.self_of_nhds), f.bijective,
      fun _ => (n _).surjective_deriv⟩

end LocallyInvertible

lemma SmoothInvertible.locallyInvertible {f : SpaceTime→SpaceTime} (h : SmoothInvertible f)
    (x : SpaceTime) :
    LocallyInvertible f x :=
   ⟨Eventually.of_forall fun _ => h.smooth.contDiffAt, h.surjective_fderiv x⟩

lemma LocallyInvertible.id {x : SpaceTime} : LocallyInvertible _root_.id x :=
  SmoothInvertible.id.locallyInvertible _

structure PullsBackAt(W Z : FramedSurface) (f : SpaceTime→SpaceTime) (x : SpaceTime) : Prop where
  mem : f x ∈ W.support ↔ x ∈ Z.support
  locallyInvertible : x ∈ Z.support→LocallyInvertible f x
  conormal_eq : x ∈ Z.support→(W.pullback f).conormal x = Z.conormal x

namespace PullsBackAt
variable {W Z A : FramedSurface} {f g : SpaceTime→SpaceTime} {x : SpaceTime}

lemma pullback (n : LocallyInvertible f x) : PullsBackAt W (W.pullback f) f x :=
  ⟨Iff.rfl, fun _ => n, fun _ => rfl⟩

lemma make (n : LocallyInvertible f x) (a : (W.pullback f).AgreeAt Z x) : PullsBackAt W Z f x :=
  ⟨a.1, fun _ => n, fun _ => a.2⟩

lemma make' (a : W.AgreeAt Z x) : PullsBackAt W Z _root_.id x :=
  make LocallyInvertible.id (by rwa[show W.pullback _root_.id = W from FramedSurface.pullback_id _])

lemma refl (W : FramedSurface) (x : SpaceTime) : PullsBackAt W W _root_.id x :=
  make' (FramedSurface.AgreeAt.refl W x)

lemma resp (a:PullsBackAt W Z f x)(e:g=ᶠ[𝓝 x]f):PullsBackAt W Z g x:=⟨by rw[e.eq_of_nhds];exact a.mem,
 fun u => (a.locallyInvertible u).congr e, fun m => (FramedSurface.AgreeAt.etch (FramedSurface.AgreeAt.refl ..) e).2.trans (a.conormal_eq m)⟩

lemma agrees_pullback (a : PullsBackAt W Z f x) (w : W.ZeroOffSupport) (z : Z.ZeroOffSupport) :
    (W.pullback f).AgreeAt Z x := by
 by_cases u : x ∈ Z.support
 · exact ⟨a.mem, a.conormal_eq u⟩
 exact ((w.etch f).copy (mt a.mem.mp u)).trans (z.copy u).symm

lemma comp (a : PullsBackAt W A f (g x)) (b : PullsBackAt A Z g x) : PullsBackAt W Z (f∘g) x := by
 refine ⟨a.mem.trans b.mem, fun n => (a.locallyInvertible (b.mem.mpr n)).comp
     (b.locallyInvertible n), ?_⟩
 intro u
 have v := b.mem.mpr u
 exact (FramedSurface.AgreeAt.comp _ (a.locallyInvertible v).differentiableAt
     (b.locallyInvertible u).differentiableAt).symm.2.trans
   ((FramedSurface.AgreeAt.etch (show (W.pullback f).AgreeAt A (g x) from ⟨a.mem, a.conormal_eq v⟩)
      EventuallyEq.rfl).2.trans (b.conormal_eq u))

lemma inv {f : AmbientHomeomorph} (a : PullsBackAt W Z f x) : PullsBackAt Z W f.symm (f x) := by
 refine ⟨by rw[f.symm_apply_apply];exact a.mem.symm, fun w => (a.locallyInvertible (a.mem.mp w)).inverse, ?_⟩
 intro w
 have b := a.mem.mp w; have n := a.locallyInvertible b
 have h:(W.pullback f).AgreeAt Z (f.symm (f x)):=by rw[f.symm_apply_apply];exact ⟨a.mem,a.conormal_eq b⟩
 exact (h.symm.etch (by rfl)).2.trans
    ((FramedSurface.AgreeAt.comp W ((by rwa[f.symm_apply_apply] : LocallyInvertible f _)).differentiableAt n.inverse.differentiableAt).2.trans
      (((refl ..).resp (show f ∘ f.symm =ᶠ[_] id from
       Eventually.of_forall f.apply_symm_apply)).conormal_eq w))

lemma of_not_mem (a : f x ∉ W.support) (b : x ∉ Z.support) : PullsBackAt W Z f x :=
  ⟨iff_of_false a b, fun m => (b m).elim, fun m => (b m).elim⟩

end PullsBackAt

def translation (y : SpaceTime) : AmbientHomeomorph := Homeomorph.addRight y

lemma translation_smoothInvertible(y : SpaceTime) : SmoothInvertible (translation y) := by
 simpa [show (dilation 1 y) = fun x => x+y from funext
     fun x => by simp[dilation], translation] using dilation.f (one_ne_zero (α := ℝ)) y

lemma PullsBackAt.zoom(M : GenericLink) (x y) {r : ℝ} (h : 0 < r) (a) :
   PullsBackAt (M.Cone y) (M.Cone x) (GenericLink.zoom x y r) a := by
  have n : SmoothInvertible (GenericLink.zoom x y r) := by
    convert dilation.f h.ne' (-r • GenericLink.vertex x + GenericLink.vertex y) using 1
    funext x; simp [GenericLink.zoom, dilation, sub_eq_add_neg, smul_add, add_assoc]
  exact make (n.locallyInvertible _) (GenericLink.scale h ..)

lemma PullsBackAt.dilation(M : GenericLink) {r : ℝ} (h : 0 < r) (a) :
  PullsBackAt (M.Cone 0) (M.Cone 0) (r • ·) a := by
 simpa [show GenericLink.zoom 0 0 r = fun x => r • x from funext
     fun x => by simp [GenericLink.zoom, show GenericLink.vertex 0 = 0 from rfl]] using zoom M 0 0 h
   a

structure ConeChart where
 link : GenericLink
 chart : AmbientHomeomorph
 locallyInvertible (x : SpaceTime)(u : x ≠ 0) : LocallyInvertible chart x

namespace ConeChart

def vertex(x : ConeChart) : SpaceTime := x.chart 0

variable {s t u : ConeChart}

def Matches(f : SpaceTime→SpaceTime) (s t : ConeChart) : Prop :=
   s.link = t.link ∧ ∃k : ℝ, 0 < k ∧ ∀ᶠ x in 𝓝 (0 : SpaceTime), f (t.chart x) = s.chart (k • x)

lemma Matches.base {f : SpaceTime→SpaceTime} (h : Matches f s t) : f t.vertex = s.vertex := by
  rw[vertex, h.2.choose_spec.2.self_of_nhds, smul_zero];rfl

lemma Matches.trans {f g : SpaceTime→SpaceTime} (a : Matches f s t) (b : Matches g t u) :
    Matches (f∘g) s u := by
 obtain ⟨m, k, i, j⟩ := a;obtain ⟨p, r, z, w⟩ := b
 refine ⟨m.trans p, _, mul_pos i z, ?_⟩
 have h:Tendsto (r • ·) (𝓝 (0:SpaceTime)) (𝓝 0) := by simpa [ContinuousAt] using! (continuousAt_const.smul (continuousAt_id (x:=(0:SpaceTime))) (f:=fun _=>r))
 filter_upwards [w, h.eventually j] with x e t
 rw [Function.comp_apply, e, t, mul_smul]

lemma Matches.inv (a : Matches f s t) : Matches f.symm t s := by
 obtain ⟨m, k, i, j⟩ := a
 refine ⟨m.symm, _, inv_pos.mpr i, ?_⟩
 have h:Tendsto (k⁻¹ • ·) (𝓝 (0:SpaceTime)) (𝓝 0):=by simpa [ContinuousAt] using! continuousAt_const.smul (continuousAt_id (x:=(0:SpaceTime))) (f:=fun _=>k⁻¹)
 filter_upwards [h.eventually j] with x e
 rw [smul_inv_smul₀ i.ne'] at e
 rw [←e, f.symm_apply_apply]

lemma Matches.resp {f g : SpaceTime→SpaceTime} (a : Matches f s t) (b : g=ᶠ[𝓝 t.vertex]f) :
    Matches g s t := by
 obtain ⟨m, k, p, n⟩ := a
 exact ⟨m, k, p, ((t.chart.continuous.continuousAt.eventually b.eventually).and n).mono fun _
     y => y.1.trans y.2⟩

lemma Matches.refl (t : ConeChart) : Matches id t t :=
  ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw[one_smul];rfl⟩

end ConeChart

end

end OAI.Geometry.Skein.Projection
