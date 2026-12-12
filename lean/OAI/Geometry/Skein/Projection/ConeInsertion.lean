import OAI.Geometry.Skein.Projection.OrderedCones

/-!
Insert a scaled conical movie at a vertex and identify the composite map.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace ConeInsertion
variable {lo hi : ℝ} {s : LocatedLink} {W Z : FramedSurface} {ρ a c : ℝ} {l r l' : List LocatedLink}
  {p i : ClosedMap} {N : GenericLink}
open GenericLink

def insertScaled(s : LocatedLink) (ρ : ℝ) (Z : FramedSurface) := Z.pullback (zoom s.2 0 ρ⁻¹)

lemma LimitingMovieMap.ret (q : Projection.LimitingMovieMap W i) (s : PositiveOrderedCones l N W) :
    ∀ᶠ u in atTop, ∀ᶠ a in 𝓝[>] (0 : ℝ), ClosedMovieMap W a u i := by
 obtain ⟨_, C, rfl, _, v⟩ := s.exists_orderedFamily
 obtain ⟨t, x⟩ := eventually_atTop.mp v.toConicalMovie.conicalIsotopy.generic_atTop
 filter_upwards [eventually_ge_atTop t, eventually_gt_atTop 0] with u b z
 filter_upwards [eventually_Ioc v.generic_near_zero, Ioo_mem_nhdsGT z] with a j e
 exact q.closedMovieMap ⟨e, j, fun _ r => x _ (b.trans r) 0⟩ v.toConicalMovie.upperCompactAt
   v.zeroOffSupport

lemma small_insertion_map (b : Projection.LimitingMovieMap Z i) (h : PositiveOrderedCones l s.1 Z)
 (n : 0 < c) :
 ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ClosedMovieMap (insertScaled s ρ Z) a c i := by
 have t : Tendsto (fun ρ : ℝ => ρ⁻¹*c) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.atTop_mul_const n
 filter_upwards [t.eventually (LimitingMovieMap.ret b h), self_mem_nhdsWithin] with ρ e j
 have n' := inv_pos.mpr (show 0 < ρ from j)

 have q : Tendsto (fun a : ℝ => ρ⁻¹*a) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
     ⟨(by rw [show 𝓝 0=𝓝 (ρ⁻¹*0) by rw[mul_zero]];exact ((continuous_const (y := ρ⁻¹)).mul continuous_id).continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)),
     (Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t) fun _ v => mul_pos n' v)⟩
 filter_upwards [q.eventually e] with a g
 let T := affineRescaling (show 0 < ρ from j)
 have f : ClosedMovieMap ((affineRescaling (show 0 < ρ from j)).pullback Z) a c i :=
   AffineTime.closedMovieMap (by
   convert g using 1
   change a/ρ = _
   rotate_left; change c/ρ = _
   all_goals rw [div_eq_mul_inv, mul_comm])

 have m :=
   f.isotopy_invariant (PathCondition.adjust (s := fun _ => ρ⁻¹) (f := fun _ => -(ρ⁻¹ • s.2))
    f.admissible (fun _ _ => n') (fun _ _ => Eventually.of_forall fun _ => contDiffAt_const)
    (fun _ _ => Eventually.of_forall fun _ => contDiffAt_const)).symm
 unfold insertScaled
 unfold AffineTime.pullback FramedSurface.adjust at m
 rw[pullback_comp _ (T.smooth.differentiable (by simp))
      (by unfold spatialDilation dilation;fun_prop)] at m
 rw [show T.lift ∘ spatialDilation (fun _ => ρ⁻¹) (fun _ => -(ρ⁻¹ • s.2))
         = zoom s.2 0 ρ⁻¹ from funext fun x => Prod.ext
       (show x.1/ρ=_ by simp [GenericLink.time_zoom,div_eq_mul_inv,mul_comm]) (by simp [zoom,GenericLink.vertex,sub_eq_add_neg,smul_add,Function.comp,AffineTime.lift,spatialDilation,dilation])] at m
 exact m

structure ReplacesCone (s : LocatedLink) (ρ : ℝ) (Q : Set SpaceTime) (W Z A : FramedSurface) :
    Prop where
  positive : 0 < ρ
  inside (x)(m : x ∈ Q) : A.AgreeAt (insertScaled s ρ Z) x
  outside (x)(m : x ∉ Q) : A.AgreeAt W x

lemma ReplacesCone.pos {Q : Set SpaceTime} {A} (k : ReplacesCone s ρ Q W Z A)
 (w : ∀x ∈ W.support, 0 < x.1)(z : ∀x ∈ Z.support, 0 < x.1) : ∀x ∈ A.support, 0 < x.1 := by
 intro x e
 by_cases m : x ∈ Q
 · have u := z _ ((k.inside x m).1.mp e)
   change 0 < (zoom _ _ _ _).1 at u
   rwa [GenericLink.time_zoom, mul_pos_iff_of_pos_left (inv_pos.mpr k.positive)] at u
 exact w _ ((k.outside x m).1.mp e)

def surrounded (l r : List LocatedLink) (U : FramedSurface) :=
  LocatedLink.cones l + (U+LocatedLink.cones r)

lemma cones_append (l s r) : LocatedLink.cones (l++s::r) = surrounded l r s.cone := by
   unfold surrounded LocatedLink.cones;rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]

variable {Q : Set SpaceTime}

lemma agrees_outside (u : PositiveOrderedCones l s.1 Z) {U : Set SpaceTime}
    (g : U∈𝓝 (GenericLink.vertex s.2)) :
 ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀x ∉ U, (insertScaled s ρ Z).AgreeAt s.cone x := by
 obtain ⟨K, j, h⟩ := mem_cocompact.mp u.agreesAtInfinity
 have e : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀z ∈ K, zoom 0 s.2 ρ z ∈ U :=
   UpperCompactAt.near_uniform j (fun z _ => ((show Continuous (fun y : ℝ×SpaceTime => zoom 0 s.2 y.1 y.2) from
     by unfold zoom;fun_prop).continuousAt).eventually (show U∈𝓝 _ from by simp[zoom];exact g))
 filter_upwards [self_mem_nhdsWithin, (e.filter_mono nhdsWithin_le_nhds)] with ρ v q x a
 have b := h (show zoom s.2 0 ρ⁻¹ x ∉ K from fun y => a (by
    simpa [zoom, (show 0 < ρ from v).ne'] using q _ y))
 exact (b.etch (EventuallyEq.refl _ _)).trans (GenericLink.scale (inv_pos.mpr v) _ _ _ _)

def separated (U V Y : FramedSurface) (lo hi b : ℝ) : Prop :=
    (∀x ∈ V.support, x.1 ≤ b→x.2.1 < lo) ∧
    (∀x ∈ U.support, x.1 ≤ b→ lo < x.2.1 ∧ x.2.1 < hi) ∧
    (∀x ∈ Y.support, x.1 ≤ b→ hi < x.2.1)

lemma eventually_left {x : ℝ} (t : ∀i ∈ l, i.x < x) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀z ∈ (LocatedLink.cones l).support, z.1 ≤ a→z.2.1 < x := by
 filter_upwards [eventually_Ioc ((LocatedLink.localizes_near_centers
    (U := Iio x) (fun _ p => gt_mem_nhds (t _ p))).filter_mono nhdsWithin_le_nhds)] with a y z h k
 obtain ⟨j, _, m⟩ := LocatedLink.mem_cones.mp h
 exact y _ ⟨(GenericLink.shell m).1, k⟩ _ h

lemma eventually_right {x : ℝ} (t : ∀i ∈ l, x < i.x) :
 ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀z ∈ (LocatedLink.cones l).support, z.1 ≤ a→x < z.2.1 := by
 filter_upwards [eventually_Ioc ((LocatedLink.localizes_near_centers
    (U := Ioi x) (fun _ p => lt_mem_nhds (t _ p))).filter_mono nhdsWithin_le_nhds)] with a y z h k
 obtain ⟨j, _, m⟩ := LocatedLink.mem_cones.mp h
 exact y _ ⟨(GenericLink.shell m).1, k⟩ _ h

lemma limitingMap_substitution
   {A : FramedSurface}{lo hi : ℝ}
   (sn : separated (insertScaled s ρ Z) (LocatedLink.cones l) (LocatedLink.cones r) lo hi c)(en :
       lo < hi)
   (d : Z.ZeroOffSupport)
   (left : ∀a ∈ Ioo 0 c, ClosedMovieMap (LocatedLink.cones l) a c
       (MovieMap.identity (LocatedLink.concatenatedWord l)))
   (right : ∀a ∈ Ioo 0 c, ClosedMovieMap (LocatedLink.cones r) a c
       (MovieMap.identity (LocatedLink.concatenatedWord r)))
   (n : 0 < c)
   (top : ∀ᶠ b in atTop, ClosedMovieMap W c b p)
   (mid : ∀ᶠ a in 𝓝[>] (0 : ℝ), ClosedMovieMap (insertScaled s ρ Z) a c i)
   (below : ∀a ∈ Ioo 0 c, AgreeNearSlab (surrounded l r (insertScaled s ρ Z)) A a c)
   (above : ∀b, AgreeNearSlab W A c b) :
 Projection.LimitingMovieMap A (((MovieMap.identity (LocatedLink.concatenatedWord l)).horizontalComp
       (i.horizontalComp (MovieMap.identity (LocatedLink.concatenatedWord r)))).vcomp p) := by
 filter_upwards [mid, Ioo_mem_nhdsGT n] with a h e
 have q := h.row (d.etch _) (LocatedLink.zeroOffSupport_cones _) (right a e)
      (m := hi) (fun x t => (sn.2.1 x t.2 t.1.2).2) (fun x t => sn.2.2 x t.2 t.1.2)
 have f :=
   (left a e).row (LocatedLink.zeroOffSupport_cones _) ((d.etch _).add
       (LocatedLink.zeroOffSupport_cones _)) q
      (m := lo) (fun x t => sn.1 _ t.2 t.1.2) (fun x t => t.2.elim
         (fun y => (sn.2.1 x y t.1.2).1) (fun y => en.trans (sn.2.2 x y t.1.2)))
 exact top.mono fun b g => ((f.agreeAtTime (below _ e)).compose (g.agreeAtTime (above b))).2

def scaledLink (s : LocatedLink) (ρ : ℝ) (i : LocatedLink) : LocatedLink := (i.1, ρ • i.2+s.2)

lemma exists_left_bound (l : List LocatedLink) (s : LocatedLink) (t : ∀i ∈ l, i.x < s.x) :
    ∃lo : ℝ, lo < s.x ∧ ∀i ∈ l, i.x < lo := by
  induction l
  · exact ⟨_, sub_one_lt _, fun _ h => (List.not_mem_nil h).elim⟩
  rename_i a l ih
  obtain ⟨x, b, d⟩ := ih (fun _ h => t _ (List.mem_cons_of_mem _ h))
  obtain ⟨u, m, n⟩ := exists_between (t _ List.mem_cons_self)
  exact ⟨max x u, max_lt b n, fun _ g => by
     cases List.mem_cons.mp g with
     | inl e=> rw[e];exact m.trans_le (le_max_right ..)
     | inr e=>exact (d _ e).trans_le (le_max_left ..)⟩

lemma eventually_ordered (q : l'.Pairwise LocatedLink.before)
 (j : l.Pairwise LocatedLink.before)(x : ∀i ∈ l, LocatedLink.x i < lo)
 (e : r.Pairwise LocatedLink.before)(y : ∀i ∈ r, hi < LocatedLink.x i)
 (m : s.x ∈ Ioo lo hi) :
   ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (l++ l'.map (scaledLink s ρ) ++r).Pairwise LocatedLink.before := by
 have u : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀i ∈ l'.map (scaledLink s ρ), i.x ∈ Ioo lo hi := by
   have v : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀i : {i//i ∈ l'}, (scaledLink s ρ i).x ∈ Ioo lo hi := by

     let:Finite {i//i∈l'}:= by infer_instance
     rw [eventually_all];intro i
     exact (show Continuous (fun ρ : ℝ => (scaledLink s ρ i).x) from by unfold LocatedLink.x scaledLink; dsimp;fun_prop).continuousAt.eventually
       (isOpen_Ioo.eventually_mem (by simpa [scaledLink, LocatedLink.x] using m))

   filter_upwards [v] with _ h i p
   obtain ⟨a, k, rfl⟩ := List.mem_map.mp p;exact h ⟨_, k⟩

 filter_upwards [u.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ v g
 rw [List.pairwise_append]
 refine ⟨List.pairwise_append.mpr ⟨j, List.pairwise_map.mpr (?_), fun _ a _ b => (x _ a).trans
       (v _ b).1⟩, e, ?_⟩
 · exact q.imp (fun {_ _} h => by
      simp [LocatedLink.before, LocatedLink.x, scaledLink]
      exact mul_lt_mul_of_pos_left h (show 0 < ρ from g))
 exact fun i a j b => lt_trans ((List.mem_append.mp a).elim (fun h => (x _ h).trans (m.1.trans m.2))
     (fun h => (v _ h).2)) (y _ b)

end ConeInsertion

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace ConeInsertion
open GenericLink
variable {s : LocatedLink} {W Z : FramedSurface} {Q : Set SpaceTime} {l r l' : List LocatedLink}
  {p i : ClosedMap} {N : GenericLink}

theorem eventually_substitution (h : PositiveOrderedCones (l++s::r) N W)
    (w : Projection.LimitingMovieMap W p) (j : PositiveOrderedCones l' s.1 Z)
    (v : Projection.LimitingMovieMap Z i)
 (hq : Q∈𝓝 (GenericLink.vertex s.2))(q : ∀x ∈ Q, W.AgreeAt s.cone x) :
 ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
 (l++l'.map (scaledLink s ρ) ++ r).Pairwise LocatedLink.before ∧
 ∀A, ReplacesCone s ρ Q W Z A →
 Projection.LimitingMovieMap A (((MovieMap.identity (LocatedLink.concatenatedWord l)).horizontalComp
       (i.horizontalComp (MovieMap.identity (LocatedLink.concatenatedWord r)))).vcomp p) := by

 obtain ⟨J, Y, G⟩ := List.pairwise_append.mp h.ordered
 obtain ⟨D, K⟩ := List.pairwise_cons.mp Y
 obtain ⟨x, X, z⟩ := exists_left_bound l s (fun _ p => G _ p _ List.mem_cons_self)
 obtain ⟨y, T, o⟩ := LocatedLink.exists_separator D
 have t0 := eventually_ordered j.ordered J z K o (show s.x ∈ Ioo x y from ⟨X, T⟩)
 obtain ⟨_, C, E, _, b⟩ := h.exists_orderedFamily
 have g : ∀ᶠ t in 𝓝 (0 : ℝ), AgreeAtTime W (surrounded l r s.cone) t := by
   rw [← cones_append, ←E, C.cones_locatedLinks.1]
   exact b.agrees_near_zero

 have t1 : ∀ᶠ c in 𝓝[>] (0 : ℝ),
     separated s.cone (LocatedLink.cones l) (LocatedLink.cones r) x y c
     ∧ ∀t ∈ Ioc 0 c, AgreeAtTime W (surrounded l r s.cone) t := by
   filter_upwards [eventually_left z,
     eventually_right (l := [s]) (x := x) (by simpa),
     eventually_left (l := [s]) (x := y) (by simpa),
     eventually_right o, eventually_Ioc (g.filter_mono nhdsWithin_le_nhds)] with c A B V D n
   rw [show LocatedLink.cones [s] = s.cone by simp [LocatedLink.cones]] at B V
   exact ⟨⟨A, fun _ i j => ⟨B _ i j, V _ i j⟩, D⟩, n⟩
 obtain ⟨d, ⟨S, G⟩, L, R, m⟩ :=
   (t1.and ((LocatedLink.identity_on_cones l J).and ((LocatedLink.identity_on_cones r K).and
           self_mem_nhdsWithin))).exists

 obtain ⟨c, A, f⟩ :=
   (w.and (Ioo_mem_nhdsGT (show 0 < d from m) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d)).exists
 let U:={z:SpaceTime | z∈Q ∧ z.1<c/2 ∧ z.2.1∈Ioo x y}
 have U0 : U∈𝓝 (GenericLink.vertex s.2) := inter_mem hq
    (inter_mem (continuousAt_fst (Iio_mem_nhds (show 0 < c/2 by linarith[f.1])))
       ((continuousAt_snd (p := GenericLink.vertex s.2)).fst (Ioo_mem_nhds X T)))

 filter_upwards [agrees_outside j U0, small_insertion_map v j f.1, t0] with ρ p0 p1 H
 refine ⟨H, ?_⟩;intro Y e

 have out (z)(i : z ∉ U) : Y.AgreeAt W z := by

    by_cases v : z ∈ Q
    · exact (e.inside z v).trans ((p0 _ i).trans (q z v).symm)
    exact e.outside z v

 have step : separated (insertScaled s ρ Z) (LocatedLink.cones l) (LocatedLink.cones r) x y c :=
    ⟨fun _ a j => S.1 _ a (j.trans f.2.le), fun z a w => by
       by_cases h : z ∈ U
       · exact h.2.2
       exact S.2.1 _ ((p0 _ h).1.mp a) (w.trans f.2.le),
       fun _ a j => S.2.2 _ a (j.trans f.2.le)⟩
 refine limitingMap_substitution step (X.trans T) j.zeroOffSupport
   (fun a i => L a c i.1 i.2 f.2.le)
   (fun a i => R a c i.1 i.2 f.2.le)
   f.1 A p1 ?_ ?_
 · intro a e0 t g0
   filter_upwards [Ioo_mem_nhds (e0.1.trans_le g0.1) (g0.2.trans_lt f.2)] with u u0 z
   by_cases h : (u, z) ∈ U
   · have b : (LocatedLink.cones l).AgreeAt 0 (u, z) :=
       (LocatedLink.zeroOffSupport_cones _).copy fun y =>
         asymm (S.1 _ y u0.2.le) h.2.2.1
     have j : (LocatedLink.cones r).AgreeAt 0 (u, z) :=
       (LocatedLink.zeroOffSupport_cones _).copy fun y =>
         asymm (S.2.2 _ y u0.2.le) h.2.2.2
     change (LocatedLink.cones l + (insertScaled s ρ Z + LocatedLink.cones r)).AgreeAt Y (u, z)
     simpa using b.add ((e.inside _ h.1).symm.add j)
   exact (FramedSurface.AgreeAt.add (FramedSurface.AgreeAt.refl (LocatedLink.cones l) (u, z))
     ((p0 _ h).add (FramedSurface.AgreeAt.refl (LocatedLink.cones r) (u, z)))).trans
        ((FramedSurface.AgreeAt.symm (G u ⟨u0.1, u0.2.le⟩ z)).trans (out _ h).symm)
 intro b k d
 filter_upwards [Ioi_mem_nhds (show c/2 < k by linarith [f.1, d.1])] with t r z
 exact (out (t, z) (fun h => asymm h.2.1 r)).symm

end ConeInsertion

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace CrossingDiagram.Realization
variable {D : CrossingDiagram} {E F : D.Realization} {l r c : ℝ} {d : TransversePlane}
  {A : OrientedBoundary}

def shared (E:D.Realization) (l r:ℝ) : Set Space:={w∈D.support|(E.toCurve w).1∈Ioo l r}

structure HorizontalTranslate (E F : D.Realization) (l r c : ℝ) (d : TransversePlane) : Prop where
 domain : E.shared l r = F.shared (l+c) (r+c)
 maps (w)(m : w ∈ E.shared l r) : F.toCurve w = ((E.toCurve w).1+c, (E.toCurve w).2+d)
 sign (w)(m : w ∈ E.shared l r) : E.curve.direction (E.toCurve w) = F.curve.direction (F.toCurve w)

namespace HorizontalTranslate
variable (v : HorizontalTranslate E F l r c d) {x : ℝ}
include v
lemma flip : HorizontalTranslate F E (l+c) (r+c) (-c) (-d) := by
 refine ⟨by simpa using v.domain.symm, ?_, ?_⟩
 · intro w m; rw [←v.domain] at m
   rw [v.maps _ m]
   simp
 intro w m; exact (v.sign _ (v.domain.ge m)).symm

lemma sorted {p} (a : x ∈ Ioo l r) (s : OrderedFiber E.curve x A p) :
 OrderedFiber F.curve (x+c) A (fun i => p i+d) ∧ ∀i, F.fromCurve (x+c, p i+d) =
   E.fromCurve (x, p i) := by
 have t {u : TransversePlane}(b : (x, u) ∈ E.curve.support) : E.fromCurve (x, u) ∈ E.shared l r :=
   ⟨E.mapsTo_support b, (E.invOn.2 b).symm ▸ a⟩

 have h {u}(b : (x, u) ∈ E.curve.support) :
    F.toCurve (E.fromCurve (x,u))=(x+c,u+d):=by rw [v.maps _ (t b),E.invOn.2 b]
 refine ⟨⟨?_, fun i j e => by dsimp; exact add_lt_add_left (s.strictMono_y e) d.1, ?_⟩, ?_⟩
 · refine le_antisymm ?_ ?_
   · intro y g
     let w := (x+c, y)
     let q:(x+c)∈ Ioo (l+c) (r+c):=by simpa using a
     have b : F.fromCurve w ∈ F.shared (l+c) (r+c) := ⟨F.mapsTo_support g, (F.invOn.2 g).symm ▸ q⟩
     have u := v.maps _ (v.domain.ge b)
     rw[F.invOn.2 g] at u
     let m := (E.toCurve (F.fromCurve w)).2
     have i : E.toCurve (F.fromCurve w) = (x, m) :=
       Prod.ext (add_right_cancel (congrArg Prod.fst u.symm)) rfl
     have d' : m ∈ E.curve.fiber x := (by change (x, m) ∈ E.curve.support; rw[←i]; exact E.mapsTo_curve b.1)
     obtain ⟨k, k'⟩ := s.range_eq_fiber ▸ d'
     exact ⟨k, by simpa only [k'] using congrArg Prod.snd u.symm⟩
   rintro _ ⟨i, rfl⟩
   change (x+c, p i+d) ∈ F.curve.support
   rw[←h (s.mem i)];exact F.mapsTo_curve (t (s.mem _)).1
 · intro i
   rw[←h (s.mem i), ←v.sign _ (t (s.mem i)), E.invOn.2 (s.mem i), s.directions]
 intro i; rw[←h (s.mem i), F.invOn.1 (t (s.mem i)).1]

lemma regular_iff (a : x ∈ Ioo l r) : RegularFiber E.curve x ↔ RegularFiber F.curve (x+c) := by
 constructor
 · rintro ⟨b, _, e⟩;exact ⟨b, _, (v.sorted a e).1⟩
 rintro ⟨b, _, e⟩
 have u := v.flip.sorted (show x+c ∈ Ioo (l+c) (r+c) by simpa using a) e
 exact ⟨_, _, by simpa using u.1⟩

lemma ResolutionAt (g : (F.strip (l+c) (r+c)).strict) (a : x ∈ Ioo l r)
    (b : Projection.Resolution) :
   E.ResolutionAt b x = F.ResolutionAt b (x+c) := by
 unfold Realization.ResolutionAt
 have z(j : PointPair)(m : j ∈ D.crossings) : (E.toCurve j.1).1 = x ↔ (F.toCurve j.1).1 = x+c := by
   constructor
   · intro p; rw [v.maps _ ⟨(E.crossing_iff.mp m).1, p.symm ▸ a⟩, p]
   intro q
   have t : j.1 ∈ F.shared (l+c) (r+c) := ⟨(E.crossing_iff.mp m).1, by rw[q]; simpa using a⟩
   rw[v.maps _ (v.domain.ge t)] at q; exact add_right_cancel q
 split
 · rename_i h; split
   · rename_i u
     have n i (m : i ∈ D.crossings)(t : (F.toCurve i.1).1 = x+c) :
         i ∈ (F.strip (l+c) (r+c)).crossings :=
        F.mem_strip_crossings.mpr ⟨m, Ioo_subset_Icc_self (by rw[t];simpa using a)⟩

     have d := (z _ h.choose_spec.1).mp h.choose_spec.2
     exact congrArg _ (congrArg _ (g (n _ h.choose_spec.1 d) (n _ u.choose_spec.1 u.choose_spec.2)
           (d.trans u.choose_spec.2.symm)))
   rename_i k
   exact (k ⟨_, h.choose_spec.1, (z _ h.choose_spec.1).mp h.choose_spec.2⟩).elim
 split
 · rename_i h u
   exact (h ⟨_, u.choose_spec.1, (z _ u.choose_spec.1).mpr u.choose_spec.2⟩).elim
 exact rfl

lemma boundary_colors (f : StrandColoring) (A) (m : Orientations A.n) (a : x ∈ Ioo l r) :
  (∃w, OrderedFiber E.curve x A w) ∧ E.colorsAt f x A = m →
   (∃w, OrderedFiber F.curve (x+c) A w) ∧ F.colorsAt f (x+c) A = m := by
 rintro ⟨⟨w, h⟩, rfl⟩
 obtain ⟨t, b⟩ := v.sorted a h
 refine ⟨⟨_, t⟩, ?_⟩
 unfold colorsAt fiberColors
 rw[h.orderedPoint_eq, t.orderedPoint_eq]
 funext i; rw[Function.comp_apply, Function.comp_apply, b]

lemma recordsResolution {f : StrandColoring} {b : Projection.Resolution} {p : LocalState}
 (g : (F.strip (l+c) (r+c)).strict) (a : x ∈ Ioo l r) (u : E.RecordsResolution b f (x, p)) :
 F.RecordsResolution b f (x+c, p) := by
 let z := fun y : ℝ => y-c
 have t:z (x+c)=x:=by simp[z]
 have m (T) : Tendsto z (𝓝[T] (x+c)) (𝓝 x) :=
   by rw [show 𝓝 x=𝓝 (z (x+c)) from by rw[t]]
      exact (show Continuous z from continuous_id.sub continuous_const).continuousWithinAt
 refine ⟨(v.ResolutionAt g a _).symm.trans u.1, ?_, ?_⟩
 · have r : Tendsto z (𝓝[<] (x+c)) (𝓝[<] x) := tendsto_nhdsWithin_iff.mpr
    ⟨m _, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ b => (show _-c < x from sub_lt_iff_lt_add.mpr (show _ < x+c from b)))⟩

   filter_upwards [r.eventually u.2.1, (m _).eventually (isOpen_Ioo.eventually_mem a)] with y h k
   simpa [z] using v.boundary_colors _ _ _ k h
 have r : Tendsto z (𝓝[>] (x+c)) (𝓝[>] x) := tendsto_nhdsWithin_iff.mpr
    ⟨m _, eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ b => (show x < _-c from lt_sub_iff_add_lt.mpr (show x+c < _ from b)))⟩
 filter_upwards [r.eventually u.2.2, (m _).eventually (isOpen_Ioo.eventually_mem a)] with y h k
 simpa [z] using v.boundary_colors _ _ _ k h

variable {f : StrandColoring} {b : Projection.Resolution} {X : ClosedWord}

lemma encodes {i : X.State}
   (g : (F.strip (l+c) (r+c)).strict)
   (q : E.Encodes l r X i b f)
   (k : F.CompatibleColoring (l+c) (r+c) b f) :
 F.Encodes (l+c) (r+c) X i b f := by
 obtain ⟨s, h, k', m, p⟩ := q.exists_reading
 let T := fun u : ℝ×LocalState => (u.1+c, u.2)
 refine ⟨k, Subsingleton.elim .., Subsingleton.elim ..,
         s.map T,by rw[List.map_map];exact h,?_,?_,?_⟩
 · rw[List.map_map, List.pairwise_map] at *
   exact k'.imp fun n => (show _+c < _+c from add_lt_add_left n c)
 · intro y;rw[show (s.map T).map Prod.fst = (s.map Prod.fst).map (fun x => x+c)
       by rw[List.map_map,List.map_map];rfl]
   obtain ⟨x, rfl⟩ : ∃x : ℝ, y = x+c := ⟨y-c, by simp⟩
   have r':x+c∈((s.map Prod.fst).map (fun t=>t+c))↔x∈(s.map Prod.fst):=by simp
   rw [r', m, show x+c ∈ Ioo (l+c) (r+c) ↔ x ∈ Ioo l r by simp]
   by_cases u : x ∈ Ioo l r
   · rw [v.regular_iff u]
   simp [u]
 intro _ n
 obtain ⟨⟨x, z⟩, u, rfl⟩ := List.mem_map.mp n
 exact v.recordsResolution g ((m _).mp (List.mem_map.mpr ⟨_, u, rfl⟩)).1 (p _ u)

end HorizontalTranslate

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {X Y : ClosedWord}

def SwapsFactors (X Y : ClosedWord) (p : ClosedMap) : Prop :=
 ∃f u, p = MovieMap.mk (X.cat Y) (Y.cat X) 0 f u ∧
    coeff p p.source.basedComplex.baseState p.target.basedComplex.baseState = 1 ∧
    (∀i j, f j i ≠ 0 → X.firstState Y i = Y.secondState X j ∧ X.secondState Y i = Y.firstState X j)

namespace CrossingDiagram.Realization
open DiagramIsotopy
variable {D : CrossingDiagram} {E F : D.Realization} {l m r l' r' : ℝ}

lemma independent_of_strip {b f} {i : X.State}
 (a : WithinStrip E l r) (h : E.StateCorrespondence l r X)
 (g : WithinStrip E l' r') (k : E.StateCorrespondence l' r' X)
 (p : E.Encodes l r X i b f)
 : E.Encodes l' r' X i b f := by
 have c : GlobalColoring D b f :=
   ⟨p.compatibleColoring.cont.mono (fun _ z => ⟨z, a _ (E.mapsTo_curve z.1)⟩),
    fun _ e => p.compatibleColoring.uses _ (E.mem_strip_crossings.mpr ⟨e, a _ (E.mapsTo_curve (E.crossing_iff.mp e).1)⟩)⟩
 obtain ⟨s, w, n, y, z⟩ := p.exists_reading
 refine ⟨?_, Subsingleton.elim .., Subsingleton.elim .., s, w, n, ?_, z⟩
 · exact ⟨c.1.mono (fun _ b => b.1), fun _ t => c.2 _ (E.mem_strip_crossings.mp t).1⟩
 intro u; rw[y]
 by_cases t : RegularFiber E.curve u
 · simp [t]
 have d {l r : ℝ}(a : WithinStrip E l r)(h : E.StateCorrespondence l r X) : u ∈ Ioo l r := by
    obtain ⟨_, e⟩ := OrientedCurve.exists_point t
    rcases a _ e with ⟨j, p⟩
    exact ⟨lt_of_le_of_ne j (fun k => t (k ▸ ⟨_, h.readings.ends.2.1⟩)),
       lt_of_le_of_ne p (fun k => t (k.symm ▸ ⟨_, h.readings.ends.2.2⟩))⟩
 exact iff_of_true ⟨d a h, t⟩ ⟨d g k, t⟩

lemma identifiesStates_of_equiv (p : ClosedMap)
 (e : E.StateCorrespondence l m X)(v : E.StateCorrespondence m r Y)
 (s : F.StateCorrespondence l m Y)(z : F.StateCorrespondence m r X)
 (a : WithinStrip E l r)(b : WithinStrip F l r)
 (H : p.source = X.cat Y)(K : p.target = Y.cat X)
 (w : IdentifiesClosedStates E F p) :
 p.q = 0 ∧ coeff p p.source.basedComplex.baseState p.target.basedComplex.baseState = 1 ∧
 E.IdentifiesStates F l r p := by
 obtain ⟨x, y, c, d, ee, mm, vv⟩ := w
 have j : E.StateCorrespondence l r p.source := H.symm ▸ (e.append v)
 have k : F.StateCorrespondence l r p.target := K.symm ▸ s.append z
 exact ⟨mm, vv, j, k, ee.2.2.1, fun _ _ _ q _ _ o f => independent_of_strip d ee.2.1 b k
     (ee.2.2.2 mm _ _ q _ _ o (independent_of_strip a j c ee.1 f))⟩

lemma swapsFactors {c : ℝ} {d w : TransversePlane}
 (x : E.StateCorrespondence l m X)(y : E.StateCorrespondence m r Y)
 (u : F.StateCorrespondence l m Y)(v : F.StateCorrespondence m r X)
 (a : WithinStrip E l r)(b : WithinStrip F l r)
 (j : l+c = m)(z : m+c = r)
 (r₁ : E.HorizontalTranslate F l m c d)
 (r₂ : E.HorizontalTranslate F m r (-c) w)
 (p : ClosedMap)
 (H : p.source = X.cat Y)(K : p.target = Y.cat X)
 (g : IdentifiesClosedStates E F p) :
 SwapsFactors X Y p := by
 obtain ⟨e, I, A⟩ := identifiesStates_of_equiv p x y u v a b H K g
 cases p;cases H;cases K;cases e

 refine ⟨_, _, rfl, I, ?_⟩
 intro i q h
 obtain ⟨_, _, d, e⟩ := exists_globalColoring A.1 a i
 have f := A.2.2.2 rfl _ _ d _ _ h e
 have t := x.unpair y e
 have z' := u.unpair v f
 constructor
 · exact Encodes.eq F
    (by
       have k := r₁.encodes
          (by rw[j, z]; exact v.strict) t.1
          (by rw[j, z];exact z'.2.compatibleColoring)
       rw[j, z] at k;exact k)
    z'.2
 have J:m+ -c=l:=by rw[←j];simp
 have Z:r+ -c=m:=by rw[←z];simp
 exact Encodes.eq F
    (by
       have k := r₂.encodes (by rw[J, Z]; exact u.strict) t.2 (by rw[J, Z];exact z'.1.compatibleColoring)
       rw[J, Z] at k;exact k)
    z'.1

end CrossingDiagram.Realization

end

end OAI.Geometry.Skein.Projection
