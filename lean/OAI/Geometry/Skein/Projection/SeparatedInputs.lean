import OAI.Geometry.Skein.Projection.AvoidingBalls

/-!
Realize a horizontal separation of a generic link by a diagram with separated inputs.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

lemma GenericLink.regularCone(M : GenericLink) : RegularCone (M.Cone 0) := by
 refine ⟨⟨M.zeroOffSupport_cone _, fun h => lt_irrefl _ (shell h).1, ?_,
   fun _ a _ => (PullsBackAt.dilation _ a _).agrees_pullback (M.zeroOffSupport_cone _) (M.zeroOffSupport_cone _)⟩, ?_⟩
 · intro x
   by_cases m : x ∈ (M.Cone 0).support
   swap
   · rw[M.zeroOffSupport_cone _ _ m];rfl
   have e := (M.radial_pullback (shell m).1 (y := (0 : Space))).2

   have k:HasDerivAt (fun t:ℝ=>t•x) x 1:=by simpa using (hasDerivAt_id' (1:ℝ)).smul_const x

   let g := radialCoordinate 0
   have t := (Tendsto.eventually
     (show ContinuousAt (fun t : ℝ => t) 1 from continuousAt_id) (lt_mem_nhds (zero_lt_one' ℝ))).mono
         fun y k=>show g (y•x)=g x from by simp [g,radialCoordinate,smul_smul,k.ne']
   have z : fderiv ℝ g x x = 0 := ((show HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) from
      by rw[one_smul];exact ((smoothAt_radialCoordinate (shell m).1).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt 1 k
       |>.congr_of_eventuallyEq (show (fun _ => g x)=ᶠ[_] (g ∘ (fun t : ℝ => t • x)) from EventuallyEq.symm t)).unique (hasDerivAt_const ..)
   rw[e]
   unfold pullbackMovie; dsimp only
   unfold g at z
   simp[z]

 intro x d
 let i : x ∈ (M.Cone 0).support→(_) := fun h => (M.regularSlice_cone (shell h).1 (y := (0 : Space)))
 refine ⟨?_, fun h => (i h).rank _ h, fun h => (i h).implicitSurface _ h⟩
 intro m
 let b := max 1 (x.1+1)
 let t := fun z : ℝ×Space => (z.1, z.1 • z.2)
 have h :=
   ((isCompact_Icc (a := 0) (b := b)).prod M.regular.1).image (show Continuous t from by fun_prop)

 have y : x ∈ t '' (Icc 0 b ×ˢ M.curve.support)→False := by
   show x ∉ t '' (Icc 0 b ×ˢ M.curve.support)
   rintro ⟨⟨u, v⟩, ⟨⟨n, _⟩, j⟩, rfl⟩
   rcases n.eq_or_lt with rfl|n
   · exact d (by simp[t])
   apply m
   let e := M.radial_pullback (y := (0 : Space)) (x := t (u, v)) n
   exact e.1.mpr
      (show radialCoordinate 0 (t (u, v)) ∈ M.curve.support by simpa [t, radialCoordinate, n.ne'] using j)
 refine (continuousAt_snd (p := ((0 : ℝ), x))).eventually (?_ : ∀ᶠ z in 𝓝 x, z ∉ (M.Cone 0).support)
 filter_upwards [h.isClosed.isOpen_compl.eventually_mem y, continuousAt_fst.eventually
     (gt_mem_nhds (show x.1 < b from (lt_add_one _).trans_le (le_max_right ..)))] with z n u j
 obtain ⟨p, v, r, s⟩ := shell j
 exact n ⟨⟨z.1, v⟩, ⟨⟨p.le, u.le⟩, r⟩, Prod.ext rfl ((add_zero _).symm.trans s.symm)⟩

def GenericLink.parametrizedCone(M : GenericLink) : ParametrizedCone :=
  ⟨standardChart M, M.Cone 0, M.regularCone, ⟨fun _ => rfl, fun _ _ _ => rfl,
        fun _ _ => LocallyInvertible.id⟩,
    positiveAtInfinity_id, PullsBackAt.refl _⟩

namespace BallEvaluation

lemma realizedAwayFrom_of_ordered{q : Set SpaceTime} (qc : IsClosed q)
    (ray : ∀x, ∀t : ℝ, 0 < t → (t•x ∈ q ↔ x ∈ q))
    {Y : ConePresentation}{F : Projection.AmbientHomeomorph}(n : PositiveExtension F Y.chart)
    {l : List LocatedLink}{W : FramedSurface}{p : ClosedMap}(j :
        PositiveOrderedCones l Y.link W)(h : LimitingMovieMap W p)
    (a : ∀x ∈ W.support, F x ∉ q)(b : ∀g ∈ l, F (GenericLink.vertex g.2) ∉ q) :
 RealizedAwayFrom q Y p := by

 let G(x : LocatedLink) : EmbeddedBall :=
   ⟨x.1.parametrizedCone, F * translation (GenericLink.vertex x.2), n.smoothInvertible.mul
       (translation_smoothInvertible _),
    LocallyInvertible.pos_comp (f := F) (g := translation _) (n.smoothInvertible.locallyInvertible _) ((translation_smoothInvertible _).locallyInvertible _) (n.smoothInvertible.pos n.positive_det _) (MatrixPaths.post_pos _ _)⟩
 let r := l.map G
 have m :
     MatchesCharts F (r.map EmbeddedBall.coneChart) (l.map LocatedLink.translatedChart)
       Y.toConeChart (standardChart Y.link) := by
   refine ⟨?_, rfl, n.agreesAtInfinity, fun _ _ => n.smoothInvertible.locallyInvertible _⟩
   simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, r]
   exact forall₂_refl _ fun _ _ => ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw [one_smul];rfl⟩

 have u : SurfaceMap (l.map LocatedLink.translatedChart) (standardChart Y.link) W p :=
   ⟨_, _, _, j, ConeEquivalence.one .., h⟩
 apply realizedAwayFrom qc ray (m.inv.conicalSurface j.conicalSurface) _ _
   (u.transport (m.inv.coneEquivalence j.conicalSurface))
 · apply disjoint_left.mpr;exact fun x y => (F.apply_symm_apply x ▸ a _ y)
 intro g h;obtain ⟨_, i, rfl⟩ := List.mem_map.mp h
 unfold G;change F (0+_) ∉ q;rw[zero_add];exact b _ i

end BallEvaluation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

private def restrictedLink (N : GenericLink) (S : Set Space) : FramedCurve :=
  ⟨N.curve.support∩S, S.piecewise N.curve.conormal 0⟩

private lemma regular_restrictedLink(N : GenericLink) {S} (s : IsClosed S)
   (u : N.curve.support∩S ⊆ interior S) : (restrictedLink N S).ZeroOffSupport ∧
     (restrictedLink N S).regular := by

 refine ⟨?_, N.regular.1.inter_right s, ?_⟩
 · intro x m
   by_cases d : x ∈ S
   · exact (piecewise_eq_of_mem S N.curve.conormal 0 d).trans (N.zeroOffSupport _ fun y => m ⟨y, d⟩)
   exact piecewise_eq_of_notMem S _ _ d
 intro x
 by_cases i : x ∈ (restrictedLink N S).support
 · refine (N.regular.2 x).like (((continuousAt_snd (p := ((0 : ℝ), x))).eventually
         (mem_interior_iff_mem_nhds.mp (u i))).mono fun _ v => ?_)
   exact ⟨(and_iff_left v).symm, fun _ => (piecewise_eq_of_mem S N.curve.conormal 0 v).symm⟩
 exact ⟨fun _ => (continuousAt_snd (p := ((0 : ℝ), x))).eventually
           ((N.regular.1.isClosed.inter s).isOpen_compl.eventually_mem i),
     fun m => (i m).elim, fun m => (i m).elim⟩

lemma exists_horizontalSplit(N : GenericLink) (m : ∀x ∈ N.curve.support, x.1 ≠ 0) :
    ∃L M : GenericLink, HorizontalSplit 0 L.curve M.curve N.curve := by
 let u:={v:Space|v.1≤0}
 let v:={v:Space|0≤v.1}

 have i : HorizontalSplit 0 (restrictedLink N u) (restrictedLink N v) N.curve :=
   ⟨m, fun x h => lt_of_le_of_ne h.2 (m _ h.1), fun x h => lt_of_le_of_ne h.2 (m _ h.1).symm,
     fun x w => ⟨Set.ext fun _ => and_iff_left w, fun z _ => piecewise_eq_of_mem u _ _ (i := (x, z)) w⟩,
     fun x w => ⟨Set.ext fun _ => and_iff_left w, fun z _ => piecewise_eq_of_mem v _ _ (i := (x, z)) w⟩⟩
 obtain ⟨a, b⟩ := regular_restrictedLink N (S := u) (isClosed_le continuous_fst continuous_const)
    (fun x h => mem_interior_iff_mem_nhds.mpr (continuousAt_fst.eventually (eventually_le_nhds (i.left_lt _ h))))
 obtain ⟨c, d⟩ := regular_restrictedLink N (S := v) (isClosed_le continuous_const continuous_fst)
   (fun x h => mem_interior_iff_mem_nhds.mpr (continuousAt_fst.eventually (eventually_ge_nhds (i.right_gt _ h))))
 exact ⟨⟨_, a, b, (i.generic_parts N.generic).1⟩, ⟨_, c, d, (i.generic_parts N.generic).2⟩, i⟩

lemma add_cones {L M N : GenericLink} (s : HorizontalSplit 0 L.curve M.curve N.curve) :
    L.Cone 0 + M.Cone 0 = N.Cone 0 := by
 apply FramedSurface.eq_of_agreeAt;intro x
 by_cases p : 0 < x.1
 swap
 · exact ((FramedSurface.AgreeAt.new ((L.zeroOffSupport_cone _).copy
       (fun h => p (GenericLink.shell h).1)) ((M.zeroOffSupport_cone _).copy (fun h => p (GenericLink.shell h).1))).trans
       ((N.zeroOffSupport_cone _).copy (fun h => p (GenericLink.shell h).1)).symm)

 let z := GenericLink.radialCoordinate 0 x
 have e(M : GenericLink) : x ∈ (M.Cone 0).support ↔ z ∈ M.curve.support := (M.radial_pullback p).1
 by_cases b : z ∈ N.curve.support
 swap
 · have j : x ∉ (N.Cone 0).support := mt (e _).mp b
   exact ((FramedSurface.AgreeAt.new ((L.zeroOffSupport_cone _).copy
           (mt (e _).mp fun h => b (s.support_left_subset h)))
      ((M.zeroOffSupport_cone _).copy (mt (e _).mp fun h => b (s.support_right_subset h)))).trans
        ((N.zeroOffSupport_cone _).copy j).symm)
 have f(X : GenericLink)(d : X.curve.AgreeOnFiber N.curve z.1) :
     (X.Cone 0).AgreeAt (N.Cone 0) x := by
    have a : z.2 ∈ N.curve.fiber z.1 := b
    have t:(z∈X.curve.support ↔ z∈N.curve.support):=iff_of_eq <|congrArg (z.2 ∈ ·) d.sees
    refine ⟨(e _).trans <| t.trans (e _).symm,?_⟩
    rw [(X.radial_pullback p).2, (N.radial_pullback p).2]
    exact congrArg (fun i => i ∘L fderiv ℝ (GenericLink.radialCoordinate 0) x)
      (d.fr _ (d.sees.symm ▸ a))

 cases le_total z.1 0 with
 | inl j=>
     exact FramedSurface.AgreeAt.new (f _ (s.left_eq _ j)) ((M.zeroOffSupport_cone _).copy
         (fun i => j.not_gt (s.right_gt _ ((e _).mp i))))
 | inr j=>
     rw [add_comm]
     exact FramedSurface.AgreeAt.new (f _ (s.right_eq _ j)) ((L.zeroOffSupport_cone _).copy
         (fun i => j.not_gt (s.left_lt _ ((e _).mp i))))

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace TranslatedVertex

def cutoff (t : ℝ) := Real.smoothTransition (2-t)

@[fun_prop] lemma smooth_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma cutoff_eq_one{t} (p : t ≤ 1) : TranslatedVertex.cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cutoff_eq_zero{t} (p : 2 ≤ t) : TranslatedVertex.cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

def vertexShift(y : Space) :=
  spatialDilation (fun _ => 1) (fun t => -(TranslatedVertex.cutoff t • y))

lemma vertexShift_apply(y x) : vertexShift y x = (x.1, x.2 - TranslatedVertex.cutoff x.1•y) := by
  simp [vertexShift, spatialDilation, dilation, sub_eq_add_neg]

lemma smoothInvertible_shift(y) : SmoothInvertible (vertexShift y) := by
 have e(z): ContDiff ℝ ∞ (vertexShift z):=by rw [show vertexShift z=_ from funext (vertexShift_apply z)];fun_prop (disch:=exact bcd)
 have x(v w):vertexShift v (vertexShift (-v) w)=w:=by simp[vertexShift_apply]

 have l(z):LeftInverse (vertexShift (-z)) (vertexShift z):=fun w=> by simpa using x (-z) w
 refine ⟨e _, ⟨(l _).injective, fun w => ⟨_, x _ _⟩⟩, ?_⟩
 intro a v
 have h := fderiv_comp (vertexShift y a) ((e y).differentiable (by simp) _)
     ((e (-y)).differentiable (by simp) _)
 rw[show vertexShift y ∘ vertexShift (-y) = id from funext (x _), fderiv_id, l] at h
 exact ⟨_, DFunLike.congr_fun h.symm v⟩

def shiftedCone(N : GenericLink) (y : Space) : FramedSurface := (N.Cone 0).pullback (vertexShift y)

lemma zeroOffSupport(N y) : (shiftedCone N y).ZeroOffSupport := (N.zeroOffSupport_cone _).etch _

variable {N : GenericLink} {y : Space}

lemma identity_map(N y) (t u : ℝ) (i : 0 < t) (k : t < u) :
 ClosedMovieMap (shiftedCone N y) t u (MovieMap.identity (closedWord N.curve)) :=
  let p := LocatedLink.identity_on_cone (N, 0) _ _ i k
  p.isotopy_invariant (PathCondition.adjust p.admissible (fun _ _ => zero_lt_one)
    (fun _ _ => Eventually.of_forall fun _ => contDiffAt_const)
    (fun _ _ => Eventually.of_forall fun _ =>
       (TranslatedVertex.smooth_cutoff.contDiffAt.smul (contDiffAt_const (c := y))).neg)).symm

lemma mem_cone {x} (m : x ∈ (shiftedCone N y).support) :
  0 < x.1 ∧ ∃v ∈ N.curve.support, x.2 = x.1•v+TranslatedVertex.cutoff x.1•y := by
  change vertexShift y x ∈ (N.Cone 0).support at m;rw [vertexShift_apply] at m
  obtain ⟨p, v, n, e⟩ := GenericLink.shell m
  rw[add_zero] at e
  exact ⟨p, v, n, sub_eq_iff_eq_add.mp e⟩

lemma agreeAtInfinity(N y) :
    ∀ᶠ x in cocompact SpaceTime, (shiftedCone N y).AgreeAt (N.Cone 0) x := by
 obtain ⟨K, h, r⟩ := N.compact_bound_cone 0 2
 filter_upwards [h.compl_mem_cocompact, (smoothInvertible_shift y).homeomorph.map_cocompact.le
     h.compl_mem_cocompact] with x d f
 by_cases a : x.1 ≤ 2
 · exact ((zeroOffSupport N y).copy (fun i => f (r _ i (by exact a)))).trans
     ((N.zeroOffSupport_cone _).copy (fun i => d (r x i a))).symm

 unfold shiftedCone

 nth_rw 2 [←FramedSurface.pullback_id (N.Cone 0)]
 apply (FramedSurface.AgreeAt.refl ..).etch
 filter_upwards [continuousAt_fst.eventually (eventually_ge_nhds <| lt_of_not_ge a)] with z i
 rw[vertexShift_apply, cutoff_eq_zero i];simp

lemma agreesNearVertex(N y) :
    ∀ᶠ x in 𝓝 (GenericLink.vertex y), (shiftedCone N y).AgreeAt (N.Cone y) x := by
   have q : vertexShift y=ᶠ[𝓝 (GenericLink.vertex y)] GenericLink.zoom y 0 1 := by
      filter_upwards [continuousAt_fst.eventually (eventually_le_nhds zero_lt_one :
        ∀ᶠ t : ℝ in 𝓝 (GenericLink.vertex y).1, t ≤ 1)] with x i
      rw[vertexShift_apply, cutoff_eq_one i];ext <;> simp[GenericLink.zoom, GenericLink.vertex]
   exact q.eventually_nhds.mono fun x h =>
      ((FramedSurface.AgreeAt.refl ..).etch h).trans (N.scale zero_lt_one _ _ _)

lemma regularAt(N y) (x) (i : x ≠ GenericLink.vertex y) :
 FramedLocus.RegularAt (fun _ : ℝ => framedLocus (shiftedCone N y)) 0 x := by
 have u : vertexShift y x ≠ 0 := fun m => i ((smoothInvertible_shift y).bijective.1
      (by rw[m,vertexShift_apply];simp [GenericLink.vertex,cutoff_eq_one];rfl))
 exact FramedLocus.RegularAt.pullback (r := fun _ => 0) (l := fun _ => vertexShift y)
      (Eventually.of_forall fun _ => contDiffAt_const)
      (Eventually.of_forall fun _ => (smoothInvertible_shift y).smooth.contDiffAt.comp _ contDiffAt_snd)
      (N.regularCone.reg _ u) ((smoothInvertible_shift y).surjective_fderiv _)

open Lee.BasedTangle

lemma slice {L M N : GenericLink} {z : Space} (e : y.1 < 0) (d : 0 < z.1)
    (g : HorizontalSplit 0 L.curve M.curve N.curve) :
  let W := shiftedCone L y+shiftedCone M z
  let l : List LocatedLink := [(L, y), (M, z)]
  PositiveOrderedCones l N W ∧ LimitingMovieMap W (MovieMap.identity
      (LocatedLink.concatenatedWord l)) ∧
  (∀x ∈ W.support, x.2.1 ≠ 0) := by
  let A := shiftedCone L y
  let B := shiftedCone M z
  let W := A+B
  have h(x : SpaceTime)(m : x ∈ A.support) : x.2.1 < 0 := by
    obtain ⟨p, u, s, n⟩ := mem_cone m
    rw[n]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p (g.left_lt u s))
       (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) e.le)
  have j(x : SpaceTime)(m : x ∈ B.support) : 0 < x.2.1 := by
    obtain ⟨p, u, s, n⟩ := mem_cone m
    rw[n]
    exact add_pos_of_pos_of_nonneg (mul_pos p (g.right_gt u s))
       (mul_nonneg (Real.smoothTransition.nonneg _) d.le)

  refine ⟨⟨⟨?_, (zeroOffSupport _ _).add (zeroOffSupport _ _), fun x t => ?_, ?_, ?_
    ⟩, fun x h => h.elim (fun m => (mem_cone m).1) (fun m => (mem_cone m).1)⟩,
     ?_, fun x a => a.elim (fun m => (h x m).ne) (fun m => (j x m).ne')⟩
  · simp [LocatedLink.before, LocatedLink.x, e.trans d]
  · let u := regularAt L y x (t (L, y) (by simp))
    let v := regularAt M z x (t (M, z) (by simp))
    by_cases w : x.2.1 ≤ 0
    · exact u.like ((v.away (fun p => w.not_gt (j x p))).mono fun b i =>
        (FramedSurface.AgreeAt.symm <| FramedSurface.AgreeAt.new (FramedSurface.AgreeAt.refl ..) ((zeroOffSupport _ _).copy i)).like)
    nth_rw 1 [add_comm]
    exact v.like ((u.away (fun p => w (h x p).le)).mono fun b i =>
        (FramedSurface.AgreeAt.symm <| FramedSurface.AgreeAt.new (FramedSurface.AgreeAt.refl ..) ((zeroOffSupport _ _).copy i)).like)

  · intro k m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl|rfl
    · filter_upwards [agreesNearVertex L y,
         continuousAt_snd.fst.eventually (gt_mem_nhds e)] with x b c
      exact b.new <| (zeroOffSupport _ _).copy fun p=> (j x p).not_gt c

    filter_upwards [agreesNearVertex M z,
         continuousAt_snd.fst.eventually (lt_mem_nhds d)] with x a c
    rw [add_comm]
    exact a.new <| (zeroOffSupport _ _).copy fun p=> (h x p).not_gt c
  · rw[←add_cones g];exact ((agreeAtInfinity L y).and (agreeAtInfinity M z)).mono fun _ p => p.1.add p.2
  exact (show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).mono fun a
    k => (eventually_gt_atTop a).mono fun b c => by
    have m := ClosedMovieMap.row (m := 0)
        (zeroOffSupport _ _) (zeroOffSupport _ _) (identity_map L y a b k c) (identity_map M z a b k c)
        (fun _ g => h _ g.2) (fun _ g => j _ g.2)
    rw [MovieMap.horizontal_identity] at m
    simpa [LocatedLink.concatenatedWord, concatenatedWord, emptyWord] using! m

end TranslatedVertex

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace BallEvaluation
open MovieEvaluation
open Lee Lee.Khovanov Lee.Khovanov.ClosedTangles
open InputBall

namespace EvaluationData
open RadialCoordinates

lemma exists_avoiding_draw {f : AmbientSpace →L[ℝ] ℝ} {K : FramedLink} (n : f ≠ 0)
   (j : Disjoint K.sheet.support ((f ∘ Subtype.val) ⁻¹' {0})) :
   ∃n, ∃b : Fin n→FramedLink, ∃D : BallDiagram b K,
    Disjoint (f ⁻¹' {0}) (D.surface.support ∪ D.ballUnion) ∧ HasSplitEvaluation D := by
 let q := f ∘L euclideanEquiv.toContinuousLinearMap
 have m : q ≠ 0 := fun y => n (ContinuousLinearMap.ext fun x => by
    obtain ⟨_, rfl⟩ := euclideanEquiv.surjective x
    exact DFunLike.congr_fun y _)

 have a(x : SpaceTime)(p : x ∈ (coordinateSurface K.cone).support) : q x ≠ 0 := by
     change euclideanEquiv x ∈ K.cone.support at p
     intro l;change f (euclideanEquiv x) = 0 at l
     obtain ⟨t, z, u⟩ : ∃t, ∃z : ThreeSphere, euclideanEquiv x = radial (t, z) :=
       ⟨_, _, (radial.apply_symm_apply
        (show euclideanEquiv x ≠ 0 from fun b => K.zero_not_mem_cone (b ▸ p))).symm⟩
     rw[u, K.cone_radial] at p
     apply disjoint_left.mp j p
     rw[u, radial_apply, map_smul, smul_eq_mul] at l
     exact (mul_eq_zero.mp l).resolve_left (Real.exp_pos t).ne'
 obtain ⟨F, H, N, d, u, w, y⟩ := (regularCone K).exists_cone_presentation q fun _ => a
 let Y : ConePresentation :=
   ⟨⟨⟨N, H, d.locallyInvertible⟩, _, regularCone _, d, u.positiveAtInfinity, w⟩, _, rfl⟩

 have e : ∀x ∈ N.curve.support, x.1 ≠ 0 := by
    intro x r l
    have i : (1, x) ∈ (N.Cone 0).support := (N.radial_pullback (x := (1, x)) zero_lt_one).1.mpr

       (show GenericLink.radialCoordinate 0 (1, x) ∈ N.curve.support by simpa[GenericLink.radialCoordinate] using r)
    exact a _ ((w _).mem.mpr i) ((u.deflate d q (y m) (1, x)).mpr l)

 obtain ⟨_, _, g⟩ := exists_horizontalSplit N e
 obtain ⟨o, c, h⟩ := TranslatedVertex.slice (y := (-1, 0)) (z := (1, 0))
    (show (-1 : ℝ) < 0 by norm_num) zero_lt_one g

 let I := q ⁻¹' {0}
 obtain ⟨s, b, l, D, r⟩ :=
   realizedAwayFrom_of_ordered (q := I) (isClosed_singleton.preimage q.continuous)
    (fun x t u => show q (t•x) = (0 : ℝ) ↔ q x = 0 by simp [u.ne']) (Y := Y) u o c
      (fun _ i => mt (y m _).mp (h _ i))
      (by
         intro v k
         apply mt (y m _).mp
         simp at k;rcases k with rfl|rfl<;>simp [GenericLink.vertex])
 refine ⟨_, l, D, ?_, Y, rfl, _, r.links, r.apertures, _, r.representsMap, ?_⟩
 · apply disjoint_left.mpr
   intro x i j
   obtain ⟨_, rfl⟩ := euclideanEquiv.surjective x
   exact disjoint_left.mp r.misses j i
 exact HasRightInverse.id _

theorem splits (k : EvaluationData) : SplitImagesSpan k.evaluation := by
 intro f K n j
 obtain ⟨_, l, D, x, y⟩ := exists_avoiding_draw n j
 exact ⟨_, l, D, Disjoint.mono_left inter_subset_right x, k.evaluation_splits y⟩

end EvaluationData

end BallEvaluation

end

end OAI.Geometry.Skein.Projection
