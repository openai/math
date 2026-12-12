import OAI.Geometry.Skein.Projection.EvaluationLaws

/-!
Shrink the input balls to keep a diagram disjoint from a prescribed locus.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open Skein Function
open scoped _root_.Manifold

namespace RadialDilation

structure Steps (f : AmbientHomeomorph) : Prop where
 good : SmoothInvertible.CompactlySupported f
 alpha : ∃q : SpaceTime→ℝ, ContDiff ℝ ∞ q ∧ ∀x, 0 < q x ∧ f x = q x • x

lemma Steps.trans {f g} (i : Steps f) (j : Steps g) : Steps (f*g) := by
 obtain ⟨x, y, h⟩ := i.alpha; obtain ⟨u, n, w⟩ := j.alpha
 refine ⟨⟨i.good.toSmoothInvertible.mul j.good.toSmoothInvertible, ?_⟩,
    fun w => x (g w)*u w, (y.comp j.good.smooth).mul n, fun v => ⟨mul_pos (h _).1 (w _).1,
     (show f _=_ by rw [mul_smul,← (w _).2]; exact (h _).2)⟩⟩
 filter_upwards [i.good.large.eventually, j.good.large.eventually] with v a b
 exact (congrArg f b).trans a

theorem compress {S : Set SpaceTime} (m : IsCompact S) :
    ∃f, Steps f ∧ ∀x ∈ S, euclideanRadius (f x) < 1 := by
 obtain ⟨r, s⟩ := (m.image euclideanRadius.continuous).bddAbove
 let a := max (1 : ℝ) r
 have e : 0 < a := zero_lt_one.trans_le (le_max_left ..)
 let b := a+1
 let κ := euclideanRadius.closedBall b
 obtain ⟨g, u, v, j⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, SpaceTime) (n:=⊤)
   (isClosed_le euclideanRadius.continuous (g := fun _ => a) continuous_const) (t := κ)
   (fun x y => mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt euclideanRadius.continuous continuous_const).mem_nhds
          ((show euclideanRadius x≤a from y).trans_lt (show a<b by unfold b; linarith)))
       (fun z t => (show euclideanRadius z < b from t).le)))
 have d : ContDiff ℝ ∞ g := g.contMDiff.contDiff
 let F := fun z : ℝ×SpaceTime => -(z.1*g z.2) • z.2
 obtain ⟨t, l, p, h⟩ := (Eventually.exists (Eventually.and
    ((SmoothInvertible.supported (F := F) (q := 0) (by unfold F; fun_prop) (by intro; simp[F])
       (euclideanRadius.compact_closedBall b)
       (fun t x y=> by simp[F,v x y])).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0)))
    (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)))))

 change 0 < t at p;change t < 1 at h
 let f := l.homeomorph
 have h0 : 0 < 1-t := sub_pos.mpr h
 have M(x) : f x = (1-t*g x) • x := by
    rw[sub_eq_add_neg, add_smul, one_smul]; rfl
 have C : Steps f :=
   ⟨⟨l, Eventually.mono (p := fun x => x ∉ κ)
         ((euclideanRadius.compact_closedBall b).compl_mem_cocompact)
     (fun x y=>by rw[M,v x y];simp)⟩,fun x=>1-t*g x, by fun_prop,
    fun x => ⟨sub_pos.mpr ((mul_le_of_le_one_right p.le (j x).2).trans_lt h), M x⟩⟩

 have W(x)(i : euclideanRadius x ≤ a) : euclideanRadius (f x) = (1-t)*euclideanRadius x := by
    rw [M, (u.filter_mono (nhds_le_nhdsSet (show x∈{b|euclideanRadius b≤a} from i))).self_of_nhds,mul_one, euclideanRadius.smul_of_nonneg h0.le]
 have E:1-t<1:=by linarith
 have i(n : ℕ) :
     Steps (f^n) ∧ ∀x, euclideanRadius x ≤ a→euclideanRadius ((f^n) x) ≤ (1-t)^n * a := by
   induction n with
   | zero=>
      rw[pow_zero, pow_zero, one_mul]
      exact ⟨⟨⟨SmoothInvertible.id, EventuallyEq.rfl⟩, _, contDiff_const (c := 1),
            fun _ => ⟨one_pos, (one_smul ..).symm⟩⟩, fun _ => id⟩
   | succ n ih=>
      rw [pow_succ', pow_succ']
      refine ⟨C.trans ih.1, ?_⟩
      intro x m
      have y := ih.2 x m
      change euclideanRadius (f ((f^n) x)) ≤ _
      rw[W _ (y.trans (mul_le_of_le_one_left e.le (pow_le_one₀ h0.le E.le))), mul_assoc]
      exact mul_le_mul_of_nonneg_left y h0.le

 obtain ⟨n, v⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr e) E
 exact ⟨_, (i n).1, fun x u => ((i n).2 x ((s (mem_image_of_mem _ u)).trans
         (le_max_right ..))).trans_lt
   ((lt_div_iff₀ e).mp v)⟩

end RadialDilation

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

lemma exists_complement_map (F : AmbientSpace →L[ℝ] Euclidean 2) (h : Surjective F) :
    ∃g : AmbientSpace →L[ℝ] Euclidean 2,
   (g.prod F).IsInvertible := by
 let U := LinearMap.ker F.toLinearMap
 have hf : Module.finrank ℝ ↥U = Module.finrank ℝ (Euclidean 2) := by
   have s := F.toLinearMap.finrank_range_add_finrank_ker
   rw [LinearMap.range_eq_top.mpr h, finrank_top] at s
   symm; exact add_left_cancel (a := Module.finrank ℝ (Euclidean 2)) (by rw [s]; simp [AmbientSpace, Euclidean])
 let g : ↥U ≃L[ℝ] Euclidean 2 := ContinuousLinearEquiv.ofFinrankEq hf
 let e := g.toContinuousLinearMap.comp U.orthogonalProjectionOnto
 refine ⟨e, (LinearMap.linearEquivOfInjective ((e.prod F).toLinearMap) ?_
       ?_).toContinuousLinearEquiv, rfl⟩
 · rw [injective_iff_map_eq_zero]
   intro x y
   change (e x, F x) = (0, 0) at y
   let z:↥U := ⟨x, (Prod.mk.inj y).2⟩
   have q : U.orthogonalProjectionOnto x = 0 :=
     g.injective ((Prod.mk.inj y).1.trans (map_zero _).symm)
   exact congrArg Subtype.val ((U.orthogonalProjectionOnto_mem_subspace_eq_self z).symm.trans q)
 simp [Module.finrank_prod, AmbientSpace, Euclidean]

lemma exists_sheet(W : FramedSurface) (d : W.ZeroOffSupport)
   (e : ∀x ∈ W.support, FramedLocus.RegularAt (fun _ : ℝ => framedLocus W) 0 x) :
   ∃S : FramedSheet, coordinateSurface S = W := by
 let Y := euclideanEquiv.symm ⁻¹' W.support
 let F :=
   fun x : AmbientSpace => planeEquiv.toContinuousLinearMap ∘L W.conormal
     (euclideanEquiv.symm x) ∘L euclideanEquiv.symm.toContinuousLinearMap
 refine ⟨⟨Y, F, ?_, ?_⟩, ?_⟩
 · intro x n
   simp [F, d _ n]

 · intro x p
   obtain ⟨g, t, u, l⟩ := (e _ p).form p
   let R := fun x : AmbientSpace => planeEquiv (g (0, euclideanEquiv.symm x))

   obtain ⟨G, s⟩ := exists_complement_map (F x)
      (planeEquiv.surjective.comp (((e _ p).rank p).comp euclideanEquiv.symm.surjective))

   have c : SmoothNear R x :=
     ( (continuousAt_const.prodMk euclideanEquiv.symm.continuous.continuousAt).eventually t).mono
     fun y a => planeEquiv.contDiff.contDiffAt.comp _
        (a.comp (f := fun z : AmbientSpace => (0, euclideanEquiv.symm z)) y (contDiffAt_const.prodMk euclideanEquiv.symm.contDiff.contDiffAt))
   have m : ∀ᶠ y in 𝓝 x, (R y = 0 ↔ y ∈ Y) ∧ (y ∈ Y→HasFDerivAt R (F y) y) := by
      filter_upwards [(continuousAt_const.prodMk
            euclideanEquiv.symm.continuous.continuousAt).eventually
         (t.and (u.and l))] with y h
      refine ⟨(map_eq_zero_iff _ planeEquiv.injective).trans h.2.1.symm, fun b => ?_⟩
      unfold F

      have n :=
        ((h.1.comp (euclideanEquiv.symm y) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
            (by simp)).hasFDerivAt
      change HasFDerivAt (fun w => g (0, w)) (fiberDeriv g (0, euclideanEquiv.symm y))
        (euclideanEquiv.symm y) at n
      rw[h.2.2 b] at n
      exact planeEquiv.hasFDerivAt.comp _ (n.comp _ euclideanEquiv.symm.hasFDerivAt)

   let q :=
     Manifold.isLocalDiffeomorphAt_of_invertible_fderiv (f := fun y : AmbientSpace => (G y, R y))
       (x := x)
     (c.mono fun y i => G.contDiff.contDiffAt.prodMk i)
     (by rw [(G.hasFDerivAt.prodMk (m.self_of_nhds.2 p)).fderiv];exact s)

   obtain ⟨φ, v, b, h⟩ := Manifold.IsLocalDiffeomorphAt.exists_source_subset q m
   refine ⟨φ, v, fun y i => ?_⟩
   refine ⟨?_, fun j => ?_⟩
   · rw [←b i]
     exact (h i).1
   have a : (φ : AmbientSpace→SliceModel 2)=ᶠ[𝓝 y] fun x => (G x, R x) :=
      (φ.open_source.eventually_mem i).mono fun _ z => (b z).symm
   rw [←(chart φ i).2.fderiv, a.fderiv_eq,
       (G.hasFDerivAt.prodMk ((h i).2 j)).fderiv];rfl

 apply FramedSurface.eq_of_agreeAt;intro x
 refine ⟨?_, ?_⟩
 · change _ ∈ euclideanEquiv ⁻¹' (euclideanEquiv.symm ⁻¹' W.support) ↔ _
   simp
 apply ContinuousLinearMap.ext; intro; simp [coordinateSurface, F]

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

namespace BallEvaluation
open RadialCoordinates SeparatingCut.Straightening DiskReading

lemma radial_tangent(y : ThreeSphere) :
 radial.tangent (0, y) (1, 0) = (y : AmbientSpace) := by

 have g := mfderiv_prodMk
    (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := (0 : ℝ)))
    (mdifferentiableAt_const (I' := 𝓡 3) (c := y))
 rw [←modelWithCornersSelf_prod, mfderiv_id, mfderiv_const] at g
 let f := fun t : ℝ => (id t, y)
 have u : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CylinderModel) f 0 := by
   change MDifferentiableAt _ 𝓘(ℝ, ℝ×Euclidean 3) _ _
   rw [modelWithCornersSelf_prod]
   exact mdifferentiableAt_id.prodMk mdifferentiableAt_const

 have i := mfderiv_comp 0 (radial.mdifferentiableAt (x := f 0) (by simp) trivial) u
 erw [show radial ∘ f = fun t => Real.exp t • (y : AmbientSpace) from rfl,
    mfderiv_eq_fderiv, g] at i
 suffices s :
     fderiv ℝ (fun t => Real.exp t • (y : AmbientSpace)) (0 : ℝ) 1 =
       (y : AmbientSpace) from (DFunLike.congr_fun i.symm (1 : ℝ)).trans s
 rw[fderiv_eq_smul_deriv, ((Real.hasDerivAt_exp 0).smul_const _).deriv];simp

variable {S : FramedSheet}

lemma frame_smul {k : ℝ} (m : 0 < k) (h : HomogeneousSurface (coordinateSurface S))
    (x v : AmbientSpace) :
 S.frame (k•x) (k•v) = S.frame x v := by
 have z := h.conormal_smul m (euclideanEquiv.symm x) (euclideanEquiv.symm v)
 simp only [coordinateSurface, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
     map_smul, euclideanEquiv.apply_symm_apply] at z
 apply planeEquiv.symm.injective; simpa only [map_smul]

theorem exists_rim_cone (h : RegularCone (coordinateSurface S)) : ∃K : FramedLink, K.cone = S := by
 let p := S.pushforward radial.symm
 have v(y : ThreeSphere) : p.frame (0, y) ((1, 0) : CylinderModel) = 0 := by

    rw [show p.frame (0, y) = S.frame (radial (0, y)) ∘L radial.tangent (0, y) from S.pushforward_frame radial.symm trivial, ContinuousLinearMap.comp_apply, radial_tangent, radial_apply]; simp only[Real.exp_zero, one_smul]
    have a := h.radial_tangent (euclideanEquiv.symm y)
    apply planeEquiv.symm.injective
    simp only [coordinateSurface, euclideanEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe] at a
    rw[map_zero]; exact a
 have g : SeparatingCut.Straightening.RegularSlice p 0 := by
   constructor
   · exact fun y _ => ⟨(1, 0), v y, by
        have z := mfderiv_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) (x := ((0, y) : SphereCylinder))
        rw [← modelWithCornersSelf_prod] at z; erw [z]; exact (one_ne_zero : (1 : ℝ) ≠ 0)⟩
   intro y k
   let b : SpaceTime := euclideanEquiv.symm (radial (0, y))
   have l(z : SphereCylinder) :
       z ∉ p.support ↔ euclideanEquiv.symm (radial z) ∉ (coordinateSurface S).support := by
      change _ ↔ euclideanEquiv _ ∉ S.support
      rw[euclideanEquiv.apply_symm_apply]
      exact not_congr (S.mem_pushforward radial.symm trivial)
   have t :=
     (h.reg b ((map_ne_zero_iff _ euclideanEquiv.symm.injective).mpr (radial_ne_zero _))).away
       ((l _).mp k)

   have c : ContinuousAt (fun z : SphereCylinder => euclideanEquiv.symm (radial z)) (0, y) :=
      euclideanEquiv.symm.continuous.continuousAt.comp (radial.mdifferentiableAt (by simp) trivial).continuousAt
   exact ((continuousAt_const.prodMk c).eventually t).mono fun z e => (l z).mpr e

 let K : FramedLink := ⟨g.strand, g.closed⟩
 have bc (y : ThreeSphere) (a : CylinderModel) : K.sheet.frame y a.2 = p.frame (0, y) a := by
   have e := mfderiv_prodMk
      (mdifferentiableAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)) (x := y))
      mdifferentiableAt_id
   rw [←modelWithCornersSelf_prod, mfderiv_const, mfderiv_id] at e
   change p.frame (0, y)
      (mfderiv (𝓡 3) 𝓘(ℝ, CylinderModel) (fun z => (0, id z)) y a.2) = _
   erw[e]
   change p.frame (0, y) (0, a.2) = _
   conv_rhs => arg 2; rw [show a = (0, a.2) + a.1 • ((1, 0) : CylinderModel) by simp]
   rw[map_add, map_smul, v];simp

 refine ⟨K, FramedSubmanifold.ext_frame _ _ ?_⟩
 funext x; apply ContinuousLinearMap.ext; intro j
 by_cases w : x = 0
 · have z : (0 : AmbientSpace) ∉ S.support :=
     fun n => h.avoidsOrigin (show euclideanEquiv 0 ∈ _ from by rwa [map_zero])
   rw[w, S.frame_zero_off_support _ z, K.cone.frame_zero_off_support _ K.zero_not_mem_cone]

 obtain ⟨⟨t, y⟩, rfl⟩ : ∃r : SphereCylinder, radial r = x := ⟨_, radial.apply_symm_apply w⟩
 obtain ⟨i, rfl⟩ := (radialDilation t).surjective j
 rw[radialDilation_apply, radial_apply, frame_smul (Real.exp_pos t)
     (regularCone _).toHomogeneousSurface, frame_smul (Real.exp_pos t) h.toHomogeneousSurface]
 obtain ⟨z, q⟩ := (radial.tangentIso (x := (0, y)) (by trivial)).surjective i
 change radial.tangent (0, y) z = i at q
 have u := (K.cone_frame 0 y z).trans (bc y z)
 rw [show p.frame (0, y) = _ from S.pushforward_frame radial.symm (y := (0, y)) trivial] at u
 change _ = S.frame (radial (0, y)) _ at u
 simp only [radial_apply, Real.exp_zero, one_smul] at u
 rw[←q]
 exact u

lemma exists_rimLink{W} (h : RegularCone W) : ∃K : FramedLink, coordinateSurface K.cone = W := by
 obtain ⟨_, rfl⟩ :=
   exists_sheet W h.zeroOffSupport (fun _ i => h.reg _ (ne_of_mem_of_not_mem i h.avoidsOrigin))
 obtain ⟨_, rfl⟩ := exists_rim_cone h
 exact ⟨_, rfl⟩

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

namespace BallEvaluation

lemma frame_eq {x : SpaceTime} {S T} (e : (coordinateSurface S).AgreeAt (coordinateSurface T) x) :
  S.frame (euclideanEquiv x) = T.frame (euclideanEquiv x) := by
  ext1 y; obtain ⟨v, rfl⟩ := euclideanEquiv.surjective y
  exact planeEquiv.symm.injective (DFunLike.congr_fun e.2 v)

lemma transformed_frame_eq (u : Iso) {x} {S T} (m : euclideanEquiv x ∈ u.source)
  (e : PullsBackAt (coordinateSurface S) (coordinateSurface T) (BallEvaluation.coordinateMap u) x) :
    (S.frame (u (euclideanEquiv x))).comp (u.tangent (euclideanEquiv x)) =
      T.frame (euclideanEquiv x) := by
   have h :=
     ((e.agrees_pullback (zeroOffSupport_coordinateSurface _)
           (zeroOffSupport_coordinateSurface _)).2)
   ext1 y
   obtain ⟨v, rfl⟩ := euclideanEquiv.surjective y
   have z := DFunLike.congr_fun h v
   apply planeEquiv.symm.injective
   unfold FramedSurface.pullback coordinateSurface at z
   dsimp only at z
   rw[derivative_coordinateMap _ m] at z
   unfold BallEvaluation.coordinateMap at z
   simpa only [euclideanEquiv.apply_symm_apply, derivative_coordinateMap _ m,
       ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using z

lemma exists_inputBall(g : Projection.EmbeddedBall) : ∃t : InputBall, t.Represents g := by
 obtain ⟨_, k⟩ := exists_rimLink g.cone.regularCone
 let i := euclideanEquiv.symm.toHomeomorph.trans (g.chart.trans euclideanEquiv.toHomeomorph)
 have inv : ContDiff ℝ ∞ g.chart.symm :=
   (funext fun y => g.chart.symm_apply_eq.mpr (g.smoothInvertible.right_inv y).symm :
       (g.chart.symm : SpaceTime→SpaceTime) = g.smoothInvertible.inverse).symm ▸
     g.smoothInvertible.symm.smooth
 let v := (Diffeomorph.mk (I := 𝓘(ℝ, AmbientSpace)) (I' := 𝓘(ℝ, AmbientSpace))
      i.toEquiv
      (euclideanEquiv.contDiff.comp (g.smoothInvertible.smooth.comp euclideanEquiv.symm.contDiff)).contMDiff
      (euclideanEquiv.contDiff.comp (inv.comp euclideanEquiv.symm.contDiff)).contMDiff).toPartialDiffeomorph
 have E : BallEvaluation.coordinateMap v = g.chart := funext fun x => by
    change euclideanEquiv.symm (euclideanEquiv (g.chart _)) = _
    simp
 refine ⟨⟨⟨v, fun _ _ => trivial, ?_⟩, ⟨g.cone, _, k.symm⟩⟩, ?_, rfl⟩
 · rw [(Manifold.ChartOrientation.standard _).chart_preservesOrientation_iff]
   intro x m
   obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
   have r : LocallyInvertible.pos (BallEvaluation.coordinateMap v) y :=
     E.symm ▸ g.smoothInvertible.pos g.positive_det _
   rw [LocallyInvertible.pos, derivative_coordinateMap _ m] at r
   exact r.trans_eq ((v.tangent (euclideanEquiv y)).toLinearMap.det_conj
       euclideanEquiv.symm.toLinearEquiv)
 change _=ᶠ[_] BallEvaluation.coordinateMap v
 rw [E]

variable {q : Set SpaceTime} {l : List Projection.EmbeddedBall} {Y : ConePresentation}
  {W : FramedSurface}

structure AvoidingBalls (q : Set SpaceTime) (l : List Projection.EmbeddedBall)
    (Y : ConePresentation) (W : FramedSurface) :
    Prop extends Projection.BallPresentation l Y.toParametrizedCone W where
  collar(x)(m : 1 ≤ euclideanRadius x) : ∀ᶠ y in 𝓝 x, W.AgreeAt Y.surface y
  inside(g)(h:g∈l):g.closedBall⊆{x|euclideanRadius x<1}
  misses : Disjoint W.support q
  aperture(g)(h : g ∈ l) : Disjoint g.closedBall q

structure AvoidingDraw {n} (q : Set SpaceTime) (Y : ConePresentation) (l : List InputBall)
    (b : Fin n→ FramedLink)
   (D : BallDiagram b Y.rimLink)(p : ClosedMap) : Prop where
  links : l.map InputBall.link = List.ofFn b
  apertures : l.map InputBall.port = List.ofFn D.ball
  representsMap : RepresentsMap Y l D.surface p
  misses : Disjoint (euclideanEquiv ⁻¹' (D.surface.support∪D.ballUnion)) q

lemma AvoidingBalls.exists_avoidingDraw {p : ClosedMap} (a : AvoidingBalls q l Y W)
     (w : SurfaceMap (l.map EmbeddedBall.coneChart) Y.toConeChart W p) :
 ∃r, BallRepresentatives r l ∧ ∃n, ∃b : Fin n→ FramedLink, ∃D, AvoidingDraw q Y r b D p ∧
   coordinateSurface D.surface = W := by

 obtain ⟨S, rfl⟩ :=
   exists_sheet _ a.zeroOffSupport fun _ m => a.conicalSurface.regularOffVertices _
     (a.conicalSurface.avoidsVertices _ m)
 let f(g) := (exists_inputBall g).choose
 let r := l.map f
 let e:BallRepresentatives r l:=List.forall₂_map_left_iff.mpr <| forall₂_refl _ fun g _=> (exists_inputBall g).choose_spec

 let o := r.get
 have n(i) : ∃g ∈ l, (o i).Represents g := forall₂_exists_right e _ (List.get_mem r i)

 let target(i) := (o i).link
 have h : (List.ofFn o).Pairwise InputBall.Apart := by
   rw[show List.ofFn o = l.map f from List.ofFn_get r, List.pairwise_map]
   apply a.disjoint.imp
   intro x y j
   apply disjoint_left.mpr
   intro w k m; obtain ⟨z, rfl⟩ := euclideanEquiv.surjective w
   exact disjoint_left.mp j (((exists_inputBall x).choose_spec.1.mem_closedBall _).mp k)
     (((exists_inputBall y).choose_spec.1.mem_closedBall _).mp m)

 let d : PuncturedSurface (Manifold.ChartOrientation.standard AmbientSpace) target :=
    ⟨fun i => (o i).port, fun {i j} m => (lt_or_gt_of_ne m).elim
       (fun y => List.pairwise_ofFn.mp h y)
       (fun y => (show Disjoint _ _ from List.pairwise_ofFn.mp h y).symm),
      S, fun i => by
       obtain ⟨g, w, u, _⟩ := n i
       rw[←u.center_eq]
       exact fun m => a.conicalSurface.avoidsVertices g.center m _ (List.mem_map_of_mem w)
         g.vertex_eq_center.symm,
      fun i x m _ => by
       obtain ⟨g, w, u, z⟩ := n i
       obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
       erw [←euclideanEquiv.toHomeomorph.map_nhds_eq y]
       rw [eventually_map]
       have := a.inputCones g w y ((mem_closedDisk_iff _).mp m)
       rw [z, (o i).presentation.surface_eq] at this

       filter_upwards [this,
           (show (BallEvaluation.coordinateMap _)=ᶠ[𝓝 y] g.chart from (show (g.chart : SpaceTime→SpaceTime)=ᶠ[𝓝 y]_ from eventually_nhdsSet_iff.mp u _ ((mem_closedDisk_iff _).mp m)).symm).eventually_nhds,
           euclideanEquiv.continuous.continuousAt.eventually ((o i).port.chart.open_source.eventually_mem ((o i).port.disk_subset_source m))]
              with x a b c
       exact transformed_frame_eq _ c (a.resp b)
       ⟩

 let D : BallDiagram target Y.rimLink := ⟨d, fun i x m => by
     obtain ⟨g, w, u, _⟩ := n i
     obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
     exact (mem_disk_iff _).mpr (a.inside g w ((u.mem_closedBall _).mp m)),
    fun x m => by
     obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
     erw [←euclideanEquiv.toHomeomorph.map_nhds_eq y]
     have j := a.collar y (le_of_not_gt fun b => m ((mem_disk_iff _).mpr b))
     rw [Y.surface_eq] at j
     exact j.mono fun x h => frame_eq h, by
     suffices w : IsClosed d.exteriorSurface from (isCompact_closedBall ..).inter_left w
     rw [isClosed_iff_frequently]
     intro x b
     have h : IsClosed d.outside := (isOpen_iUnion fun i => (d.ball i).inside_open).isClosed_compl
     have m : x ∈ d.outside := (isClosed_iff_frequently.mp h x (b.mono fun _ n => n.2))

     obtain ⟨y, rfl⟩ := euclideanEquiv.surjective x
     suffices j : euclideanEquiv y ∈ S.support from ⟨j, m⟩
     by_contra z
     have k : ∀g ∈ l, y ≠ Projection.EmbeddedBall.center g := by
        rintro g h rfl
        obtain ⟨_, j, u, _⟩ := forall₂_exists_left e g h
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp j
        apply m
        rw[u.center_eq]
        exact mem_iUnion.mpr ⟨i, (d.ball i).center_inside _⟩
     have i : ∀ᶠ x in 𝓝 y, euclideanEquiv x ∉ S.support :=
       (continuousAt_const.prodMk continuousAt_id).eventually
          ((a.regularOffCenters y k).away z)
     erw[←euclideanEquiv.toHomeomorph.map_nhds_eq y] at b
     apply b
     exact i.mono fun _ j m => j m.1
     ⟩
 refine ⟨r, e, r.length, target, D,
  ⟨by rw (occs:=.pos [1])[← List.ofFn_get (l:=r)];rw [List.map_ofFn];rfl, by rw (occs:=.pos [1])[← List.ofFn_get (l:=r)];rw [List.map_ofFn];rfl,⟨_,e,w⟩,disjoint_left.mpr ?_⟩,rfl⟩
 rintro x(h|h) b
 · exact disjoint_left.mp a.misses h b
 obtain ⟨i, j⟩ := mem_iUnion.mp h
 obtain ⟨_, g, u, _⟩ := n i
 exact disjoint_left.mp (a.aperture _ g) ((u.mem_closedBall _).mp j) b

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

namespace BallEvaluation

structure AvoidingCenters(q : Set SpaceTime) (l : List Projection.EmbeddedBall)
    (Y : ConePresentation) (W : FramedSurface) :
    Prop extends ConicalSurface (l.map EmbeddedBall.coneChart) Y.toConeChart W where
  collar(x)(m : 1 ≤ euclideanRadius x) : ∀ᶠ y in 𝓝 x, W.AgreeAt Y.surface y
  inside(g)(h : g ∈ l) : euclideanRadius (g.center) < 1
  misses : Disjoint W.support q
  aperture(g)(h : g ∈ l) : ∀ᶠ x in 𝓝 g.center, x ∉ q

variable {q : Set SpaceTime} {l : List Projection.EmbeddedBall} {Y : ConePresentation}
  {W : FramedSurface}

lemma AvoidingCenters.locally_pullsBack(a : AvoidingCenters q l Y W) (g) (h : g ∈ l) :
     ∀ᶠ y in 𝓝 (0 : SpaceTime), PullsBackAt W g.cone.surface g.chart y := by
  have b := a.inputCones _ (List.mem_map_of_mem h)
  rw[←g.cone.radial.apex, ←g.cone.chart.map_nhds_eq, eventually_map]
  exact b.mono fun x k => by

     rw[←g.cone.chart.symm_apply_apply x] at k
     exact (k.comp (g.cone.pullsBack x).inv).resp
       (Eventually.of_forall fun y => by
          change _ = g.chart (g.cone.chart _)
          simp)

lemma positive_dilation{t : ℝ} (p : 0 < t) :
    SmoothInvertible (fun x : SpaceTime => t • x) ∧ ∀x, LocallyInvertible.pos
      (fun x : SpaceTime => t•x) x := by
 refine ⟨by simpa only[show dilation t (0 : SpaceTime) = (t • ·) from funext fun _ => add_zero _] using dilation.f p.ne' (0 : SpaceTime), fun x => ?_⟩
 unfold LocallyInvertible.pos
 let a := ContinuousLinearMap.id ℝ SpaceTime
 rw[show (fun x : SpaceTime => t • x)=⇑(t • a) from rfl, (t • a).fderiv]
 dsimp [ContinuousLinearMap.det]
 rw[LinearMap.det_smul]
 simp [ContinuousLinearMap.coe_id, a, p]

def shrinkBall(t : ℝ) (g : Projection.EmbeddedBall) : EmbeddedBall :=
 if p : 0 < t then
   ⟨g.cone, g.chart * (positive_dilation p).1.homeomorph, g.smoothInvertible.mul
       (positive_dilation p).1,
     LocallyInvertible.pos_comp (f := g.chart) (g := (t • ·)) (g.smoothInvertible.locallyInvertible _) ((positive_dilation p).1.locallyInvertible _) (g.smoothInvertible.pos g.positive_det _) ((positive_dilation p).2 _)⟩
 else g

lemma shrinkBall_apply {t} (p : 0 < t) (g) :
    (shrinkBall t g).cone = g.cone ∧ ∀ x, (shrinkBall t g).chart x = g.chart (t•x) := by
 rw [shrinkBall, dite_eq_left p]; exact ⟨rfl, fun _ => rfl⟩

lemma eventually_on_shrunk(g : Projection.EmbeddedBall) (Q : SpaceTime→Prop)
    (u : ∀ᶠ x in 𝓝 g.center, Q x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀x ∈ (shrinkBall t g).closedBall, Q x := by
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀x ∈ euclideanRadius.closedBall 1, Q (g.chart (t • x)) :=
      UpperCompactAt.near_uniform (euclideanRadius.compact_closedBall 1)
       (P := fun t x => Q (g.chart (t•x)))
         (fun x _ => ((continuousAt_fst (p := ((0 : ℝ), x))).smul continuousAt_snd
            |>.eventually (by simp;exact g.chart.continuous.continuousAt.eventually u)))

  filter_upwards [self_mem_nhdsWithin, e.filter_mono nhdsWithin_le_nhds] with t a b x v
  obtain ⟨z, rfl⟩ := (shrinkBall t g).chart.surjective x
  change EmbeddedBall.radius _ _ ≤ 1 at v;rw[EmbeddedBall.radius_chart] at v
  rw[(shrinkBall_apply a _).2];exact b z v

lemma eventually_disjoint_shrunk(g h : Projection.EmbeddedBall) (m : g.center ≠ h.center) :
   ∀ᶠ t in 𝓝[>] (0 : ℝ), EmbeddedBall.Disjoint (shrinkBall t g) (shrinkBall t h) := by
 obtain ⟨u, v, p, q, a, b, n⟩ := t2_separation m
 exact ((eventually_on_shrunk g (·∈u) (p.eventually_mem a)).and (eventually_on_shrunk h (·∈v)
       (q.eventually_mem b))).mono fun _ s => n.mono s.1 s.2

lemma AvoidingCenters.exists_avoidingBalls(a : AvoidingCenters q l Y W) :
  ∃r, MatchesCharts 1 (l.map EmbeddedBall.coneChart) (r.map EmbeddedBall.coneChart) Y.toConeChart
    Y.toConeChart ∧ AvoidingBalls q r Y W := by
 let f(t) := l.map (shrinkBall t)
 have h(t) :
     MatchesCharts 1 (l.map EmbeddedBall.coneChart) ((f t).map EmbeddedBall.coneChart) Y.toConeChart
       Y.toConeChart := by
     refine ⟨?_, rfl, EventuallyEq.rfl, fun _ _ => LocallyInvertible.id⟩
     unfold f
     rw[List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff]
     apply forall₂_refl;intro g _
     by_cases j : 0 < t
     swap
     · rw[shrinkBall, dite_eq_right j];exact ConeChart.Matches.refl _
     have c := shrinkBall_apply j g
     refine ⟨congrArg (fun z : ParametrizedCone => z.link) c.1.symm, t, j,
         Eventually.of_forall fun x => ?_⟩
     change (shrinkBall t g).chart ((shrinkBall t g).cone.chart x) = g.chart (g.cone.chart _)
     rw[c.2, c.1, g.cone.radial.ray _ j]

 obtain ⟨t, y, m⟩ := (Eventually.and (f := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin
    ((eventually_all_finite (List.finite_toSet l)).mpr fun g i =>
     ((eventually_on_shrunk g _ ((isOpen_lt euclideanRadius.continuous continuous_const).eventually_mem (a.inside g i))).and
      ((eventually_on_shrunk g (·∉q) (a.aperture g i)).and
       ((eventually_on_shrunk g _ (

              g.chart.symm.continuous.continuousAt (x:=g.center) |>.eventually (by simp;exact (a.locally_pullsBack g i).eventually_nhds))).and
        ((eventually_all_finite (List.finite_toSet l)).mpr fun h _ => by
            by_cases k : g.center = h.center
            · exact Eventually.of_forall fun x => (fun n => (n k).elim : g.center ≠ h.center →
                  EmbeddedBall.Disjoint (shrinkBall x g) (shrinkBall x h))
            exact (eventually_disjoint_shrunk g h k).mono fun t m => (fun _ => m : g.center ≠ h.center→_))))))).exists

 have e := (h t).conicalSurface a.toConicalSurface
 erw [W.pullback_id] at e
 refine ⟨f t, h t, ⟨⟨a.zeroOffSupport, fun x i => e.regularOffVertices _ (fun g z => ?_),
    (euclideanRadius.tendsto_atTop.eventually (eventually_ge_atTop 1)).mono fun x h => (a.collar _ h).self_of_nhds, ?_, ?_⟩,
     a.collar, ?_, a.misses, ?_⟩⟩
 · obtain ⟨_, p, rfl⟩ := List.mem_map.mp z;rw[EmbeddedBall.vertex_eq_center];exact i _ p
 · intro g b x w
   obtain ⟨v, n, rfl⟩ := List.mem_map.mp b
   have k := (m v n).2.2.1 ((shrinkBall t v).chart x) (show (shrinkBall t v).radius _ ≤ 1 from by rw[EmbeddedBall.radius_chart];exact w)
   rw [(shrinkBall_apply y v).1]

   rw [(shrinkBall_apply y v).2, v.chart.symm_apply_apply] at k
   exact (((continuousAt_const (y := t)).smul continuousAt_id).eventually k).mono fun z j =>
     (j.comp (PullsBackAt.make ((positive_dilation y).1.locallyInvertible _) (v.cone.regularCone.scale_invariant _ y z))).resp
       (Eventually.of_forall (shrinkBall_apply y v).2)
 · refine List.pairwise_map.mpr <| List.Pairwise.imp_of_mem ?_ (List.pairwise_map.mp a.distinct_vertices)
   intro g j k r i
   rw[EmbeddedBall.vertex_eq_center, EmbeddedBall.vertex_eq_center] at i
   exact (m g k).2.2.2 j r i
 · rintro _ h
   obtain ⟨_, p, rfl⟩ := List.mem_map.mp h
   exact fun _ i => (m _ p).1 _ i
 rintro _ h
 obtain ⟨_, p, rfl⟩ := List.mem_map.mp h
 exact disjoint_left.mpr fun _ i => (m _ p).2.1 _ i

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

namespace BallEvaluation

variable {q : Set SpaceTime} {l : List Projection.EmbeddedBall} {Y : ConePresentation}
  {W : FramedSurface}

lemma exists_avoiding_centers (qc : IsClosed q) (ray : ∀x, ∀t : ℝ, 0 < t → (t•x ∈ q ↔ x ∈ q))

   (w : ConicalSurface (l.map EmbeddedBall.coneChart) Y.toConeChart W)
   (a : Disjoint W.support q)(b : ∀g ∈ l, (Projection.EmbeddedBall.center g) ∉ q) :
 ∃U r, AvoidingCenters q r Y U ∧ ∃F : Projection.AmbientHomeomorph, ConeEquivalence F (l.map EmbeddedBall.coneChart) (r.map EmbeddedBall.coneChart) Y.toConeChart Y.toConeChart W U := by

 obtain ⟨S, d, e⟩ :=
   mem_cocompact.mp (show ∀ᶠ z in cocompact SpaceTime, W.AgreeAt Y.surface z from by
    rw [←Y.chart.map_cocompact, eventually_map]
    filter_upwards [w.outputCone] with x u
    have m : PullsBackAt W Y.surface id (Y.chart x) := by
       rw [←Y.chart.symm_apply_apply x] at u
       exact (u.comp (Y.pullsBack x).inv).resp
         (Eventually.of_forall fun _ => (Y.chart.apply_symm_apply _).symm)
    erw [←W.pullback_id];exact m.agrees_pullback w.zeroOffSupport Y.regularCone.zeroOffSupport)

 obtain ⟨F, ⟨f, _, n, i⟩, j⟩ :=
   RadialDilation.compress (d.union ((List.finite_toSet l).image
         Projection.EmbeddedBall.center).isCompact)

 let atop := fun g : Projection.EmbeddedBall =>
    (show Projection.EmbeddedBall from ⟨g.cone, F * g.chart, f.toSmoothInvertible.mul g.smoothInvertible,
      LocallyInvertible.pos_comp (f := F) (g := g.chart) (f.locallyInvertible _) (g.smoothInvertible.locallyInvertible _) (f.pos _) g.positive_det⟩)
 let r := l.map atop
 have h :
     MatchesCharts F (r.map EmbeddedBall.coneChart) (l.map EmbeddedBall.coneChart) Y.toConeChart
       Y.toConeChart := by
    refine ⟨?_, rfl, (Tendsto.eventually Y.chart.map_cocompact.le f.large.eventually),
        fun _ _ => f.locallyInvertible _⟩
    unfold r
    rw [List.forall₂_map_left_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact forall₂_refl _ fun _ _ => ⟨rfl, 1, one_pos, Eventually.of_forall fun _ => by rw [one_smul];rfl⟩

 let k := h.inv.conicalSurface w
 let V := h.inv.coneEquivalence w
 have y(x): (F x)∈q↔x∈q:=by rw[(i x).2,ray _ _ (i x).1]

 refine ⟨W.pullback F.symm, r, ⟨k, ?_, ?_, disjoint_left.mpr ?_, ?_⟩, _, V⟩

 · intro x m
   obtain ⟨z, rfl⟩ := F.surjective x
   have d' : z ∉ S := fun u => m.not_gt (j _ (.inl u))

   rw[←F.map_nhds_eq, eventually_map]
   filter_upwards [d.isClosed.isOpen_compl.eventually_mem d'] with u l
   have g := Y.regularCone.pullback_scale (p := u) (f := id) differentiableAt_id
      ((n.differentiable (by simp)) _) (i _).1
   have M : PullsBackAt Y.surface W F u := PullsBackAt.make (f.locallyInvertible _)
        (show (Y.surface.pullback F).AgreeAt _ _ from by
          rw [show (F : SpaceTime→SpaceTime) = _ from funext fun x => (i x).2]
          erw[Y.surface.pullback_id] at g
          exact g.trans (e l).symm)
   exact (M.inv.agrees_pullback w.zeroOffSupport Y.regularCone.zeroOffSupport)
 · intro g u
   obtain ⟨_, t, rfl⟩ := List.mem_map.mp u
   exact j _ (.inr ⟨_, t, rfl⟩)
 · intro x m n
   exact disjoint_left.mp a m ((y (F.symm x)).mp (by rwa[F.apply_symm_apply]))
 intro g u
 obtain ⟨_, t, rfl⟩ := List.mem_map.mp u
 exact qc.isOpen_compl.eventually_mem <| mt (y _).mp (b _ t)

abbrev RealizedAwayFrom(q : Set SpaceTime) (Y : ConePresentation) (p : ClosedMap) : Prop :=
 ∃s n, ∃b : Fin n→ FramedLink, ∃D, AvoidingDraw q Y s b D p

lemma realizedAwayFrom(qc : IsClosed q) (ray : ∀x, ∀t : ℝ, 0 < t → (t•x ∈ q ↔ x ∈ q))
   (w : ConicalSurface (l.map EmbeddedBall.coneChart) Y.toConeChart W)
   (a : Disjoint W.support q)(b : ∀g ∈ l, (Projection.EmbeddedBall.center g) ∉ q){p : ClosedMap}
   (h : SurfaceMap (l.map EmbeddedBall.coneChart) Y.toConeChart W p) : RealizedAwayFrom q Y p := by
 obtain ⟨U, l, e, F, d⟩ := exists_avoiding_centers qc ray w a b
 obtain ⟨r, j, k⟩ := e.exists_avoidingBalls
 obtain ⟨s, _, n, b, D, z, _⟩ := k.exists_avoidingDraw ((h.transport d).transport
    (show ConeEquivalence 1 _ _ _ _ _ _ from ⟨j, PullsBackAt.refl _⟩))
 exact ⟨_, _, _, _, z⟩

end BallEvaluation

end

end OAI.Geometry.Skein.Projection
