import OAI.Geometry.Skein.BallOperations.Kunneth
import OAI.Geometry.Skein.Projection.SeparatedInputs
import OAI.Geometry.Skein.SignedMovie.LinkPresentation

/-!
A compatible projection of a split link identifies its graded label space with the tensor product of
the two label spaces.
-/

/-! ## A common signed presentation for the dimension lemma -/

namespace OAI.Geometry.Skein.BallOperations.PlanarSplit

open Function Set Filter Manifold.PartialDiffeomorph
open scoped ContDiff _root_.Topology _root_.Manifold DirectSum TensorProduct
noncomputable section

open Packing Lee Lee.Khovanov Projection Projection.BallEvaluation SignedMovie
open ArityExtension (Normal DiskIsotopy AvoidsEquator negativeLink avoidsEquator_neg)
open Axioms

variable {K A B : FramedLink} {q : Axioms.Normal} {M N X Y : GenericLink}

private theorem cone_avoidsPlane (e : RimSplit q K A B) (x : AmbientSpace)
    (h : x ∈ K.cone.support) :
    q x ≠ 0 := by
  by_contra l
  have i := SplitMap.separated_cone e.separated
  rw [e.left] at i
  have j := SplitMap.separated_cone e.swap.separated
  rw [e.swap.left] at j
  exact K.cone.frame_ne.mpr h (((congrFun e.cone_add x).symm.trans (congrArg₂ (·+·)
    (A.cone.frame_zero_off_support x fun y => (i _ y).ne l) (B.cone.frame_zero_off_support x fun y => (pos_of_neg_neg (j x y)).ne' l))).trans (zero_add _))

private abbrev splitCoordinate : SpaceTime →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ TransversePlane).comp (ContinuousLinearMap.snd ℝ ℝ Space)

variable {F : Projection.AmbientHomeomorph}

private theorem negative_of_negative {q : SpaceTime→L[ℝ]ℝ} {x} (j : SpaceTime →L[ℝ] ℝ)
    (e : ∀ x, q (F x) = 0 ↔ j x = 0)
    (p : j x < 0) (k : q (F x) < 0) : ∀ y, j y < 0 → q (F y) < 0 := by
  have h : IsPreconnected {y| j y<0 } := ((convex_Iio (0:ℝ)).linear_preimage j.toLinearMap).isPreconnected
  intro y b
  by_contra! a
  obtain ⟨v, b, l⟩ := h.intermediate_value (a := x) (b := y) (f := q ∘ F) p b
       ((q.continuous.comp F.continuous).continuousOn) ⟨k.le, a⟩
  exact (show j v < 0 from b).ne ((e _).mp l)

structure PreservesSides (F : Projection.AmbientHomeomorph) (q : SpaceTime →L[ℝ] ℝ) : Prop where
  neg (x : SpaceTime) : x.2.1 < 0 → q (F x) < 0
  pos (x : SpaceTime) : 0 < x.2.1 → 0 < q (F x)

private theorem preservesSides_of_negative {q : SpaceTime →L[ℝ] ℝ}
    (e : ∀ x, q (F x) = 0 ↔ x.2.1 = 0)
    (u : SpaceTime) (p : u.2.1 < 0) (k : q (F u) < 0) : PlanarSplit.PreservesSides F q := by
  have g (x : SpaceTime) : x.2.1 < 0 → q (F x) < 0 := negative_of_negative splitCoordinate e p k x
  let v : SpaceTime := F.symm (-(F u))
  have t : (-q) (F v)<0 := by unfold v; rw [F.apply_symm_apply, neg_apply,map_neg,neg_neg]; exact k
  have j : (-splitCoordinate) v < 0 := neg_lt_zero.mpr (show 0 < v.2.1 from lt_of_le_of_ne
    (le_of_not_gt (mt (g v) (not_lt.mpr (pos_of_neg_neg t).le))) (fun i => t.ne (neg_eq_zero.mpr ((e v).mpr i.symm))))
  exact ⟨g, fun x i => pos_of_neg_neg (negative_of_negative (q := -q) (-splitCoordinate)
    (by simp only [neg_apply,neg_eq_zero]; exact e) j t x (neg_lt_zero.mpr i))⟩

theorem preserves_or_reverses {q : SpaceTime →L[ℝ] ℝ} (e : ∀ x, q (F x) = 0 ↔ x.2.1 = 0) :
    PlanarSplit.PreservesSides F q ∨ PlanarSplit.PreservesSides F (-q) := by
  let u : SpaceTime := (0, -1, 0, 0)
  have j : u.2.1<0 := by dsimp [u]; norm_num
  exact (lt_or_gt_of_ne <| mt (e _).mp j.ne).elim (fun p => Or.inl (preservesSides_of_negative e u j p))
    (fun p => Or.inr (preservesSides_of_negative (q := -q) (by simpa only [neg_apply, neg_eq_zero] using e) u j (neg_lt_zero.mpr p)))

private theorem restrict_lift {F} (e : RimSplit q K A B)
    (d : ∀ x, PullsBackAt (coordinateSurface K.cone) (M.Cone 0) F x)
    (h : (X.Cone 0)+(Y.Cone 0) = M.Cone 0)
    (p : ∀ x ∈ (X.Cone 0).support, q (euclideanEquiv (F x)) < 0) (t : ∀ x ∈ (Y.Cone 0).support,
        0 < q (euclideanEquiv (F x))) (x) :
    PullsBackAt (coordinateSurface A.cone) (X.Cone 0) F x := by
  obtain rfl := e.left
  by_cases j : q (euclideanEquiv (F x)) < 0
  · have k :
        (ArityExtension.negativeLink q K).cone.frame (euclideanEquiv (F x)) = K.cone.frame
          (euclideanEquiv (F x)) :=
      (OrderedCut.cone_eq e.separated _).trans (ite_eq_left j)
    have l : (M.Cone 0).AgreeAt (X.Cone 0) x := by
      rw [←h]; exact (FramedSurface.AgreeAt.refl _ _).new <|
        (Y.zeroOffSupport_cone _).copy (fun z => j.not_gt (t _ z))
    have i := BallEvaluation.agreeAt (x := F x) k
    refine ⟨i.1.trans ((d x).mem.trans l.1), fun w => (d x).locallyInvertible (l.1.mpr w),
        fun w => ?_⟩
    exact ((congrArg (fun v : SurfaceFrame => v.comp (fderiv ℝ F x)) i.2).trans
      ((d x).conormal_eq (l.1.mpr w))).trans l.2
  exact PullsBackAt.of_not_mem (fun v => j (SplitMap.separated_cone e.separated _ v))
    (fun v => j (p x v))

private theorem exists_split_projection
    (e : RimSplit q K A B) (d : ∀ x, PullsBackAt (coordinateSurface K.cone) (M.Cone 0) F x)
    (b : RadialIsometry F) (r : PositiveAtInfinity F) (s : ∀ x : Space, x ∈ M.curve.support → x.1 ≠
        0)
    (u : ∀ x : SpaceTime, x.2.1 < 0 → q (euclideanEquiv (F x)) < 0) (v : ∀ x : SpaceTime,
        0 < x.2.1 → 0 < q (euclideanEquiv (F x))) :
    ∃ (N T : GenericLink) (X : PresentsLink K) (Y : PresentsLink A) (Z : PresentsLink B),
      X.link = M ∧ Y.link = N ∧ Z.link = T ∧ X.chart = F ∧ Y.chart = F ∧ Z.chart = F ∧
        HorizontalSplit 0 N.curve T.curve M.curve := by
  obtain ⟨N, T, p⟩ := exists_horizontalSplit M s
  have t (x) (i : x ∈ (N.Cone 0).support) : q (euclideanEquiv (F x)) < 0 := by
    apply u
    obtain ⟨k, l, i, h⟩ := GenericLink.shell i
    rw [h, add_zero]; exact mul_neg_of_pos_of_neg k (p.left_lt _ i)
  have w (x) (i : x ∈ (T.Cone 0).support) : 0 < q (euclideanEquiv (F x)) := by
    apply v
    obtain ⟨k, l, i, h⟩ := GenericLink.shell i
    rw [h, add_zero]; exact mul_pos k (p.right_gt _ i)
  refine ⟨N, T, ⟨⟨⟨M, F, b.locallyInvertible⟩, _, regularCone K, b, r, d⟩, rfl⟩,
      ⟨⟨⟨N, F, b.locallyInvertible⟩, _, regularCone A, b, r, restrict_lift e d (add_cones p) t w⟩,
        rfl⟩,
    ⟨⟨⟨T, F, b.locallyInvertible⟩, _, regularCone B, b, r, restrict_lift e.swap d ((add_comm (T.Cone 0) _).trans (add_cones p))
       (fun x i => neg_lt_zero.mpr (w x i)) (fun x i => neg_pos.mpr (t x i))⟩, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, p⟩

structure Projection (q : Axioms.Normal) (K A B : FramedLink) where
  whole : LinkPresentation K
  left : LinkPresentation A
  right : LinkPresentation B
  chart_left : whole.linkCone.chart = left.linkCone.chart
  chart_right : whole.linkCone.chart = right.linkCone.chart
  neg (x : SpaceTime) : x.2.1 < 0 → q (euclideanEquiv (whole.linkCone.chart x)) < 0
  pos (x : SpaceTime) : 0 < x.2.1 → 0 < q (euclideanEquiv (whole.linkCone.chart x))
  split : HorizontalSplit 0 left.linkCone.link.curve right.linkCone.link.curve whole.linkCone.link.curve

private theorem exists_projection
    (e : RimSplit q K A B) (d : ∀ x, PullsBackAt (coordinateSurface K.cone) (M.Cone 0) F x)
    (b : RadialIsometry F) (r : PositiveAtInfinity F) (s : ∀ x : Space, x ∈ M.curve.support → x.1 ≠
        0)
    (u : ∀ x : SpaceTime, x.2.1 < 0 → q (euclideanEquiv (F x)) < 0) (v : ∀ x : SpaceTime,
        0 < x.2.1 → 0 < q (euclideanEquiv (F x))) :
    Nonempty (PlanarSplit.Projection q K A B) := by
  obtain ⟨N, T, X, Y, Z, a, c, f, i, j, k, l⟩ := exists_split_projection e d b r s u v
  obtain rfl := i
  exact ⟨LinkPresentation.ofCone X, LinkPresentation.ofCone Y, LinkPresentation.ofCone Z, j.symm,
      k.symm, u, v, (a.symm ▸ c.symm ▸ f.symm ▸ l : HorizontalSplit 0 Y.link.curve Z.link.curve
        X.link.curve)⟩

theorem exists_projection_up_to_swap (e : RimSplit q K A B) :
    Nonempty (PlanarSplit.Projection q K A B) ∨ Nonempty (PlanarSplit.Projection (-q) K B A) := by
  let s := q.comp euclideanEquiv.toContinuousLinearMap
  have m : s ≠ 0 := fun y => e.normal_ne_zero (ContinuousLinearMap.ext fun x => by
    obtain ⟨_, rfl⟩ := euclideanEquiv.surjective x; exact DFunLike.congr_fun y _)
  obtain ⟨F, H, N, d, u, w, y⟩ :=
    (regularCone K).exists_cone_presentation s (fun _ x i => cone_avoidsPlane e _ i)
  have k(x) : s (H x) = 0 ↔ x.2.1 = 0 := u.deflate d s (y m) x
  have l : ∀ x : Space, x ∈ N.curve.support → x.1 ≠ 0 := by
    intro x r g
    have i : (1, x) ∈ (N.Cone 0).support := (N.radial_pullback (x := (1, x)) zero_lt_one).1.mpr
       (show GenericLink.radialCoordinate 0 (1, x) ∈ N.curve.support by simpa[GenericLink.radialCoordinate] using r)
    exact cone_avoidsPlane e (euclideanEquiv (H (1, x))) ((w _).mem.mpr i) ((k (1, x)).mpr g)
  rcases preserves_or_reverses k with x|x
  · exact Or.inl (PlanarSplit.exists_projection e w d u.positiveAtInfinity l x.neg x.pos)
  exact Or.inr (PlanarSplit.exists_projection e.swap w d u.positiveAtInfinity l x.neg x.pos)

namespace Projection
open Lee.BasedTangle Lee.Diagram
variable (n : PlanarSplit.Projection q K A B)

lemma degree_add :
    closedWord n.whole.linkCone.link.curve = (closedWord n.left.linkCone.link.curve).cat
      (closedWord n.right.linkCone.link.curve) := by
  obtain ⟨h, y, v⟩ :=
    TranslatedVertex.slice (y := (-1, 0)) (z := (1, 0)) (show (-1 : ℝ) < 0 by norm_num) zero_lt_one
      n.split
  have k := (h.ends y).2
  exact k.symm.trans (congrArg ((closedWord n.left.linkCone.link.curve).cat ·)
      (Word.cat_nil (closedWord n.right.linkCone.link.curve)))

protected theorem comparison :
    MatchesProjection n.whole (n.left.realization.pair n.right.realization) :=
  ⟨n.degree_add.symm ▸ congrArg₂ Word.cat n.left.word_eq n.right.word_eq⟩

def tensorEquiv {V : GradedSpaces} (v : LabelSystem V) : V.Total A ⊗[ℂ] V.Total B ≃ₗ[ℂ] V.Total K :=
  (TensorProduct.congr (v.presentationEquiv n.left) (v.presentationEquiv n.right)).trans
    (n.comparison.tensorLabelEquiv v)

end Projection

theorem exists_tensorEquiv {V : GradedSpaces} (v : LabelSystem V) (e : RimSplit q K A B) :
    Nonempty (V.Total A ⊗[ℂ] V.Total B ≃ₗ[ℂ] V.Total K) := by
  rcases exists_projection_up_to_swap e with n | n
  · exact ⟨(Classical.choice n).tensorEquiv v⟩
  · exact ⟨(TensorProduct.comm ℂ _ _).trans ((Classical.choice n).tensorEquiv v)⟩

end

end OAI.Geometry.Skein.BallOperations.PlanarSplit
