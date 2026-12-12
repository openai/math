import OAI.Geometry.Manifold.Gluing.CornerEquivalences
import OAI.Geometry.Manifold.Gluing.PartialGluing

/-!
Gluing along two disjoint faces in succession agrees with simultaneous gluing. Exchanging their
order preserves the resulting collar.
-/

namespace OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

open Function Set _root_.Topology TopologicalSpace _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
open BoundaryPairing (SmoothGluing reflDiffeo)
open PartialGluing
noncomputable section
variable {n : ℕ} {S T : OpenManifold n} {M W X Y Z V N L Y₀ : Type}
 [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
 [TopologicalSpace V] [TopologicalSpace Z] [TopologicalSpace Y₀]
variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {Q : CollaredManifold V S}
  {C : CollaredManifold W (S.sum T)} (K : Corner M (A.sum B) C)
  {R : Corner N A Q}
variable (G : CollarGluing (A.sum B).collar C.collar Z) {I : SmoothStructure Z (n+1)}
  (D : G.Smooth I)
variable [T2Space X] [T2Space Y] [T2Space W]
  [CompactSpace S.X] [CompactSpace T.X]
variable (d : Rounding.CornerMap)

abbrev firstCorner := splitCorner G D K d
-- Glue λ along common red.
variable (J : CornerGluing (firstCorner K G D d).toCornerCollars R.toCornerCollars L Y₀)

variable (S T)

def capPairing : BoundaryPairing ((S.sum T).sum S) S T :=
  BoundaryPairing.ofEmbeddings (inl ∘ inl) inr (inl ∘ inr)
  (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl _ _)
      (SmoothStructure.localDiffeo_inl _ _)) (SmoothStructure.localDiffeo_inr _ _)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr _ _)
      (SmoothStructure.localDiffeo_inl _ _))
  (Sum.inl_injective.comp Sum.inl_injective) Sum.inr_injective
    (Sum.inl_injective.comp Sum.inr_injective)
  (fun x y h => Sum.inl_ne_inr h) (fun x y h => Sum.inl_ne_inr (Sum.inl_injective h))
    (fun x y h => Sum.inl_ne_inr h.symm) (by
    rintro ((x|x)|x); exact Or.inl ⟨x,rfl⟩; exact Or.inr (Or.inr ⟨x,rfl⟩); exact Or.inr (Or.inl ⟨x,rfl⟩))

def leftPairing := ((pairing S T).sum (BoundaryPairing.none S)).thenPair (BoundaryPairing.double S)

def rightPairing :=
  ((BoundaryPairing.none T).sum (capPairing S T)).thenPair (BoundaryPairing.double T)

variable {S T}
-- Disjoint legs, compare smooth.
private def ext (S T : OpenManifold n) : (T.X ⊕ Empty) ⊕ S.X ≃ (Empty ⊕ S.X) ⊕ T.X where
  toFun := Sum.elim (Sum.elim inr Empty.elim) (inl ∘ inr)
  invFun := Sum.elim (Sum.elim Empty.elim inr) (inl ∘ inl)
  left_inv x := by obtain (x|x)|x := x; rfl; exact x.elim; rfl
  right_inv x := by obtain (x|x)|x := x; exact x.elim; rfl; rfl

private def reindex (S T : OpenManifold n) :
    ((T.sum (OpenManifold.empty n)).sum S).atlas.Diffeo
      (((OpenManifold.empty n).sum S).sum T).atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum
      (T.sum (OpenManifold.empty n)).atlas S.atlas _ (f := ext S T)
    (SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.localDiffeo_inr _ T.atlas)
        (fun x : Empty => x.elim))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr (OpenManifold.empty n).atlas S.atlas) (SmoothStructure.localDiffeo_inl ((OpenManifold.empty n).atlas.sum S.atlas) T.atlas))) (ext S T).bijective

omit [CompactSpace S.X] [CompactSpace T.X] in
lemma pairings_compatible :
    (leftPairing S T).Compatible (rightPairing S T) sumAssoc (SuccessiveGluing.reindex S T)
      (reflDiffeo _) := by
  constructor
  · rintro ((x|x)|x); exact Or.inl ⟨rfl,rfl⟩; exact x.elim; exact Or.inl ⟨rfl,rfl⟩
  intro x; exact x.elim

variable (B C Q)

abbrev CapSpace := ((capPairing S T).collars (C.sum Q)).embeddings.Glued

abbrev toCap := ((capPairing S T).collars (C.sum Q)).embeddings.projection

abbrev capManifold := (capPairing S T).quotientManifold (C.sum Q)

variable {B C Q}
open BoundaryPairing

abbrev boundaryMap := Sum.elim J.p J.q

protected def leftGluing :
    SmoothGluing ((B.sum C).sum Q) (leftPairing S T) (CollaredManifold.ofBoundaryless
        J.boundaryManifold.atlas) (boundaryMap K G D d J ∘ Sum.map (toRemainder B C) id) :=
 (((pairing S T).quotientGluing (B.sum C)).sum (BoundaryPairing.identityGluing Q)).comp
   (doubleGluing (remainderManifold B C) Q J.boundaryManifold.atlas (CollarGluing.smooth_gluedAtlas
         ⟨J.p, J.q, J.boundaryPushout⟩))

def totalMap : Y ⊕ W ⊕ V → Y₀ :=
  boundaryMap K G D d J ∘ Sum.map (toRemainder B C) id ∘ (Equiv.sumAssoc ..).symm

protected def rightGluing :
    SmoothGluing (B.sum (C.sum Q)) (rightPairing S T) (CollaredManifold.ofBoundaryless
        J.boundaryManifold.atlas) (SuccessiveGluing.totalMap K G D d J) :=
  pairings_compatible.flip.transfer sumAssoc_preservesCollar.symm
    (SuccessiveGluing.leftGluing K G D d J) (CollaredManifold.PreservesCollar.refl _)

protected def capGluing :
    SmoothGluing (B.sum (C.sum Q)) ((BoundaryPairing.none _).sum (capPairing S T))
      (B.sum (capManifold Q C)) (Sum.map id (toCap Q C)) :=
  (identityGluing B).sum ((capPairing S T).quotientGluing (C.sum Q))

abbrev factorMap :=
  (SuccessiveGluing.capGluing (B := B)).factorMap (SuccessiveGluing.rightGluing K G D d J)

abbrev factorGluing :=
  (SuccessiveGluing.capGluing (B := B)).factorGluing (SuccessiveGluing.rightGluing K G D d J)

def remainingCut : CollarGluing B.collar (capManifold Q C).collar Y₀ :=
  BoundaryPairing.collarGluing (SuccessiveGluing.factorGluing K G D d J)

lemma remainingCut_smooth :
    (SuccessiveGluing.remainingCut K G D d J).Smooth J.boundaryManifold.atlas :=
  BoundaryPairing.collarGluing_smooth _

lemma factorMap_apply (v : Y ⊕ W ⊕ V) :
    SuccessiveGluing.factorMap K G D d J (Sum.map id (toCap Q C) v) =
      SuccessiveGluing.totalMap K G D d J v :=
  SmoothGluing.factorMap_apply ..

lemma remainingCut_left (x : Y) :
    (SuccessiveGluing.remainingCut K G D d J).i x = J.p (toRemainder B C (inl x)) :=
  SuccessiveGluing.factorMap_apply K G D d J (inl x)

lemma remainingCut_middle (x : W) :
    (SuccessiveGluing.remainingCut K G D d J).j (toCap Q C (inl x)) =
      J.p (toRemainder B C (inr x)) :=
  SuccessiveGluing.factorMap_apply K G D d J (inr (inl x))

lemma remainingCut_right (x : V) :
    (SuccessiveGluing.remainingCut K G D d J).j (toCap Q C (inr x)) = J.q x :=
  SuccessiveGluing.factorMap_apply K G D d J (inr (inr x))

instance [T2Space V] : T2Space (CapSpace Q C) :=
  ((capPairing _ _).quotientGluing (C.sum Q)).model.hausdorff

variable [T2Space V]

omit [T2Space V] in
lemma remainingCut_tube (b : T.X) (v : Band) :
    (SuccessiveGluing.remainingCut K G D d J).tube (b, v) =
      J.p (((pairing S T).collars (B.sum C)).tube (f := toRemainder B C) (b, v)) := by
  rcases Band.pos_or_neg v with ⟨u,rfl⟩|⟨u,rfl⟩
  · refine ((SuccessiveGluing.remainingCut K G D d J).tube_pos b u).trans
      ((congrArg _ (((capPairing S T).quotientGluing (C.sum Q)).map_freeCollar _)).trans ?Q)
    refine (SuccessiveGluing.remainingCut_middle ..).trans ?_
    exact congrArg J.p (((pairing S T).collars (B.sum C)).pos
        (((pairing S T).quotientGluing _).model) (b, u)).symm
  exact ((SuccessiveGluing.remainingCut K G D d J).tube_neg b u).trans
    ((SuccessiveGluing.remainingCut_left ..).trans (congrArg J.p
        (((pairing S T).collars (B.sum C)).neg (b, u)).symm))

def secondCorner : Corner L B (capManifold Q C) :=
  (SuccessiveGluing.remainingCut K G D d J).splitCorner d J.gluedManifold
    (SuccessiveGluing.remainingCut_smooth K G D d J)

lemma secondCorner_red (x v) :
    (secondCorner K G D d J).red.map (x, v) = J.i (K.red.map (inr x, v)) := by
  change J.collarMap ((SuccessiveGluing.remainingCut K G D d J).tile d (x, v)) = _
  by_cases h : x ∈ range B.collar.map
  · obtain ⟨⟨b, t⟩, rfl⟩ := h
    rw [CollarGluing.tile_collar, SuccessiveGluing.remainingCut_tube]
    rw [CornerGluing.collarMap_left]
    rcases Band.pos_or_neg (d.map (t,v)).1 with ⟨w,H⟩|⟨w,H⟩
    · change Band.pos w = _ at H
      rw [← H, show ((pairing S T).collars (B.sum C)).tube (f := toRemainder B C) (b, Band.pos w) =
          toRemainder B C (inr (C.collar.map (inr b, w))) from
       (((pairing S T).collars (B.sum C)).pos (((pairing S T).quotientGluing _).model) (b, w)), Corner.PartialGluing.blue_right_collar]
      erw [show G.j (C.collar.map (inr b, w)) = _ from Eq.trans (G.tube_pos (inr b) w).symm (congrArg (fun u => G.tube (inr b, u)) H), ← CollarGluing.tile_collar, CollarGluing.rounding_red]; rfl
    rw [← H, show ((pairing S T).collars (B.sum C)).tube (f := toRemainder B C) (b, Band.neg w) =
        toRemainder B C (inl (B.collar.map (b, w))) from
       (((pairing S T).collars (B.sum C)).neg (b, w)), Corner.PartialGluing.blue_middle_collar]
    erw [show G.i (inr (B.collar.map (b, w))) = _ from Eq.trans (G.tube_neg (inr b) w).symm (congrArg (fun u => G.tube (inr b, u)) H), ← CollarGluing.tile_collar, CollarGluing.rounding_red]; rfl
  rw [CollarGluing.tile_off _ _ _ _ h, SuccessiveGluing.remainingCut_left, CornerGluing.collarMap_left]; exact congrArg J.i (Corner.PartialGluing.blue_middle G D K d x h v)

omit [T2Space W] [CompactSpace S.X] [CompactSpace T.X] [T2Space V] in
private lemma cap_collar_injective (x : W) (b : T.X) (v : Half)
    (h : (capManifold Q C).collar.map (b, v) = toCap Q C (inl x)) :
    x = C.collar.map (inr b, v) := Sum.inl_injective
      (((capPairing S T).quotientGluing (C.sum Q)).model.injective_off_seam
       ((capPairing S T).freeCollar_not_seams (C.sum Q) (b, v)) ((((capPairing S T).quotientGluing (C.sum Q)).map_freeCollar (b, v)).symm.trans h)).symm

omit [T2Space W] [CompactSpace S.X] [CompactSpace T.X] [T2Space V] in
private lemma right_not_cap_collar (x : V) :
    toCap Q C (inr x) ∉ range (capManifold Q C).collar.map := by
  rintro ⟨w, h⟩
  exact Sum.inl_ne_inr (((capPairing S T).quotientGluing (C.sum Q)).model.injective_off_seam
    ((capPairing S T).freeCollar_not_seams (C.sum Q) w) ((((capPairing S T).quotientGluing (C.sum Q)).map_freeCollar w).symm.trans h))

lemma secondCorner_blue_left (x : W) (v) :
    (secondCorner K G D d J).blue.map (toCap Q C (inl x), v) = J.i (K.blue.map (x, v)) := by
  by_cases h : toCap Q C (inl x) ∈ range (capManifold Q C).collar.map
  · obtain ⟨⟨b, t⟩, I⟩ := h
    obtain rfl := cap_collar_injective _ _ _ I
    rw [← I]; exact ((secondCorner K G D d J).toCornerCollars.commutes b v t).symm.trans ((secondCorner_red K G D d J _ _).trans
        (congrArg J.i (K.toCornerCollars.commutes (inr b) v t)))
  change J.collarMap ((SuccessiveGluing.remainingCut K G D d J).swap.tile d.flip _) = _
  rw [CollarGluing.tile_off _ _ _ _ h]; change J.collarMap ((SuccessiveGluing.remainingCut K G D d J).j (toCap Q C (inl x)), v) = _; rw [SuccessiveGluing.remainingCut_middle, CornerGluing.collarMap_left]
  apply congrArg J.i
  refine Corner.PartialGluing.blue_off_collar G D K d x ?_ v
  rintro b t rfl
  exact h ⟨_, ((capPairing _ _).quotientGluing (C.sum Q)).map_freeCollar (b, t)⟩

lemma secondCorner_blue_right (x : V) (v) :
    (secondCorner K G D d J).blue.map (toCap Q C (inr x), v) = J.j (R.blue.map (x, v)) := by
  change J.collarMap ((SuccessiveGluing.remainingCut K G D d J).swap.tile _ _) = _
  rw [CollarGluing.tile_off _ _ _ _ (right_not_cap_collar _)]; change J.collarMap ((SuccessiveGluing.remainingCut K G D d J).j (toCap Q C (inr x)), v) = _; rw [SuccessiveGluing.remainingCut_right]; exact J.collarMap_right ..

variable {M' U U' T' : Type} [TopologicalSpace M'] [TopologicalSpace U] [TopologicalSpace U']
  [TopologicalSpace T']
variable {Fp : CollaredManifold T' T}
variable (R2 : Corner M' B Fp)
variable (H : CornerGluing (secondCorner K G D d J).toCornerCollars R2.toCornerCollars U U')
open BoundaryPairing

-- o geometric stage after A then B. Combine as single simultaneous `CornerGluing`.

private lemma mem_first_red (x) :
    (K.red.boundary x ∈ range (firstCorner K G D d).red.boundary) ↔ ∃ a, x = inl a := by
 constructor
 · rintro ⟨w, E⟩; exact ⟨w, (K.red.isClosedEmbedding_boundary.injective ((splitCorner_red G D K d w 0).symm.trans E)).symm⟩
 rintro ⟨a, rfl⟩; exact ⟨_, splitCorner_red G D K d a 0⟩

private def baseMap : M→ U := H.i ∘ J.i

private def sumMap : N ⊕ M' → U := Sum.elim (H.i∘ J.j) H.j

include H
private lemma isPushout :
    (K.red.span (R.sum R2).red).IsPushout (baseMap K G D d J R2 H) (sumMap K G D d J R2 H) := by
  refine ⟨H.pushout.closed_left.comp J.pushout.closed_left, ?_, ?_, ?_⟩
  · refine IsClosedEmbedding.sumElim (H.pushout.closed_left.comp J.pushout.closed_right)
      H.pushout.closed_right ?_
    rintro (x|x) (y|y) E
    · exact congrArg inl (J.pushout.closed_right.injective (H.pushout.closed_left.injective E))
    · obtain ⟨b, h, _⟩ := (H.pushout.eq_iff ..).1 E
      obtain ⟨z, E₀⟩ :=
        ((mem_first_red K G D d (inr b)).1 ((J.pushout.mem_right_iff _).1
              ⟨x, h.symm.trans (secondCorner_red K G D d J b 0)⟩))
      cases E₀
    · obtain ⟨b, h, _⟩ := (H.pushout.eq_iff ..).1 E.symm
      obtain ⟨z, E'⟩ :=
        ((mem_first_red K G D d (inr b)).1 ((J.pushout.mem_right_iff _).1
              ⟨y, h.symm.trans (secondCorner_red K G D d J b 0)⟩))
      cases E'
    exact congrArg inr (H.pushout.closed_right.injective E)
  · rintro m (x|x)
    · constructor
      · intro e; obtain ⟨b, h, k⟩ := (J.pushout.eq_iff ..).1 (show J.i m = J.j x from H.pushout.closed_left.injective e)
        exact ⟨inl b, ((splitCorner_red G D K d b 0).symm.trans h), congrArg inl k⟩
      rintro ⟨b|b,h,k⟩
      · exact congrArg H.i ((J.pushout.eq_iff ..).2 ⟨b, (splitCorner_red G D K d b 0).trans h,
              Sum.inl_injective k⟩)
      cases k
    constructor
    · intro e; obtain ⟨b, h, k⟩ := (H.pushout.eq_iff ..).1 e
      exact ⟨inr b, J.pushout.closed_left.injective ((secondCorner_red K G D d J b 0).symm.trans h),
          congrArg inr k⟩
    rintro ⟨b|b,h,k⟩
    cases k
    exact (H.pushout.eq_iff ..).2 ⟨b, (secondCorner_red K G D d J b 0).trans (congrArg J.i h),
        Sum.inr_injective k⟩
  intro x; rcases H.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  · rcases J.pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
    exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨inl x, rfl⟩
  exact Or.inr ⟨inr x, rfl⟩

def totalPairing (S T : OpenManifold n) :=
  ((capPairing S T).sum (BoundaryPairing.none T)).thenPair (BoundaryPairing.double T)

private def totalReindex (S T : OpenManifold n) :
    ((S.sum (OpenManifold.empty n)).sum T).atlas.Diffeo (S.sum T).atlas := by
  let j : (S.X ⊕ Empty) ⊕ T.X ≃ S.X ⊕ T.X :=
    Equiv.sumCongr (Equiv.sumEmpty S.X Empty) (Equiv.refl T.X)
  exact IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum
      (S.atlas.sum (OpenManifold.empty n).atlas) T.atlas _ (f := j)
    (SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.localDiffeo_inl _ _) (fun x : Empty => x.elim)) (SmoothStructure.localDiffeo_inr _ _)) j.bijective

omit H in
omit [CompactSpace S.X] [CompactSpace T.X] in
lemma totalPairing_compatible :
    (totalPairing S T).Compatible (double (S.sum T)) sumAssoc (totalReindex S T)
      (reflDiffeo _) := by
  constructor
  · rintro ((a|a)|a); exact Or.inl ⟨rfl,rfl⟩; exact a.elim; exact Or.inl ⟨rfl,rfl⟩
  exact isEmptyElim

private def sewnBoundaryMap := Sum.elim H.p H.q

private abbrev lastGluing :
    SmoothGluing (capManifold Q C |>.sum Fp) (double T)
      (CollaredManifold.ofBoundaryless H.boundaryManifold.atlas) (Sum.elim H.p H.q) :=
 doubleGluing (capManifold Q C) Fp H.boundaryManifold.atlas (CollarGluing.smooth_gluedAtlas
     ⟨H.p, H.q, H.boundaryPushout⟩)

private def sumBoundaryMap : W ⊕ V ⊕ T' → U' :=
  sewnBoundaryMap K G D d J R2 H ∘ Sum.map (toCap Q C) id ∘ (Equiv.sumAssoc ..).symm

private def sumGluing :
    SmoothGluing (C.sum (Q.sum Fp)) (double (S.sum T))
      (CollaredManifold.ofBoundaryless H.boundaryManifold.atlas)
   (sumBoundaryMap K G D d J R2 H) := totalPairing_compatible.flip.transfer
     sumAssoc_preservesCollar.symm
    (((capPairing S T).quotientGluing (C.sum Q) |>.sum (identityGluing Fp)).comp
        (lastGluing K G D d J R2 H)) (CollaredManifold.PreservesCollar.refl _)

protected def boundaryCut : CollarGluing C.collar (Q.sum Fp).collar U' :=
  BoundaryPairing.collarGluing (sumGluing K G D d J R2 H)

def combined : CornerGluing K.toCornerCollars (R.sum R2).toCornerCollars U U' :=
  ⟨ _, _, _, _, isPushout K G D d J R2 H, (SuccessiveGluing.boundaryCut K G D d J R2 H).pushout ⟩

private lemma collar_base (x : W) (v) :
    (combined K G D d J R2 H).boundary.map ((combined K G D d J R2 H).p x, v)
    = H.boundary.map ((combined K G D d J R2 H).p x, v) := by
  apply Eq.trans ((combined K G D d J R2 H).collarMap_left x v)
  exact Eq.trans (Eq.symm (congrArg H.i (secondCorner_blue_left K G D d J x v)))
    (H.collarMap_left (toCap Q C (inl x)) v).symm

private lemma collar_first (x : V) (v) :
    (combined K G D d J R2 H).boundary.map ((combined K G D d J R2 H).q (inl x), v)
    = H.boundary.map ((combined K G D d J R2 H).q (inl x), v) := by
  apply Eq.trans ((combined K G D d J R2 H).collarMap_right (inl x) v)
  exact Eq.trans (Eq.symm (congrArg H.i (secondCorner_blue_right K G D d J x v)))
    (H.collarMap_left (toCap Q C (inr x)) v).symm

private lemma collar_second (x : T') (v) :
    (combined K G D d J R2 H).boundary.map ((combined K G D d J R2 H).q (inr x), v)
    = H.boundary.map ((combined K G D d J R2 H).q (inr x), v) :=
  ((combined K G D d J R2 H).collarMap_right (inr x) v).trans (H.collarMap_right x v).symm

lemma combined_collar (x t) :
    (combined K G D d J R2 H).boundary.map (x, t) = H.boundary.map (x, t) := by
  obtain ⟨x,rfl⟩|⟨x|x,rfl⟩ := (combined K G D d J R2 H).boundaryPushout.onto x
  · exact collar_base ..
  · exact collar_first ..
  exact collar_second ..

private lemma combined_seam_left (x : A.inner.domain.X) (t : Band) :
    (combined K G D d J R2 H).seamMap (inl x, t) = H.i (J.seamMap (x, t)) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · erw [CornerGluing.seamMap_right, J.seamMap_right]; rfl
  erw [CornerGluing.seamMap_left, J.seamMap_left]; exact congrArg H.i (congrArg J.i (splitCorner_red ..).symm)

private lemma combined_seam_right (x : B.inner.domain.X) (t : Band) :
    (combined K G D d J R2 H).seamMap (inr x, t) = H.seamMap (x, t) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · erw [CornerGluing.seamMap_right, H.seamMap_right]; rfl
  erw [CornerGluing.seamMap_left, H.seamMap_left]; exact congrArg H.i (secondCorner_red ..).symm

lemma mem_combined_interior (x) :
    x ∈ (combined K G D d J R2 H).interiorSet ↔ x ∈ H.interiorSet := by
  change x ∉ range _ ↔ _
  rw [show (combined K G D d J R2 H).boundary.boundary = H.boundary.boundary from funext fun x => combined_collar ..]; rfl

lemma combined_inner_local :
    ∃ s : (combined K G D d J R2 H).interiorManifold.X → H.interiorManifold.X,
    Function.Bijective s ∧ (∀ x : (combined K G D d J R2 H).interiorSet, (s x).val = x.val) ∧
      (combined K G D d J R2 H).interiorManifold.atlas.LocalDiffeo H.interiorManifold.atlas s := by
  let U : ↥(combined K G D d J R2 H).interiorSet ≃ₜ H.interiorSet :=
    Homeomorph.setCongr (show _ from Set.ext fun x => mem_combined_interior K G D d J R2 H x)
  refine ⟨U, U.bijective, fun _ => rfl, fun x => ?_⟩
  let Dk := H.seamAtlas.local_left
  let Gk := H.seamAtlas.local_right
  let Λ := J.seamAtlas.local_left
  have Ω := (combined K G D d J R2 H).seamAtlas
  obtain ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ := Ω.covers x
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (Ω.local_left x);
    erw [show U ∘ (combined K G D d J R2 H).leftPatch.f = H.leftPatch.f ∘
        J.leftPatch.f from funext fun x => Subtype.ext rfl]
    exact SmoothStructure.LocalDiffeo.comp Λ Dk _
  · let k := Sum.elim (H.leftPatch.f ∘ J.rightPatch.f) H.rightPatch.f
    apply SmoothStructure.LocalDiffeoAt.cancel_right (Ω.local_right x)
    rw [show U ∘ (combined K G D d J R2 H).rightPatch.f = k from funext fun x => by
       rcases x with x|x <;> exact Subtype.ext rfl]
    exact SmoothStructure.localDiffeo_of_sum R.inner.domain.atlas R2.inner.domain.atlas
      H.seamAtlas.atlas (f := k) (SmoothStructure.LocalDiffeo.comp J.seamAtlas.local_right Dk) Gk _
  apply SmoothStructure.LocalDiffeoAt.cancel_right (Ω.local_middle x)
  let s : (A.inner.domain.X ⊕ B.inner.domain.X) × Band → H.interiorSet :=
     Sum.elim (H.leftPatch.f ∘ J.seamPatch.f) H.seamPatch.f ∘ Homeomorph.sumProdDistrib
  rw [show U ∘ (combined K G D d J R2 H).seamPatch.f = s from funext fun ⟨v, t⟩ => by
    rcases v with v|v
    exact Subtype.ext (combined_seam_left K G D d J R2 H ..); exact Subtype.ext (combined_seam_right K G D d J R2 H ..)]
  exact SmoothStructure.localDiffeo_of_sum_prod A.inner.domain.atlas B.inner.domain.atlas bandAtlas
    s
    (SmoothStructure.LocalDiffeo.comp J.seamAtlas.local_middle Dk) H.seamAtlas.local_middle _

theorem combined_preservesCollar :
    ∃ a : (combined K G D d J R2 H).boundaryManifold.atlas.Diffeo H.boundaryManifold.atlas,
    (⇑a) = id ∧ (combined K G D d J R2 H).gluedManifold.PreservesCollar H.gluedManifold a
      (Homeomorph.refl _) := by
  obtain ⟨s, _, ψ, I⟩ := combined_inner_local K G D d J R2 H
  exact CollaredManifold.exists_boundaryDiffeo (f := Homeomorph.refl _)
    (P := (combined K G D d J R2 H).gluedManifold) (Q := H.gluedManifold)
    (fun x t => combined_collar K G D d J R2 H x t) surjective_id (g := s) (fun x => (ψ x).symm) I

end

end OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

namespace OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Filter
open Sum (inl inr)
open scoped ContDiff
open BoundaryPairing (SmoothGluing reflDiffeo)
open PartialGluing
noncomputable section
variable {n : ℕ} {S T : OpenManifold n} {M W X Y Z V N L Y₀ : Type}
 [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
 [TopologicalSpace V] [TopologicalSpace Z] [TopologicalSpace Y₀]
variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {Q : CollaredManifold V S}
  {C : CollaredManifold W (S.sum T)} (K : Corner M (A.sum B) C)
  {R : Corner N A Q}
variable (G : CollarGluing (A.sum B).collar C.collar Z) {I : SmoothStructure Z (n+1)}
  (D : G.Smooth I)
variable [T2Space X] [T2Space Y] [T2Space W]
  [CompactSpace S.X] [CompactSpace T.X]
variable (d : Rounding.CornerMap) (J : CornerGluing (firstCorner K G D d).toCornerCollars
    R.toCornerCollars L Y₀)
  {T' : Type} [TopologicalSpace T'] {Fp : CollaredManifold T' T}
variable {M' U U' : Type} [TopologicalSpace M'] [TopologicalSpace U] [TopologicalSpace U']
variable (R2 : Corner M' B Fp)
variable [T2Space V]
variable (H : CornerGluing (secondCorner K G D d J).toCornerCollars R2.toCornerCollars U U')

protected def sumComm (S T : OpenManifold n) : (S.sum T).atlas.Diffeo (T.sum S).atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (SmoothStructure.localDiffeo_of_sum _ _ _
      (f := Sum.swap)
    (SmoothStructure.localDiffeo_inr T.atlas S.atlas) (SmoothStructure.localDiffeo_inl T.atlas S.atlas)) (Equiv.sumComm S.X T.X).bijective

omit [T2Space X] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
lemma sumComm_preservesCollar :
    (A.sum B).PreservesCollar (B.sum A) (SuccessiveGluing.sumComm S T)
      (Homeomorph.sumComm X Y) := by
  refine CollaredManifold.PreservesCollar.certify (g := Sum.swap) ?_ ?_
    (SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.localDiffeo_inr B.inner.domain.atlas
        A.inner.domain.atlas) (SmoothStructure.localDiffeo_inl B.inner.domain.atlas
        A.inner.domain.atlas))
  · rintro (x|x) t <;> rfl
  rintro (x|x) <;> rfl

variable (C) in
/-- New blue body, same height permutation. -/
def swapBoundary : CollaredManifold W (T.sum S) :=
  C.transfer (SuccessiveGluing.sumComm S T) (Homeomorph.refl _)

def swapCorner : Corner M (B.sum A) (swapBoundary C) :=
  K.changeFaces sumComm_preservesCollar.symm (CollaredManifold.transfer_preservesCollar ..).symm

include D in
private def swappedGluing :
    SmoothGluing ((B.sum A).sum (swapBoundary C)) (BoundaryPairing.double _)
      (CollaredManifold.ofBoundaryless I) (Sum.elim G.i G.j ∘ Sum.map Sum.swap id) := by
    let H := (SuccessiveGluing.sumComm S T).symm
    let e := SmoothStructure.sumCongr _ _ H H
    let K' := (Homeomorph.sumComm Y X).sumCongr (Homeomorph.refl W)
    have T98 :
        (BoundaryPairing.double (T.sum S)).Compatible (BoundaryPairing.double (S.sum T)) e H
          (reflDiffeo _) :=
      ⟨fun x => Or.inl ⟨rfl, rfl⟩, fun x => x.elim⟩
    exact T98.transfer (sumComm_preservesCollar.symm.sum
        (CollaredManifold.transfer_preservesCollar C (SuccessiveGluing.sumComm S T)
          (Homeomorph.refl _)).symm)
      (BoundaryPairing.doubleGluing _ _ I D) (CollaredManifold.PreservesCollar.refl _)

def swappedCut := BoundaryPairing.collarGluing (swappedGluing G D)

omit [T2Space X] [T2Space Y] [T2Space W] [CompactSpace S.X] [CompactSpace T.X] in
lemma swappedCut_smooth : (swappedCut G D).Smooth I := BoundaryPairing.collarGluing_smooth _

omit [T2Space X] [T2Space Y] [T2Space W] [CompactSpace S.X] [CompactSpace T.X] in

/-- Over all seams the boundary faces agree and metrics are preserved after swapping. -/
lemma swapCorner_preservesGerms :
    K.PreservesFaceGerms (swapCorner K) (sumComm_preservesCollar (A := A) (B := B)).preservesGerm
      (CollaredManifold.transfer_preservesCollar C (SuccessiveGluing.sumComm S T)
        (Homeomorph.refl _)).preservesGerm (Homeomorph.refl _) := by
  refine ⟨Eventually.of_forall ?_, Eventually.of_forall ?_, Diffeomorph.refl .., ?_⟩
  · rintro t (x|x) <;> rfl
  · rintro t x; rfl
  intro x; rfl

omit [T2Space X] [T2Space Y] [CompactSpace S.X] [CompactSpace T.X] in
omit [T2Space V] in
lemma sumComm_preservesGerms :
    (R.sum R2).PreservesFaceGerms (R2.sum R) (sumComm_preservesCollar (A := A)
        (B := B)).preservesGerm (sumComm_preservesCollar (A := Q) (B := Fp)).preservesGerm
      (Homeomorph.sumComm N M') := by
  refine ⟨Eventually.of_forall ?_, Eventually.of_forall ?_, ?_⟩
  · rintro t (x|x) <;> rfl
  · rintro t (x|x) <;> rfl
  exact ⟨SuccessiveGluing.sumComm R.inner.domain R2.inner.domain,by rintro (x|x) <;> rfl⟩

variable [T2Space T']
variable {L' Y₁ U₂ U₃ : Type} [TopologicalSpace L'] [TopologicalSpace Y₁]
 [TopologicalSpace U₂] [TopologicalSpace U₃]
variable (I' : CornerGluing (firstCorner (swapCorner K) (swappedCut G D)
      (swappedCut_smooth G D) d).toCornerCollars R2.toCornerCollars L' Y₁)
variable (J' : CornerGluing (secondCorner (swapCorner K) (swappedCut G D)
      (swappedCut_smooth G D) d I').toCornerCollars R.toCornerCollars U₂ U₃)

def swapHomeomorph := GlueMaps.homeomorph (combined K G D d J R2 H)
                 (combined (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) d I' R J')
                 (swapCorner_preservesGerms K) (sumComm_preservesGerms R2)

protected abbrev swapBoundaryDiffeo := GlueMaps.boundaryDiffeo (combined K G D d J R2 H)
                 (combined (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) d I' R J')
                   (l := (sumComm_preservesCollar (A := Q) (B := Fp)).preservesGerm)
                   (k := (CollaredManifold.transfer_preservesCollar C (SuccessiveGluing.sumComm S T)
                       _).preservesGerm)

lemma swap_base (x : M) : swapHomeomorph K G D d J R2 H I' J' (H.i (J.i x)) = J'.i (I'.i x) :=
  GlueMaps.homeomorph_left ..

lemma swap_left (x : N) : swapHomeomorph K G D d J R2 H I' J' (H.i (J.j x)) = J'.j x :=
  GlueMaps.homeomorph_right (combined K G D d J R2 H) _ _ _ (inl x)

lemma swap_right (x : M') : swapHomeomorph K G D d J R2 H I' J' (H.j x) = J'.i (I'.j x) :=
  GlueMaps.homeomorph_right (combined K G D d J R2 H) _ _ _ (inr x)

private theorem swapCombined_preservesCollar :
    (combined K G D d J R2 H).gluedManifold.PreservesCollar (combined (swapCorner K)
        (swappedCut G D) (swappedCut_smooth G D) d I' R J').gluedManifold
      (SuccessiveGluing.swapBoundaryDiffeo K G D d J R2 H I' J')
      (swapHomeomorph K G D d J R2 H I' J') := by
  have F :=
    GlueMaps.preservesGerm (combined K G D d J R2 H) (combined (swapCorner K) (swappedCut G D)
        (swappedCut_smooth G D) d I' R J') (swapCorner_preservesGerms K) (sumComm_preservesGerms R2)
  refine ⟨?_, F.exists_innerDiffeo⟩
  rintro x t
  let F0 := combined K G D d J R2 H
  let F1 := combined (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) d I' R J'
  let h := swapHomeomorph K G D d J R2 H I' J'
  let k := SuccessiveGluing.swapBoundaryDiffeo K G D d J R2 H I' J'
  change h (F0.collarMap (x, t)) = F1.collarMap (k x, t)
  obtain ⟨x,rfl⟩|⟨x|x,rfl⟩ := F0.boundaryPushout.onto x
  · rw [F0.collarMap_left, show k (F0.p x) = F1.p x from GlueMaps.boundaryDiffeo_left ..,
        F1.collarMap_left]
    exact GlueMaps.homeomorph_left ..
  · rw [F0.collarMap_right, show k (F0.q (inl x)) =
        F1.q (inr x) from GlueMaps.boundaryDiffeo_right .., F1.collarMap_right]
    exact GlueMaps.homeomorph_right F0 F1 (swapCorner_preservesGerms K) (sumComm_preservesGerms R2)
      ((R.sum R2).blue.map (inl x, t))
  rw [F0.collarMap_right, show k (F0.q (inr x)) =
      F1.q (inl x) from GlueMaps.boundaryDiffeo_right .., F1.collarMap_right]
  exact GlueMaps.homeomorph_right F0 F1 (swapCorner_preservesGerms K) (sumComm_preservesGerms R2)
    ((R.sum R2).blue.map (inr x, t))

/-- Change order of sewing two disjoint red faces of the `Corner K`. -/
theorem swap_preservesCollar : ∃ e : H.boundaryManifold.atlas.Diffeo J'.boundaryManifold.atlas,
    H.gluedManifold.PreservesCollar J'.gluedManifold e (swapHomeomorph K G D d J R2 H I' J') := by
  obtain ⟨x, -, HX⟩ := combined_preservesCollar K G D d J R2 H
  obtain ⟨y, -, HS⟩ :=
    combined_preservesCollar (swapCorner K) (swappedCut G D) (swappedCut_smooth G D) d I' R J'
  exact ⟨(x.symm.trans (SuccessiveGluing.swapBoundaryDiffeo ..)).trans y,
      (HX.symm.trans (swapCombined_preservesCollar K G D d J R2 H I' J')).trans HS⟩

end

end OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

namespace OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Filter
open Sum (inl inr)
open scoped ContDiff
open BoundaryPairing (SmoothGluing reflDiffeo)
open PartialGluing
noncomputable section
variable {n : ℕ} {S T : OpenManifold n} {M W X Y Z V N L Y₀ : Type}
 [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace L]
 [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
 [TopologicalSpace V] [TopologicalSpace Z] [TopologicalSpace Y₀]
variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {Q : CollaredManifold V S}
  {C : CollaredManifold W (S.sum T)} (K : Corner M (A.sum B) C)
  {R : Corner N A Q}
variable (G : CollarGluing (A.sum B).collar C.collar Z) {I : SmoothStructure Z (n+1)}
  (D : G.Smooth I)
variable [T2Space X] [T2Space Y] [T2Space W]
  [CompactSpace S.X] [CompactSpace T.X]
variable (d : Rounding.CornerMap) (J : CornerGluing (firstCorner K G D d).toCornerCollars
    R.toCornerCollars L Y₀)
  {T' : Type} [TopologicalSpace T'] {Fp : CollaredManifold T' T}
variable {M' U U' : Type} [TopologicalSpace M'] [TopologicalSpace U] [TopologicalSpace U']
variable (R2 : Corner M' B Fp)
variable [T2Space V]
variable (H : CornerGluing (secondCorner K G D d J).toCornerCollars R2.toCornerCollars U U')

omit [T2Space X] [T2Space Y] [T2Space W] [CompactSpace S.X] [CompactSpace T.X] in
lemma swappedCut_tube (x : S.X⊕T.X) (t) :
    (swappedCut G D).tube ((SuccessiveGluing.sumComm S T) x, t) = G.tube (x, t) := by
 rcases Band.pos_or_neg t with ⟨v,rfl⟩|⟨v,rfl⟩
 · erw [(swappedCut G D).tube_pos, G.tube_pos]
   have k :=
     congrArg G.j ((CollaredManifold.transfer_preservesCollar C (SuccessiveGluing.sumComm S T)
           (Homeomorph.refl _)).map_collar x v)
   exact k.symm
 erw [(swappedCut G D).tube_neg, G.tube_neg];
 rcases x with x|x <;> rfl

lemma swap_formula : let Ψ := G.roundCorner d K _ D
    let Ψ' := (swappedCut G D).roundCorner d (swapCorner K) _ (swappedCut_smooth ..)
    Ψ.PreservesCollar Ψ' (reflDiffeo _) (Homeomorph.refl _) := by
 intro l χ
 refine ⟨fun x t => ?_, Diffeomorph.refl .., fun _ => rfl⟩
 obtain ⟨v,E⟩|⟨v,E⟩ := G.tiles_cover d (x,t)
 · let x' := Sum.swap v.1
   change G.rounding d K _ = (swappedCut G D).rounding d (swapCorner K) (x, t); rw [← E, G.rounding_red]
   let k : CollarGluing.tile (swappedCut G D) d (Sum.swap v.1, v.2) = G.tile d v := CollarGluing.map_tile G d (swappedCut G D) (sumComm_preservesCollar (A := A) (B := B)) id (fun x => by cases x<;>rfl) (fun a t => (swappedCut_tube G D a t).symm) _
   rw [← k, CollarGluing.rounding_red]
   rcases v with ⟨x|x,s⟩ <;> rfl
 change G.rounding d K _ = (swappedCut G D).rounding d (swapCorner K) (x, t); rw [← E, G.rounding_blue]
 let k : CollarGluing.tile (swappedCut G D).swap d.flip v = G.swap.tile d.flip v :=
    CollarGluing.map_tile G.swap d.flip (swappedCut G D).swap (CollaredManifold.transfer_preservesCollar C _ _) id (fun _ => rfl)
      (fun a t => by erw [G.tube_swap, (swappedCut G D).tube_swap, swappedCut_tube]; rfl) _
 erw [← k, CollarGluing.rounding_blue]; rfl

end

end OAI.Geometry.Manifold.Gluing.Corner.SuccessiveGluing

/-! ## Symmetry in `CornerGluing` witness -/

namespace OAI.Geometry.Manifold.Gluing.CornerGluing

open Function Set _root_.Topology TopologicalSpace Filter _root_.Manifold
open Sum (inl inr)
open scoped ContDiff
noncomputable section
variable {X W N V V' Y Z : Type} [TopologicalSpace X] [TopologicalSpace W]
 [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace N] [TopologicalSpace V]
   [TopologicalSpace V']
 {n : ℕ} {T : OpenManifold n}
 {P : CollaredManifold X T} {Q : CollaredManifold Y T} {R : CollaredManifold Z T}
 {L : Corner V P Q} {L' : Corner V' P R}
variable (F : CornerGluing L.toCornerCollars L'.toCornerCollars W N)

lemma swap_collarMap (x t) : F.swap.collarMap (x, t) = F.collarMap (x, t) := by
 obtain ⟨x,rfl⟩|⟨x,rfl⟩ := F.boundaryPushout.onto x
 exact (F.swap.collarMap_right x t).trans (F.collarMap_left x t).symm; exact (F.swap.collarMap_left x t).trans (F.collarMap_right x t).symm

private lemma swap_seamMap (x : P.inner.domain.X × Band) :
    F.swap.seamMap x = F.seamMap (x.1, Band.reflect x.2) := by
 rcases x with ⟨x,t⟩; rcases Band.pos_or_neg t with ⟨u,rfl⟩|⟨u,rfl⟩
 · dsimp only; rw [F.swap.seamMap_right, Rounding.Band.flip_pos, F.seamMap_left]
 · dsimp only; rw [F.swap.seamMap_left, Rounding.Band.flip_neg, F.seamMap_right]

private def swapInteriorEquiv : F.swap.interiorSet ≃ F.interiorSet := Equiv.subtypeEquivProp <| by
 ext x
 change (_ ∉ range F.swap.boundary.boundary) ↔ _ ∉ _
 rw [show F.swap.boundary.boundary = F.boundary.boundary from funext fun x => swap_collarMap ..]

lemma swap_preservesCollar :
    ∃ e : F.swap.boundaryManifold.atlas.Diffeo F.boundaryManifold.atlas, (⇑e) = id ∧
    F.swap.gluedManifold.PreservesCollar F.gluedManifold e (Homeomorph.refl _) := by
  refine CollaredManifold.exists_boundaryDiffeo (f := Homeomorph.refl _) (P := F.swap.gluedManifold)
    (Q := F.gluedManifold) (fun x t => F.swap_collarMap ..) surjective_id
    (g := (swapInteriorEquiv F)) ?_ ?_
  · exact fun _ => rfl
  intro x
  change F.swap.seamAtlas.atlas.LocalDiffeoAt F.seamAtlas.atlas _ _
  rcases F.swap.seamAtlas.covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (F.swap.seamAtlas.local_left x)
    erw [show swapInteriorEquiv F ∘ F.swap.leftPatch.f = F.rightPatch.f from funext
        fun x => Subtype.ext rfl]
    exact F.seamAtlas.local_right _
  · apply SmoothStructure.LocalDiffeoAt.cancel_right (F.swap.seamAtlas.local_right x)
    erw [show swapInteriorEquiv F ∘ F.swap.rightPatch.f = F.leftPatch.f from funext
        fun x => Subtype.ext rfl]
    exact F.seamAtlas.local_left _
  apply SmoothStructure.LocalDiffeoAt.cancel_right (F.swap.seamAtlas.local_middle x)
  erw [show swapInteriorEquiv F ∘ F.swap.seamPatch.f = F.seamPatch.f ∘
      Prod.map id Band.reflect from funext fun x => Subtype.ext (swap_seamMap ..)]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
      P.inner.domain.atlas.id_local reflection.isLocalDiffeomorph) F.seamAtlas.local_middle _

end

end OAI.Geometry.Manifold.Gluing.CornerGluing
