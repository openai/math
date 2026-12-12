import OAI.Geometry.Manifold.Gluing.CollarRescaling
import OAI.Geometry.Manifold.Gluing.CylinderInsertion

/-!
Gluing one component of a split face leaves a corner along the other component. The construction
also describes capping a collared cylinder.
-/

/-! ## Select a face when cornered along disjoint sum of several faces -/

namespace OAI.Geometry.Manifold.Gluing.Corner.PartialGluing

open Set Function _root_.Topology TopologicalSpace _root_.Manifold Rounding
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open BoundaryPairing (SmoothGluing reflDiffeo)
variable {n : ℕ} {S T U : OpenManifold n}

lemma sumAssoc_local {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
 (A : SmoothStructure X n) (B : SmoothStructure Y n) (C : SmoothStructure Z n) :
    ((A.sum B).sum C).LocalDiffeo (A.sum (B.sum C)) (Equiv.sumAssoc X Y Z) :=
  SmoothStructure.localDiffeo_of_sum (A.sum B) C _ (SmoothStructure.localDiffeo_of_sum A B _
      (SmoothStructure.localDiffeo_inl A _) (SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.localDiffeo_inl B C) (SmoothStructure.localDiffeo_inr A _)))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr B C)
        (SmoothStructure.localDiffeo_inr _ _))

def sumAssoc {S T U : OpenManifold n} : ((S.sum T).sum U).atlas.Diffeo (S.sum (T.sum U)).atlas :=
 IsLocalDiffeomorph.diffeomorphOfBijective (sumAssoc_local S.atlas T.atlas U.atlas)
   (Equiv.sumAssoc ..).bijective

variable {X Y Z W : Type} [TopologicalSpace X] [ TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

lemma sumAssoc_preservesCollar {A : CollaredManifold X S} {B : CollaredManifold Y T}
    {C : CollaredManifold Z U} :
 ((A.sum B).sum C).PreservesCollar (A.sum (B.sum C)) sumAssoc (Homeomorph.sumAssoc X Y Z) := by
 apply CollaredManifold.PreservesCollar.certify (g := Equiv.sumAssoc ..) ?_ ?_
   (sumAssoc_local A.inner.domain.atlas B.inner.domain.atlas C.inner.domain.atlas)
 · rintro ((x|x)|x) t <;> rfl
 · rintro ((x|x)|x) <;> rfl

variable (S T)

def pairing : BoundaryPairing (T.sum (S.sum T)) T S :=
  BoundaryPairing.ofEmbeddings inl (inr ∘ inr) (inr ∘ inl)
  (SmoothStructure.localDiffeo_inl _ _) (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.localDiffeo_inr _ _) (SmoothStructure.localDiffeo_inr _ _))
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl _ _)
      (SmoothStructure.localDiffeo_inr _ _))
  Sum.inl_injective (Sum.inr_injective.comp Sum.inr_injective)
    (Sum.inr_injective.comp Sum.inl_injective)
  (fun x y e => Sum.inl_ne_inr e) (fun x y e => Sum.inl_ne_inr e) (fun x y e => Sum.inl_ne_inr
      (Sum.inr_injective e.symm)) (by
    rintro (v|(v|v)); exact Or.inl ⟨v,rfl⟩; exact Or.inr (Or.inr ⟨v,rfl⟩); exact Or.inr (Or.inl ⟨v,rfl⟩))

def partialPairing := (BoundaryPairing.none S).sum (pairing S T)

def compositePairing := ((partialPairing S T)).thenPair (BoundaryPairing.double S)

variable {S T}

private lemma reindex_local (S T : OpenManifold n) :
    ((OpenManifold.empty n |>.sum T).sum S).atlas.LocalDiffeo (S.sum T).atlas
      (f := Sum.elim (Sum.elim Empty.elim inr) inl) :=
  SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.localDiffeo_of_sum _ _ _
      (fun x => x.elim) (SmoothStructure.localDiffeo_inr _ _)) (SmoothStructure.localDiffeo_inl _ _)

private def reindex (S T : OpenManifold n) :
    ((OpenManifold.empty n |>.sum T).sum S).atlas.Diffeo (S.sum T).atlas := by
  refine IsLocalDiffeomorph.diffeomorphOfBijective (reindex_local S T) ⟨?_, ?_⟩
  · rintro ((x|y)|w) ((x'|y')|w') e <;> first
    | exact x.elim | exact x'.elim | exact congrArg inr (Sum.inl_injective e)
    | exact congrArg (inl ∘ inr) (Sum.inr_injective e)
    | cases e
  rintro (x|x)
  exact ⟨inr x, rfl⟩
  exact ⟨inl (inr x), rfl⟩

variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {C : CollaredManifold Z (S.sum T)}

lemma compatible :
    (BoundaryPairing.double (S.sum T)).Compatible (compositePairing S T) sumAssoc (reindex S T).symm
      (reflDiffeo _) := by
 constructor
 · intro x; obtain ⟨x, rfl⟩ := (reindex S T).surjective x
   apply Or.inl
   constructor
   all_goals
     simp [← Diffeomorph.coe_toEquiv]
     obtain (x|x)|x := x
     exact x.elim
     all_goals rfl
 intro x; exact x.elim

variable {Y₀ : SmoothStructure W (n+1)} (G : CollarGluing (A.sum B).collar C.collar W)
  (D : G.Smooth Y₀)

abbrev Remainder (B : CollaredManifold Y T) (C : CollaredManifold Z (S.sum T)) :=
  ((pairing S T).collars (B.sum C)).embeddings.Glued

abbrev toRemainder (B : CollaredManifold Y T) (C : CollaredManifold Z (S.sum T)) :=
  ((pairing S T).collars (B.sum C)).embeddings.projection

def remainderManifold (B : CollaredManifold Y T) (C : CollaredManifold Z (S.sum T)) :
    CollaredManifold (Remainder B C) S :=
  (pairing S T).quotientManifold (B.sum C)

def partialGluing :
    SmoothGluing (A.sum (B.sum C)) ((partialPairing S T)) (A.sum (remainderManifold B C))
      (Sum.map id (toRemainder B C)) :=
  (BoundaryPairing.identityGluing _).sum ((pairing S T).quotientGluing _)

def totalMap := Sum.elim (G.i ∘ inl) (Sum.elim (G.i ∘ inr) G.j)

def totalGluing :
    SmoothGluing (A.sum (B.sum C)) (compositePairing S T) (CollaredManifold.ofBoundaryless Y₀)
      (totalMap G) := by
 let d :=
   (compatible (S := S) (T := T)).flip.transfer sumAssoc_preservesCollar.symm
     (BoundaryPairing.doubleGluing _ _ _ D) (CollaredManifold.PreservesCollar.refl _)
 convert d using 1
 funext x; rcases x with x|(x|x) <;> rfl

def factorMap : X ⊕ Remainder B C → W := partialGluing.factorMap (totalGluing G D)

def factorGluing :
    SmoothGluing (A.sum (remainderManifold B C)) (BoundaryPairing.double S)
      (CollaredManifold.ofBoundaryless Y₀) (factorMap G D) :=
  partialGluing.factorGluing (totalGluing G D)

def remainingCut : CollarGluing A.collar (remainderManifold B C).collar W :=
  BoundaryPairing.collarGluing (factorGluing G D)

lemma remainingCut_smooth : (remainingCut G D).Smooth Y₀ := BoundaryPairing.collarGluing_smooth _

lemma factorMap_apply (v : X ⊕ Y ⊕ Z) :
    factorMap G D (Sum.map id (toRemainder B C) v) = totalMap G v :=
  SmoothGluing.factorMap_apply ..

lemma remainingCut_left (x : X) : (remainingCut G D).i x = G.i (inl x) :=
  factorMap_apply G D (inl x)

lemma remainingCut_middle (x : Y) : (remainingCut G D).j (toRemainder B C (inl x)) = G.i (inr x) :=
  factorMap_apply G D (inr (inl x))

lemma remainingCut_right (x : Z) : (remainingCut G D).j (toRemainder B C (inr x)) = G.j x :=
  factorMap_apply G D (inr (inr x))

lemma remainder_collar (u : S.X) (t : Half) :
    (remainderManifold B C).collar.map (u, t) = toRemainder B C (inr (C.collar.map (inl u, t))) :=
  ((pairing S T).quotientGluing (B.sum C)).map_freeCollar _

lemma remainingCut_tube (a : S.X) (u : Gluing.Band) :
    (remainingCut G D).tube (a, u) = G.tube (inl a, u) := by
  rcases Band.pos_or_neg u with ⟨s,rfl⟩|⟨s,rfl⟩
  · erw [CollarGluing.tube_pos, CollarGluing.tube_pos, remainder_collar, remainingCut_right]
  erw [CollarGluing.tube_neg, CollarGluing.tube_neg]; exact remainingCut_left ..

variable (M : Type) [TopologicalSpace M] [T2Space X] [T2Space Y] [T2Space Z]
  [CompactSpace S.X] [CompactSpace T.X]

instance : T2Space (Remainder B C) := ((pairing S T).quotientGluing (B.sum C)).model.hausdorff

instance : CompactSpace (S.sum T).X := inferInstanceAs (CompactSpace (S.X ⊕ T.X))

variable {M} (P : Corner M (A.sum B) C) (L : CornerMap)

def splitCorner : Corner M A (remainderManifold B C) :=
  (remainingCut G D).splitCorner L (G.roundCorner L P _ D) (remainingCut_smooth G D)

omit [T2Space X] [T2Space Y] [T2Space Z] [CompactSpace S.X] [CompactSpace T.X] in
lemma remainingCut_tile (x : X) (t : Half) :
    CollarGluing.tile (remainingCut G D) L (x, t) = CollarGluing.tile G L (inl x, t) := by
  by_cases k : x ∈ range A.collar.map
  · obtain ⟨⟨u, v⟩, rfl⟩ := k
    erw [show (inl ((A.collar.map) (u, v))) = _ from
      (show inl (A.collar.map (u, v)) = (A.sum B).collar.map (inl u, v) from rfl), CollarGluing.tile_collar, CollarGluing.tile_collar, remainingCut_tube]
  rw [CollarGluing.tile_off _ _ x t k, CollarGluing.tile_off, remainingCut_left]
  exact (fun ⟨⟨u,v⟩,e⟩ => match u with
    | inl u => k ⟨_,Sum.inl_injective e⟩
    | inr u => Sum.inl_ne_inr e.symm)
/-- Exact all-height equation on the retained face. -/
lemma splitCorner_red (x : X) (t : Half) :
    (splitCorner G D P L).red.map (x, t) = P.red.map (inl x, t) := by
  change G.rounding L P ((remainingCut G D).tile L (x, t)) = _
  rw [remainingCut_tile]; exact CollarGluing.rounding_red ..

end

end OAI.Geometry.Manifold.Gluing.Corner.PartialGluing

namespace OAI.Geometry.Manifold.Gluing.Corner.PartialGluing

open Set Function _root_.Topology TopologicalSpace _root_.Manifold Rounding
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open BoundaryPairing (SmoothGluing reflDiffeo)
variable {n : ℕ} {S T : OpenManifold n} {X Y Z W : Type} [TopologicalSpace X] [ TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {A : CollaredManifold X S} {B : CollaredManifold Y T} {C : CollaredManifold Z (S.sum T)}
variable {I : SmoothStructure W (n+1)} (G : CollarGluing (A.sum B).collar C.collar W)
  (D : G.Smooth I)

private lemma freeCollar_injective (x : Z) (a t) (H : toRemainder B C (inr x) =
      (remainderManifold B C).collar.map (a, t)) :
    x = C.collar.map (inl a, t) := by
  have h := (((pairing S T).quotientGluing (B.sum C))).model
  rw [remainder_collar] at H
  apply Sum.inr_injective (α := Y)

  exact (h.injective_off_seam ((pairing S T).freeCollar_not_seams (B.sum C) (a, t)) H.symm).symm

private lemma middle_not_freeCollar (x : Y) :
    toRemainder B C (inl x) ∉ range (remainderManifold B C).collar.map := by
  rintro ⟨⟨a, t⟩, H⟩
  rw [remainder_collar] at H
  exact Sum.inl_ne_inr ((((pairing S T).quotientGluing (B.sum C))).model.injective_off_seam
      ((pairing S T).freeCollar_not_seams (B.sum C) (a, t)) H).symm

variable {M : Type} [TopologicalSpace M] [T2Space X] [T2Space Y] [T2Space Z]
  [CompactSpace S.X] [CompactSpace T.X]
variable (P : Corner M (A.sum B) C) (L : CornerMap)

lemma blue_middle (x : Y) (h : x ∉ range B.collar.map) (t : Half) :
    (splitCorner G D P L).blue.map (toRemainder B C (inl x), t) = P.red.map (inr x, t) := by
  change G.rounding L P ((remainingCut G D).swap.tile L.flip (toRemainder B C (inl x), t)) = _
  rw [CollarGluing.tile_off _ _ _ _ (middle_not_freeCollar _), show (remainingCut G D).swap.i _ =
      _ from remainingCut_middle G D x,
    ← CollarGluing.tile_off G L (inr x) t (show inr x ∉ range (A.sum B).collar.map from ?_)]
  · exact CollarGluing.rounding_red ..
  rintro ⟨⟨i|i,s⟩,H⟩
  · cases H
  exact h ⟨_, Sum.inr_injective H⟩

lemma blue_on_collar (a : S.X) (w v : Half) :
    (splitCorner G D P L).blue.map (toRemainder B C (inr (C.collar.map (inl a, w))), v) =
      P.blue.map (C.collar.map (inl a, w), v) := by
  rw [← remainder_collar]
  exact ((splitCorner G D P L).toCornerCollars.commutes a v w).symm.trans
    ((splitCorner_red G D P L (A.collar.map (a, v)) w).trans (P.toCornerCollars.commutes
        (inl a) v w))

lemma blue_off_collar (z : Z) (h : ∀ b : T.X, ∀ t, z ≠ C.collar.map (inr b, t)) (v : Half) :
    (splitCorner G D P L).blue.map (toRemainder B C (inr z), v) = P.blue.map (z, v) := by
  by_cases k : z ∈ range C.collar.map
  · obtain ⟨⟨a|a,t⟩,H⟩ := k; rw [← H]; exact blue_on_collar ..
    exact (h a t H.symm).elim
  change G.rounding L P ((remainingCut G D).swap.tile L.flip (toRemainder B C (inr z), v)) = _
  have K : toRemainder B C (inr z) ∉ range (remainderManifold B C).collar.map := by
    rintro ⟨⟨a, t⟩, I⟩; exact k ⟨_, (freeCollar_injective z a t I.symm).symm⟩
  have Eq : G.swap.i z = (remainingCut G D).swap.i (toRemainder B C (inr z)) :=
    (remainingCut_right G D z).symm
  rw [CollarGluing.tile_off _ _ _ _ K, ← Eq, ← CollarGluing.tile_off G.swap L.flip z v k]
  exact CollarGluing.rounding_blue ..

lemma blue_middle_collar (b : T.X) (s w : Half) :
    (splitCorner G D P L).blue.map
      (toRemainder B C (inl (B.collar.map (b, s))), w) = G.rounding L P
        (G.i (inr (B.collar.map (b, s))), w) := by
  change G.rounding L P ((remainingCut G D).swap.tile L.flip (toRemainder B C (inl _), w)) = _
  rw [CollarGluing.tile_off _ _ _ _ (middle_not_freeCollar _), show (remainingCut G D).swap.i
      (toRemainder B C (inl _)) = _ from remainingCut_middle G D _]

lemma blue_right_collar (b : T.X) (s w : Half) :
    (splitCorner G D P L).blue.map
      (toRemainder B C (inr (C.collar.map (inr b, s))), w) = G.rounding L P
        (G.j (C.collar.map (inr b, s)), w) := by
  change G.rounding L P ((remainingCut G D).swap.tile L.flip (toRemainder B C (inr _), w)) = _
  have k :
      toRemainder B C (inr (C.collar.map (inr b, s))) ∉
        range (remainderManifold B C).collar.map := by
    rintro ⟨⟨a, t⟩, H⟩
    have E := C.collar.emb.injective (freeCollar_injective (C.collar.map (inr b, s)) a t H.symm)
    exact Sum.inl_ne_inr (congrArg Prod.fst E).symm
  rw [CollarGluing.tile_off _ _ _ _ k, show (remainingCut G D).swap.i (toRemainder B C (inr _)) =
      _ from remainingCut_right G D _]

end

end OAI.Geometry.Manifold.Gluing.Corner.PartialGluing

/-! ## Product filling along a selected cuff -/

namespace OAI.Geometry.Manifold.Gluing.CollaredCylinder.Capping

open Function Set _root_.Topology TopologicalSpace _root_.Manifold Filter Rounding
open Sum (inl inr)
open scoped ContDiff
open BoundaryPairing (reflDiffeo SmoothGluing)
open Corner.PartialGluing
noncomputable section

variable {n : ℕ} {S T : OpenManifold n}

-- Permute the pipes (P uses body parts S+T => q=T at second leg).

def reorder (S T : OpenManifold n) : (T.X⊕T.X)⊕(S.X⊕S.X) ≃ (S.X⊕T.X)⊕(S.X⊕T.X) where
  toFun := Sum.elim (Sum.elim (inl ∘ inr) (inr ∘ inr)) (Sum.elim (inl ∘ inl) (inr ∘ inl))
  invFun := Sum.elim (Sum.elim (inr ∘ inl) (inl ∘ inl)) (Sum.elim (inr ∘ inr) (inl ∘ inr))
  left_inv := by rintro ((x|x)|(x|x)) <;> rfl
  right_inv := by rintro ((x|x)|(x|x)) <;> rfl

private lemma reorder_local (S T : OpenManifold n) : ((T.sum T).sum (S.sum S)).atlas.LocalDiffeo
    (Cylinder.boundary (S.sum T)).atlas (reorder S T) :=
  SmoothStructure.localDiffeo_of_sum (T.atlas.sum T.atlas) (S.atlas.sum S.atlas) _
    (SmoothStructure.localDiffeo_of_sum T.atlas T.atlas _
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S.atlas T.atlas)
          (SmoothStructure.localDiffeo_inl (S.atlas.sum T.atlas) _))
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inr S.atlas T.atlas) (SmoothStructure.localDiffeo_inr _ (S.atlas.sum T.atlas))))
    (SmoothStructure.localDiffeo_of_sum S.atlas S.atlas _
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl S.atlas T.atlas)
          (SmoothStructure.localDiffeo_inl (S.atlas.sum T.atlas) _))
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl S.atlas T.atlas) (SmoothStructure.localDiffeo_inr _ (S.atlas.sum T.atlas))))

def boundaryDiffeo (S T : OpenManifold n) :
    ((Cylinder.boundary T).sum (Cylinder.boundary S)).atlas.Diffeo
      (Cylinder.boundary (S.sum T)).atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective (reorder_local S T) (reorder S T).bijective

def sumHomeomorph (S T : OpenManifold n) :
    Cylinder.Space T ⊕ Cylinder.Space S ≃ₜ Cylinder.Space (S.sum T) :=
  (Homeomorph.sumComm _ _).trans Homeomorph.sumProdDistrib.symm

lemma sum_preservesCollar (S T : OpenManifold n) :
    ((Cylinder.manifold T).sum (Cylinder.manifold S)).PreservesCollar
    (Cylinder.manifold (S.sum T)) (boundaryDiffeo S T) (sumHomeomorph S T) := by
  let g : T.X × Gluing.Band ⊕ S.X × Gluing.Band → (S.X⊕T.X) × Band :=
    Homeomorph.sumProdDistrib.symm ∘ Sum.swap
  refine CollaredManifold.PreservesCollar.certify (g := g) ?_ ?_ ?_
  · rintro ((x|x)|(x|x)) t <;> rfl
  · rintro (x|x) <;> rfl
  exact SmoothStructure.localDiffeo_of_sum _ _ _ (SmoothStructure.LocalDiffeo.prod
      (SmoothStructure.localDiffeo_inr _ _) bandAtlas.id_local) (SmoothStructure.LocalDiffeo.prod
      (SmoothStructure.localDiffeo_inl _ _) bandAtlas.id_local)

variable {X Y O : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace O]
variable (P : CollaredManifold X (S.sum T))

abbrev endManifold (P : CollaredManifold X (S.sum T)) :=
  (P.sum P).transfer (boundaryDiffeo S T).symm (Homeomorph.refl _)

def splitCylinder :
    Corner (X × ClosedBand) ((Cylinder.manifold T).sum (Cylinder.manifold S)) (endManifold P) :=
  (corner P).changeFaces (sum_preservesCollar S T) ((P.sum P).transfer_preservesCollar
      (boundaryDiffeo S T).symm (Homeomorph.refl _)).symm

variable {U : Type} [TopologicalSpace U] {A : SmoothStructure U (n+1+1)}
variable {V : SmoothStructure U (n+1)} (G : CollarGluing ((Cylinder.manifold T).sum
      (Cylinder.manifold S)).collar (endManifold P).collar U) (D : G.Smooth V)
variable (L : CornerMap)

instance [T2Space S.X] : T2Space (Cylinder.Space S) := inferInstanceAs (T2Space (S.X × ClosedBand))

instance [CompactSpace S.X] : CompactSpace (Cylinder.Space S) :=
  inferInstanceAs (CompactSpace (S.X × ClosedBand))

instance [T2Space S.X] : T2Space (Cylinder.boundary S).X := inferInstanceAs (T2Space (S.X ⊕ S.X))

instance [CompactSpace S.X] : CompactSpace (Cylinder.boundary S).X :=
  inferInstanceAs (CompactSpace (S.X ⊕ S.X))

variable [T2Space X] [T2Space Y]
  [T2Space S.X] [CompactSpace S.X] [T2Space T.X] [CompactSpace T.X]

def partialCorner := splitCorner G D (splitCylinder P) L

lemma partialCorner_red (a : T.X) (s t) :
    (partialCorner P G D L).red.map ((a, s), t) = (P.collar.map (inr a, t), s) :=
  splitCorner_red ..

variable (K : CollaredManifold Y T) {F : CollaredManifold O S} {f : Y ⊕ X → O}
variable (C : SmoothGluing (K.sum P) (pairing S T) F f)

private def capCollar :=
  BoundaryPairing.restrictCollar P (T := T) inr IsClosedEmbedding.inr
    (SmoothStructure.localDiffeo_inr _ _)
include C
omit [T2Space X] [T2Space Y] [T2Space S.X] [CompactSpace S.X] [T2Space T.X] [CompactSpace T.X] in
private lemma capPushout : (K.collar.span (capCollar P)).IsPushout (f ∘ inl) (f ∘ inr) :=
  pushout_of_quotient C.model fun _ => Or.inl ⟨rfl, rfl⟩
include G D L
omit [T2Space Y] in
private lemma productPushout :
    let Yw := corner K
    let Xw := partialCorner P G D L
    (Yw.red.span Xw.red).IsPushout (Prod.map (f ∘ inl) (id (α := ClosedBand)))
      (Prod.map (f ∘ inr) (id (α := ClosedBand))) := by
  intros
  have H := (capPushout P K C).product ↑ClosedBand
  refine ⟨H.closed_left, H.closed_right, fun y x => ?_, H.onto⟩
  apply (H.eq_iff y x).trans
  refine (show (∃ _ : T.X × ClosedBand, _) ↔ ∃ _ : T.X × ClosedBand, _ from ?_)
  refine exists_congr fun a => ?_
  apply and_congr_right; intro d; dsimp only [Collar.span]
  rw [show (partialCorner P G D L).red.boundary a = (P.collar.map (inr a.1, 0),
        a.2) from partialCorner_red ..]
  rfl

instance : CompactSpace (Cylinder.boundary S |>.sum (Cylinder.boundary T)).X :=
  inferInstanceAs (CompactSpace ((Cylinder.boundary S).X ⊕ (Cylinder.boundary T).X))

abbrev capEnds := K.sum K

abbrev remainder := remainderManifold (Cylinder.manifold S) (endManifold P)

abbrev Boundary := ((capEnds K).collar.span (remainder P).collar).Pushout

def gluing :
    CornerGluing (corner K).toCornerCollars (partialCorner P G D L).toCornerCollars (O × ClosedBand)
      (Boundary P K) :=
  ⟨_, _, ((capEnds K).collar.span (remainder P).collar).inl, _, productPushout P G D L K C,
      ((capEnds K).collar.span (remainder P).collar).isPushout⟩

omit G D L [TopologicalSpace U] in
omit [T2Space X] [T2Space Y] [T2Space S.X] [CompactSpace S.X] [T2Space T.X] [CompactSpace T.X] in
private lemma cap_ne_free (y : Y) (s : S.X) (t) : f (inl y) ≠ F.collar.map (s, t) := by
  intro h
  have I :=
    C.model.injective_off_seam ((pairing S T).freeCollar_not_seams (K.sum P) (s, t))
      ((C.map_freeCollar (s, t)).symm.trans h.symm)
  cases (Sum.inl_ne_inr I.symm)

omit G D L [TopologicalSpace U] in
omit [T2Space X] [T2Space Y] [T2Space S.X] [CompactSpace S.X] [T2Space T.X] [CompactSpace T.X] in
private lemma base_ne_free (x : X) (h : ∀ s t, x ≠ P.collar.map (inl s, t)) (s t) :
    f (inr x) ≠ F.collar.map (s, t) := by
  intro k
  exact h s t (Sum.inr_injective (C.model.injective_off_seam ((pairing S T).freeCollar_not_seams
          (K.sum P) (s, t)) ((C.map_freeCollar _).symm.trans k.symm)).symm)

omit G D L C [TopologicalSpace Y] [TopologicalSpace O] [T2Space X] [T2Space S.X] [T2Space T.X] [T2Space Y] in
omit [CompactSpace S.X] [CompactSpace T.X] in
private lemma red (x : Cylinder.Space S) (h : Half) :
    (splitCylinder P).red.map (inr x, h) = (P.collar.map (inl x.1, h), x.2) := rfl

include G D L C

variable {O' : Type} [TopologicalSpace O'] [T2Space O] {E : SmoothStructure O' (n+1)}
variable (H : CollarGluing (Cylinder.manifold S).collar (F.sum F).collar O') (U! : H.Smooth E)

omit [T2Space X] [T2Space Y] [T2Space S.X] [T2Space T.X] [T2Space O] in
include D in
omit [CompactSpace S.X] [CompactSpace T.X] in
omit D in

private lemma map_rounding (_D : G.Smooth V) (b : (Cylinder.boundary S).X) (θ : Gluing.Band)
    (h : Half) :
    Prod.map (f ∘ inr) id (G.rounding L (splitCylinder P) (G.tube (inr b, θ), h)) =
        H.rounding L (corner F) (H.tube (b, θ), h) := by
  obtain ⟨⟨u, v⟩, w⟩ := L.map.surjective (θ, h)
  have J : (L.map (u, v)).1 = θ := congrArg Prod.fst w
  have Q : (L.map (u, v)).2 = h := congrArg Prod.snd w
  erw [ ← J, ← Q, ← CollarGluing.tile_collar, ← CollarGluing.tile_collar, CollarGluing.rounding_red,
      CollarGluing.rounding_red]
  change Prod.map (f ∘ inr) (id (α := ClosedBand)) ((splitCylinder P).red.map
      (inr ((Cylinder.manifold S).collar.map (b, u)), v)) = _
  rw [red]; exact Prod.ext ((C.map_freeCollar (_, v)).symm) rfl

omit [T2Space Y] in
/-- Every non-closed cuff height corresponds (all t). -/
private lemma blue_collar_germ (x : Remainder (Cylinder.manifold S) (endManifold P)) :
    ∃ z : O', ∀ t,
    (gluing P G D L K C).gluedManifold.collar.map ((gluing P G D L K C).q x, t) =
      (H.roundCorner L (corner F) E U!).collar.map (z, t) := by

  obtain ⟨(⟨j,s⟩|y),rfl⟩ := (((pairing _ _).collars ((Cylinder.manifold S).sum (endManifold P))).embeddings.isGluing).quotientMap.surjective x
  · by_cases k : (j, s) ∈ range (Cylinder.manifold S).collar.map
    · obtain ⟨⟨b, v⟩, Q⟩ := k

      rw [← Q]
      refine ⟨H.tube (b, Band.neg v), fun t => ?_⟩
      let x := (Cylinder.manifold S).collar.map (b, v)
      apply Eq.trans ((gluing P G D L K C).collarMap_right (toRemainder (Cylinder.manifold S)
            (endManifold P) (inl x)) t)
      change Prod.map (f ∘ inr) id ((splitCorner G D (splitCylinder P) L).blue.map
          (toRemainder _ _ (inl ((Cylinder.manifold S).collar.map (b, v))), t)) = _
      erw [Corner.PartialGluing.blue_middle_collar]
      refine Eq.trans ?_ (map_rounding P G L K C H D b (Band.neg v) t)
      erw [G.tube_neg]; rfl
    · refine ⟨H.i (j, s), fun t => ?_⟩
      apply Eq.trans ((gluing P G D L K C).collarMap_right (toRemainder _ _ (inl (j, s))) t)
      change Prod.map (f ∘ inr) id ((splitCorner G D (splitCylinder P) L).blue.map _) =
        H.rounding L _ _
      erw [Corner.PartialGluing.blue_middle _ _ _ _ (j, s) k t, red]
      rw [← CollarGluing.tile_off H L (j, s) t k, CollarGluing.rounding_red]
      exact Prod.ext ((C.map_freeCollar (_, t)).symm) rfl
  by_cases k : ∃ b : (Cylinder.boundary S).X, ∃ v, y = (endManifold P).collar.map (inr b, v)
  · obtain ⟨b, v, rfl⟩ := k
    refine ⟨H.tube (b, Band.pos v), fun t => ?_⟩
    apply Eq.trans ((gluing P G D L K C).collarMap_right (toRemainder _ _ (inr _)) t)
    change Prod.map (f ∘ inr) id ((splitCorner G D (splitCylinder P) L).blue.map
        (toRemainder _ _ (inr _), t)) = _
    rw [Corner.PartialGluing.blue_right_collar]
    refine Eq.trans ?_ (map_rounding P G L K C H D b (Band.pos v) t)
    erw [G.tube_pos]
  ·
    push Not at k
    have patch (x : X) (b : S.X) (s) :
        (inl x : X ⊕ X) ≠ (endManifold P).collar.map (inr (inl b), s) → x ≠
          P.collar.map (inl b, s) :=
      fun l E => l (congrArg inl E)
    have patch' (x : X) (b : S.X) (s) :
        (inr x : X ⊕ X) ≠ (endManifold P).collar.map (inr (inr b), s) → x ≠
          P.collar.map (inl b, s) :=
      fun l E => l (congrArg inr E)
    refine ⟨H.j (Sum.map (f ∘ inr) (f ∘ inr) y), fun t => ?_⟩
    apply Eq.trans ((gluing P G D L K C).collarMap_right (toRemainder _ _ (inr y)) t)
    change Prod.map (f ∘ inr) id ((splitCorner G D (splitCylinder P) L).blue.map
        (toRemainder _ _ (inr _), t)) = H.rounding _ _ _
    rw [Corner.PartialGluing.blue_off_collar _ _ _ _ y k]
    have No : Sum.map (f ∘ inr) (f ∘ inr) y ∉ range (F.sum F).collar.map := by
      rcases y with y|y <;> rintro ⟨⟨b|b,s⟩,I⟩
      exact base_ne_free P K C y (fun j u => patch _ _ _ (k (inl j) u)) b s
        (Sum.inl_injective I).symm
      cases I; cases I
      exact base_ne_free P K C y (fun j u => patch' _ _ _ (k (inr j) u)) b s
        (Sum.inr_injective I).symm
    erw [← CollarGluing.tile_off H.swap L.flip _ t No]
    rw [H.rounding_blue]
    cases y <;> rfl

omit [T2Space Y] in
private lemma cap_collar_germ (x : Y ⊕ Y) : ∃ z : O', ∀ t,
    (gluing P G D L K C).gluedManifold.collar.map ((gluing P G D L K C).p x, t) =
      (H.roundCorner L (corner F) E U!).collar.map (z, t) := by
  refine ⟨H.j (Sum.map (f ∘ inl) (f ∘ inl) x), fun t => ?_⟩
  apply Eq.trans ((gluing P G D L K C).collarMap_left x t)
  change Prod.map (f ∘ inl) id ((corner K).blue.map _) = H.rounding _ _ _
  have k : Sum.map (f ∘ inl) (f ∘ inl) x ∉ range (F.sum F).collar.map := by
    rcases x with x|x <;> rintro ⟨⟨b|b,s⟩,I⟩
    exact cap_ne_free P K C x b s (Sum.inl_injective I).symm
    cases I; cases I
    exact cap_ne_free P K C x b s (Sum.inr_injective I).symm
  erw [← CollarGluing.tile_off H.swap L.flip _ t k, H.rounding_blue]
  cases x <;> rfl

omit [T2Space Y] in
private lemma collar_germ (x : Boundary P K) : ∃ z : O', ∀ t,
    (gluing P G D L K C).gluedManifold.collar.map (x, t) =
      (H.roundCorner L (corner F) E U!).collar.map (z, t) := by
  rcases (gluing P G D L K C).boundaryPushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
  exact cap_collar_germ P G D L K C H U! x; exact blue_collar_germ P G D L K C H U! x

omit [T2Space O] in
omit [T2Space Y] in
private lemma inner_left (x) :
    (gluing P G D L K C).interiorPatch.f ((gluing P G D L K C).leftPatch.f x) =
      (CollaredCylinder.innerPatch F).f (C.innerMap (inl (x : K.inner.domain.X × Gluing.Band).1),
        x.2) := by
  have k := C.map_innerMap (inl x.1); exact Prod.ext k.symm rfl

omit [T2Space O] in
omit [T2Space Y] in
private lemma inner_right (x) :
    (gluing P G D L K C).interiorPatch.f ((gluing P G D L K C).rightPatch.f x) =
      (CollaredCylinder.innerPatch F).f (C.innerMap (inr (x : P.inner.domain.X × Gluing.Band).1),
        x.2) := by
  have k := C.map_innerMap (inr x.1); exact Prod.ext k.symm rfl

omit [T2Space O] in
omit [T2Space Y] in
private lemma inner_tube (p : T.X) (t : Gluing.Band) (u : Gluing.Band) :
    (gluing P G D L K C).seamMap ((p, t), u) = (CollaredCylinder.innerPatch F).f (C.tube (p, u),
        t) := by
  have X := C.map_tube (p, u)
  rcases Band.pos_or_neg u with ⟨u,rfl⟩|⟨u,rfl⟩
  · erw [CornerGluing.seamMap_right]; change Prod.map _ _ ((partialCorner P G D L).red.map ((p, ClosedBand.into t), u)) = _
    have B := X.trans (((pairing S T).collars (K.sum P)).pos C.model (p, u))
    erw [partialCorner_red]
    exact Prod.ext B.symm rfl
  erw [CornerGluing.seamMap_left]; have B := X.trans (((pairing S T).collars (K.sum P)).neg (p, u)); exact Prod.ext B.symm rfl

omit [T2Space O] in
omit [T2Space Y] in
private theorem inner_mem (x : (gluing P G D L K C).interiorSet) :
    (gluing P G D L K C).interiorPatch.f x ∈ range (CollaredCylinder.innerPatch F).f := by
  rcases (gluing P G D L K C).seamAtlas.covers x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · exact ⟨_, (inner_left P G D L K C x).symm⟩
  · exact ⟨_, (inner_right P G D L K C x).symm⟩
  · exact ⟨_, (inner_tube P G D L K C (x.1 : T.X×Gluing.Band).1 (x.1 : T.X×Gluing.Band).2 x.2).symm⟩

omit [T2Space O] in
omit [T2Space Y] in
private lemma innerMap :
    ∃ m : (gluing P G D L K C).gluedManifold.inner.domain.X →
      (CollaredCylinder.innerPatch F).domain.X,
    (∀ x, (gluing P G D L K C).interiorPatch.f x = (CollaredCylinder.innerPatch F).f (m x)) ∧
      (gluing P G D L K C).seamAtlas.atlas.LocalDiffeo (CollaredCylinder.innerPatch F).domain.atlas
        m := by
  let m : (gluing P G D L K C).interiorSet → (CollaredCylinder.innerPatch F).domain.X :=
    (CollaredCylinder.innerPatch F).pull (gluing P G D L K C).interiorPatch.f
      (inner_mem P G D L K C)
  have U (x) : (gluing P G D L K C).interiorPatch.f x = (CollaredCylinder.innerPatch F).f (m x) :=
    ((CollaredCylinder.innerPatch F).map_pull _ x).symm
  refine ⟨m, U, fun x => ?_⟩
  obtain ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ := (gluing P G D L K C).seamAtlas.covers x
  · apply SmoothStructure.LocalDiffeoAt.cancel_right ((gluing P G D L K C).seamAtlas.local_left x)
    rw [show m ∘ (gluing P G D L K C).leftPatch.f = Prod.map (C.innerMap ∘ inl) id from funext
        fun x => (CollaredCylinder.innerPatch F).open_emb.injective
        ((U _).symm.trans (inner_left P G D L K C x))]
    exact SmoothStructure.LocalDiffeo.prod (SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.localDiffeo_inl _ _) C.innerMap_local) bandAtlas.id_local _
  · apply SmoothStructure.LocalDiffeoAt.cancel_right ((gluing P G D L K C).seamAtlas.local_right x)
    rw [show m ∘ (gluing P G D L K C).rightPatch.f = Prod.map (C.innerMap ∘ inr) id from funext
        fun x => (CollaredCylinder.innerPatch F).open_emb.injective
        ((U _).symm.trans (inner_right P G D L K C x))]
    exact SmoothStructure.LocalDiffeo.prod (SmoothStructure.LocalDiffeo.comp
        (SmoothStructure.localDiffeo_inr _ _) C.innerMap_local) bandAtlas.id_local _
  apply SmoothStructure.LocalDiffeoAt.cancel_right ((gluing P G D L K C).seamAtlas.local_middle x)
  rw [show m ∘ (gluing P G D L K C).seamPatch.f = Prod.map C.tube id ∘
      SmoothStructure.swapLast T.atlas bandAtlas bandAtlas from funext fun ⟨⟨p, t⟩, u⟩ =>
    (CollaredCylinder.innerPatch F).open_emb.injective ((U _).symm.trans (inner_tube P G D L K C p t u))]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.swapLast T.atlas bandAtlas
      bandAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod C.tube_local
      bandAtlas.id_local) _

omit [T2Space Y] in

theorem exists_collaredEquiv : ∃ α : (gluing P G D L K C).boundaryManifold.atlas.Diffeo E,
    (gluing P G D L K C).gluedManifold.PreservesCollar (H.roundCorner L (corner F) E U!) α
      (Homeomorph.refl _) := by
  choose e α using collar_germ P G D L K C H U!
  obtain ⟨m, u, l⟩ := Capping.innerMap P G D L K C
  have β : Surjective e := by
    intro y
    obtain ⟨x,H₁⟩|⟨x,xE⟩ := (gluing P G D L K C).gluedManifold.inner_or_boundary ((H.roundCorner L (corner F) E U!).collar.boundary y)
    · exact ((H.roundCorner L (corner F) E U!).inner_not_boundary (m x)
          ⟨y, H₁.symm.trans (u x)⟩).elim
    exact ⟨x, (H.roundCorner L (corner F) E U!).collar.isClosedEmbedding_boundary.injective
        ((α x 0).symm.trans xE)⟩
  obtain ⟨a, k, v⟩ :=
    CollaredManifold.exists_boundaryDiffeo (P := (gluing P G D L K C).gluedManifold)
      (Q := H.roundCorner L (corner F) E U!) (f := Homeomorph.refl _) α β (g := m) u l
  exact ⟨a, v⟩

end

end OAI.Geometry.Manifold.Gluing.CollaredCylinder.Capping
