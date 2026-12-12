import OAI.CategoryTheory.DG.Grassmann.Contraction

/-!
Reindexing and splitting a product of indexed kernels, with the induced comparison on cohomology.
-/

/-! Split a box composite, using cap-slide. Uniform derived equivalence respects all labels. -/

namespace OAI.CategoryTheory

noncomputable section

namespace DG.MarkedBimodule
variable {S : Type*} {W X Y Z : PointedDGCat S}

lemma mix_cap (L : MarkedBimodule X Z.op) (M : MarkedBimodule Y Z) :
    L ⊠ₛ M ◆ₛ cap Z ≈ₛ (L ◆ₛ M.opBimodule).unsplit :=
  calc
    _ ≈ₛ (L ⊠ₛ id Y ◆ₛ id Z.op ⊠ₛ M) ◆ₛ cap Z :=
      (shuffle_to (comp_id L) (id_comp M)).symm.comp_right _
    _ ≈ₛ L ⊠ₛ id Y ◆ₛ id Z.op ⊠ₛ M ◆ₛ cap Z := assoc ..
    _ ≈ₛ L ⊠ₛ id Y ◆ₛ M.opBimodule ⊠ₛ id Y ◆ₛ cap Y := (cap_slide M).comp_left _
    _ ≈ₛ (L ⊠ₛ id Y ◆ₛ M.opBimodule ⊠ₛ id Y) ◆ₛ cap Y := (assoc ..).symm
    _ ≈ₛ (L ◆ₛ M.opBimodule) ⊠ₛ id Y ◆ₛ cap Y :=
      (shuffle_to (DerivedIso.refl _) (id_comp (id Y))).comp_right _
    _ ≈ₛ _ := contraction_left _

lemma mix_unsplit (L : MarkedBimodule W X) (M : MarkedBimodule Y Z) (T : MarkedBimodule X Z.op) :
    L ⊠ₛ M ◆ₛ T.unsplit ≈ₛ (L ◆ₛ T ◆ₛ M.opBimodule).unsplit :=
  calc
    _ ≈ₛ L ⊠ₛ M ◆ₛ T ⊠ₛ id Z ◆ₛ cap Z := (contraction_left T).symm.comp_left _
    _ ≈ₛ (L ⊠ₛ M ◆ₛ T ⊠ₛ id Z) ◆ₛ cap Z := (assoc ..).symm
    _ ≈ₛ (L ◆ₛ T) ⊠ₛ M ◆ₛ cap Z :=
      (shuffle_to (DerivedIso.refl _) (comp_id M)).comp_right _
    _ ≈ₛ ((L ◆ₛ T) ◆ₛ M.opBimodule).unsplit := mix_cap ..
    _ ≈ₛ _ := (assoc ..).unsplit

lemma split_mix (L : MarkedBimodule W X) (M : MarkedBimodule Y Z)
    (H : MarkedBimodule (X.tensor Z) .unitCat) :
    (L ⊠ₛ M ◆ₛ H).split ≈ₛ L ◆ₛ H.split ◆ₛ M.opBimodule :=
  ((split_unsplit H).symm.comp_left (L ⊠ₛ M)).split.trans
    ((mix_unsplit L M H.split).split.trans (unsplit_split _))

lemma ofBimodule_via {I J : Type} {A : BigradedDG.Morita.IndexedCategory I}
    {B : BigradedDG.Morita.IndexedCategory J}
    (a : S → I) (b : S → J)
    (P Q : BigradedDG.Morita.Bimodule A B) (x : ∀ s, P.grassmannH (a s) (b s)) (y : ∀ s,
        Q.grassmannH (a s) (b s))
    (h : ofBimodule a b P x ≈ₛ ofBimodule a b Q y) :
    ∃ e : BigradedDG.Morita.DerivedEquivalence P Q, ∀ s, e.grassmannMap (x s) = y s :=
  h.exists_derivedEquiv

end DG.MarkedBimodule

namespace BigradedDG.Morita
open DG DG.MarkedBimodule DG.GrassmannH

variable {I J K L : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {D : IndexedCategory L}

namespace Bimodule

private structure TensorIndices (P : Morita.Bimodule A B) (Q : Morita.Bimodule C D)
    (T : Morita.LeftModule (B ⊠ D)) where
  i : I
  j : J
  k : K
  l : L
  x : P.grassmannH i j
  y : Q.grassmannH k l
  z : T.grassmannH (j, l) ()

variable (P : Morita.Bimodule A B) (Q : Morita.Bimodule C D) (T : Morita.LeftModule (B ⊠ D))

open TensorIndices

private lemma mixExists :
    ∃ e : DerivedEquivalence ((P.tensor Q ⊚ T).split ()) (P ⊚ (T.split () ⊚ Q.transpose)),
      ∀ s : TensorIndices P Q T, e.grassmannMap (GrassmannH.split (bimodulePair s.x s.y ⋈ₕ s.z)) =
        s.x ⋈ₕ GrassmannH.split s.z ⋈ₕ GrassmannH.opBimodule s.y := by
  have h := split_mix (S := TensorIndices P Q T)
    (ofBimodule i j P x) (ofBimodule k l Q y)
    (ofBimodule (A := B ⊠ D) (B := scalarAlgebra) (fun s : TensorIndices P Q T => (s.j, s.l)) (fun _ => ()) T (fun s => s.z))
  erw [ofBimodule_tensor, ofBimodule_comp, ofBimodule_split, ofBimodule_split,
    ofBimodule_opBimodule, ofBimodule_comp (P := T.split ()) (Q := Q.transpose), ofBimodule_comp] at h
  exact ofBimodule_via _ _ _ _ _ _ h

def splitMix :
    DerivedEquivalence ((P.tensor Q ⊚ T).split ()) (P ⊚ (T.split () ⊚ Q.transpose)) :=
  (mixExists P Q T).choose

lemma splitMix_grassmannH {i j k l}
    (x : P.grassmannH i j) (y : Q.grassmannH k l) (z : T.grassmannH (j, l) ()) :
    (splitMix P Q T).grassmannMap (GrassmannH.split (bimodulePair x y ⋈ₕ z)) =
      x ⋈ₕ GrassmannH.split z ⋈ₕ GrassmannH.opBimodule y :=
  (mixExists P Q T).choose_spec ⟨i, j, k, l, x, y, z⟩

section
open _root_.CategoryTheory BigradedDG

private lemma slide_raw {X Y U V Z W : Cochain}
    (p : Pairing U Y Z) (q : Pairing X V W)
    (f : X ⟶ U) (g : Y ⟶ V) (h : Z ⟶ W)
    (e : ∀ x y, Grassmann.map h (Grassmann.bi p (Grassmann.map f x) y) = Grassmann.bi q x
        (Grassmann.map g y))
    (x y) : Grassmann.chainHom h (p.e (Grassmann.chainHom f x) y) =
      q.e x (Grassmann.chainHom g y) := by
  let u : Grassmann.EquivariantPairing X Y Z :=
    ⟨fun x y => Grassmann.bi p (Grassmann.map f x) y,
      fun _ => (Grassmann.evenLinear_bi_left ..).comp (Grassmann.evenLinear_map _),
      fun _ => Grassmann.evenLinear_bi_right ..,
      fun _ _ _ => by rw [Grassmann.transform_bi,Grassmann.transform_map]⟩
  have a := (Grassmann.pair_naturality_iff_left u.pair p f (𝟙 Z)).mp
    (fun _ _ => by rw [Grassmann.map_id, u.bi_pair]) x y
  have b := (Grassmann.pair_naturality_iff_right u.pair q g h).mp
    (fun _ _ => by rw [u.bi_pair]; exact e _ _) x y
  rw [← a]; exact b

private lemma slideH {X Y U V Z W : Cochain}
    (p : Pairing U Y Z) (q : Pairing X V W)
    (f : CohomologyMap X U) (g : CohomologyMap Y V) (h : CohomologyMap Z W)
    (e : ∀ x y, map h (post p (map f x) y) = post q x (map g y))
    (x y) : h (p.H.e (f x) y) = q.H.e x (g y) := by
  simp only [post_bi] at e
  exact slide_raw p.H q.H (on f) (on g) (on h) e x y

open MonoidalCategory

private lemma slide_tensor {X Y T Z V W : Cochain}
    (p : Pairing (X ⊗ T) Y Z) (q : Pairing X V W) (r : Pairing Y T V)
    (h : CohomologyMap Z W)
    (e : ∀ x y t, map h (post p (pair x t) y) = post q x (post r y t))
    {t : Cohomology T} (g : Homogeneous 0 t) (x y) :
    h (p.H.e (crossProduct x t) y) = q.H.e x (r.H.e y t) := by
  refine slideH p q (CohomologyMap.atRight (product X T) g) (CohomologyMap.atRight r g) h ?_ x y
  intro x y
  rw [← post_pure_right, ← post_pure_right, post_product]
  exact e ..

end

open BigradedDG

abbrev partH {R : Morita.LeftModule (A ⊠ C)} {i k}
    (z : R.cohomology (i, k) ()) :
    (R.split ()).cohomology i k := z

lemma splitMix_h {i j k l}
    (x : P.cohomology i j) {y : Q.cohomology k l} (g : Homogeneous 0 y)
      (z : T.cohomology (j, l) ()) :
    (splitMix P Q T).cohomMap (partH (pairH x y ⋈ z)) =
      x ⋈ partH z ⋈ Q.transposeH y :=
  slide_tensor (T := Q.c k l) (X := P.c i j)
    ((P.tensor Q).insertPair T (i, k) (j, l) ())
    (P.insertPair (T.split () ⊚ Q.transpose) i j k)
    ((T.split ()).insertPair Q.transpose j l k)
    ((splitMix P Q T).cohomMap (i := i) (j := k))
    (fun X Z Y => splitMix_grassmannH P Q T X Y Z) g x z

end Bimodule

def PointedBimodule.splitMix {i j k l}
    (P : PointedBimodule A B i j) (Q : PointedBimodule C D k l) (T : PointedLeftModule (B ⊠ D)
        (j, l)) :
    PointedEquivalence (((P.externalTensor Q).comp T).split) (P.comp (T.split.comp Q.op)) := by
  dsimp only [PointedBimodule.split, PointedBimodule.comp, PointedBimodule.externalTensor,
      PointedBimodule.op]
  exact ⟨Bimodule.splitMix P.bimodule Q.bimodule T.bimodule,
      Bimodule.splitMix_h P.bimodule Q.bimodule T.bimodule P.point Q.point_degree T.point⟩

abbrev IndexedCategory.pointedIdentity (A : IndexedCategory I) (i : I) : PointedBimodule A A i i :=
  A.identity.pointedAt i

end BigradedDG.Morita

end

end OAI.CategoryTheory
