module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist

/-!
# Knot slices and swap

Maps to and from a tensor product at one spectator index.
Also the swapped product, useful if it is the spectator
rather than the first factor that holds a coefficient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot

open Proj CategoryTheory

variable {R : Type*} [Ring R] {S T U : Subring R}
  {X Y Z X' Y' Z' : Raw R}


def plane (Y : Raw R) (j : Y.shape) : Y ⟶ standard R 1 :=
  Raw.hom (Matrix.of (fun _ k => Y.proj j k))
    (Matrix.ext fun _ k => congrArg (· j k) Y.proj_idem)
    (Matrix.one_mul _)

lemma plane_over (h : Y.over T) (j) : (plane Y j).over T := fun _ _ => h ..

lemma sum_plane : (∑ j, plane Y j ≫ (Y.dot j).hom) = 𝟙 _ := by
  apply Hom.ext_matrix
  have sum (f : Y.shape → (Y ⟶ Y)) : (∑ j, f j).matrix = ∑ j, (f j).matrix :=
    map_sum (show (Y ⟶ Y) →+ _ from ⟨⟨Hom.matrix,rfl⟩,fun _ _ => rfl⟩) _ _
  rw [sum]
  ext i k
  simp only [Matrix.sum_apply, Hom.matrix_comp, Matrix.mul_apply]
  change ∑ j : Y.shape, ∑ _ : Unit, Y.proj i j * Y.proj j k = Y.proj i k
  simp only [Fintype.sum_unique]
  exact congrArg (· i k) Y.proj_idem

/-- Column indexed by spectator coordinate. -/
def ink (K : Knot X Y Z) (j : Y.shape) : X ⟶ Z :=
  (waist _ (standard R 1)).map K (𝟙 _) (Y.dot j).hom

/-- Row indexed by spectator coordinate. -/
def blot (K : Knot X Y Z) (j : Y.shape) : Z ⟶ X :=
  K.map (waist _ _) (𝟙 _) (plane Y j)

variable {K : Knot X Y Z} {L : Knot X' Y Z'}

lemma Over.ink (h : K.Over U) (x : X.over U) (y : Y.over U) (j) :
    (K.ink j).over U :=
  (over_waist x).map h x.id (y.dot j)

lemma Over.blot (h : K.Over U) (x : X.over U) (y : Y.over U) (j) :
    (K.blot j).over U :=
  h.map (over_waist x) x.id (plane_over y j)

lemma ink_push (K : Knot X Y Z) (j) {R' : Type*} [Ring R'] (φ : R →+* R') :
    (Raw.baseChange φ).map (K.ink j) = (K.push φ).ink j := by
  rw [ink,push_map,push_waist,(Raw.baseChange φ).map_id]
  rfl

lemma blot_push (K : Knot X Y Z) (j) {R' : Type*} [Ring R'] (φ : R →+* R') :
    (Raw.baseChange φ).map (K.blot j) = (K.push φ).blot j := by
  rw [blot,push_map,push_waist,(Raw.baseChange φ).map_id]
  rfl

section

variable (c : Cross S T U) (x : X.over S) (y : Y.over T)
include c x y

lemma ink_dot (K : Knot X Y Z) (i j) :
    (X.dot i).ap (K.ink j) = K.vec (X.dot i) (Y.dot j) := by
  have h := (simple_unit.label X).vec_dot i ()
  conv_lhs => rw [← show _ = X.dot i from h]
  rw [ink,(simple_unit.tight X).vec_map K c x (x.dot i) _ _ (y.dot j)]
  rw [Vec.ap_id]
  congr 1
  rw [Raw.dot_ap]
  rfl

@[reassoc]
lemma Tight.ink_map (h : K.Tight) (L : Knot X' Y Z')
    {f : X ⟶ X'} (hf : f.over S) (j) :
    K.ink j ≫ K.map L f (𝟙 _) = f ≫ L.ink j := by
  conv_rhs => rw [← simple_unit.waist_map f]
  rw [ink,ink,h.map_comp _ L c x x.id y.id,
    (simple_unit.tight X').map_comp' _ L c (simple_unit.over T) hf (y.dot j)]
  rw [Category.id_comp,Category.comp_id,Category.comp_id]
  rw [Category.id_comp]

@[reassoc]
lemma Tight.map_blot (h : L.Tight) (K : Knot X Y Z)
    {f : X ⟶ X'} (hf : f.over S) (j) :
    K.map L f (𝟙 _) ≫ L.blot j = K.blot j ≫ f := by
  conv_rhs => rw [← simple_unit.waist_map f]
  rw [blot,blot,h.map_comp' K _ c y hf (plane_over y j),
    (simple_unit.tight X).map_comp K _ c x x.id (simple_unit.over T).id]
  simp

lemma Tight.sum_blot_ink (h : K.Tight) :
    (∑ j, K.blot j ≫ K.ink j) = 𝟙 _ := by
  have sum (f : Y.shape → (Y ⟶ Y)) :
      K.map K (𝟙 _) (∑ j, f j) = ∑ j, K.map K (𝟙 _) (f j) :=
    map_sum (show _ →+ _ from ⟨⟨K.map K (𝟙 _),by simp⟩,by simp⟩) f _
  rw [← h.map_id,← sum_plane (Y := Y),sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ink,blot,(simple_unit.tight X).map_comp K K c x x.id (y.dot j),Category.id_comp]

end

/-- Spectator-first knot read as spectator-last (or vice versa). -/
def swapSides (K : Knot X Y Z) : Knot Y X Z where
  hom := Raw.hom (Matrix.of (fun z p => K.hom.matrix z (p.2,p.1))) (Matrix.mul_one _)
    (Matrix.ext fun z p => congrArg (· z (p.2,p.1)) K.hom.left_matrix)
  inv := Raw.hom (Matrix.of (fun p z => K.inv.matrix (p.2,p.1) z))
    (Matrix.ext fun p z => congrArg (· (p.2,p.1) z) K.inv.right_matrix)
    (Matrix.one_mul _)

lemma Over.swapSides (h : K.Over S) : K.swapSides.Over S :=
  ⟨fun _ _ => h.hom ..,fun _ _ => h.inv ..⟩

lemma Tight.swapSides (h : K.Tight) (c : Cross S T U) (x : X.over S) (y : Y.over T) :
    K.swapSides.Tight := by
  constructor
  · rw [← h.inv_hom]
    exact Hom.ext_matrix <| Matrix.ext fun _ _ =>
      Fintype.sum_equiv (Equiv.prodComm ..) _ _ (fun _ => rfl)
  · apply Hom.ext_matrix
    refine Matrix.ext fun p q => ?_
    exact (congrArg (fun f => Hom.matrix f (p.2,p.1) (q.2,q.1)) h.hom_inv).trans
      (c.commute _ (x ..) _ (y ..)).eq

lemma swapSides_map (K : Knot X Y Z) (L : Knot X' Y' Z') (c : Cross S T U)
    {f : X ⟶ X'} (hf : f.over S) {g : Y ⟶ Y'} (hg : g.over T) :
    K.map L f g = K.swapSides.map L.swapSides g f := by
  apply Hom.ext_matrix
  refine Matrix.ext fun z w => ?_
  rw [map_matrix,map_matrix]
  simp only [Matrix.mul_apply]
  apply Fintype.sum_equiv (Equiv.prodComm ..)
  intro p
  apply congrArg (· * _)
  apply Fintype.sum_equiv (Equiv.prodComm ..)
  intro q
  exact congrArg (_ * ·) (c.commute _ (hf ..) _ (hg ..)).eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot
