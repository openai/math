module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor

/-!
# Cones and tensor

Tensoring with a spectator preserves cone views, on either side.
The sign in tensoring graded matrices is already the right sign for
this: both ι and π are tensor arrows.

Also compatible with commuting squares (including variation of the
spectator). We get natural comparisons for the standard cone by the
usual iso between any two views.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory DMat

universe v u

variable {C : Type u} [Category.{v} C] [ProdCat C]
variable {D E K D' E' K' Z Z' : Dia C} {f : Hom D E 0} {f' : Hom D' E' 0}

namespace ConeView

variable (b : ConeView f K)

@[instance_reducible] def tensorRight (Z : Dia C) :
    ConeView (f.tensorRight Z) (K.tensor Z) where
  inl := DMat.tensor K.deg 0 b.inl (DMat.id Z.X)
  inr := DMat.tensor K.deg 0 b.inr (DMat.id Z.X)
  fst := DMat.tensor D.deg 0 b.fst (DMat.id Z.X)
  snd := DMat.tensor E.deg 0 b.snd (DMat.id Z.X)
  inl_fst := by rw [tensor_seq _ _ _ _ b.fst_deg]; simp [tensor_id]; rfl
  inl_snd := by rw [tensor_seq _ _ _ _ b.snd_deg]; simp
  inr_fst := by rw [tensor_seq _ _ _ _ b.fst_deg]; simp
  inr_snd := by rw [tensor_seq _ _ _ _ b.snd_deg]; simp [tensor_id]; rfl
  total := by
    rw [tensor_seq _ _ _ _ b.inl_deg,tensor_seq _ _ _ _ b.inr_deg]
    simp
    rw [← add_tensor,b.total,tensor_id]
    rfl
  inl_deg := b.inl_deg.tensor Deg.id
  inr_deg := b.inr_deg.tensor Deg.id
  fst_deg := b.fst_deg.tensor Deg.id
  snd_deg := b.snd_deg.tensor Deg.id
  inl_δ := by
    rw [δ_tensor,δ_tensor,Hom.mat_tensorRight,seq_tensorδ,tensorδ_seq D K Z 0 b.inl_deg,
      tensor_seq _ _ _ _ b.inr_deg,b.inl_δ]
    simp
    rw [add_comm,add_assoc]
  inr_δ := (b.ι.tensorRight Z).closed₀.symm

@[instance_reducible] def tensorLeft (Z : Dia C) :
    ConeView (f.tensorLeft Z) (Z.tensor K) where
  inl := DMat.tensor Z.deg (-1) (DMat.id Z.X) b.inl
  inr := DMat.tensor Z.deg 0 (DMat.id Z.X) b.inr
  fst := DMat.tensor Z.deg 1 (DMat.id Z.X) b.fst
  snd := DMat.tensor Z.deg 0 (DMat.id Z.X) b.snd
  inl_fst := by rw [tensor_seq _ _ _ _ Deg.id]; simp [tensor_id]; rfl
  inl_snd := by rw [tensor_seq _ _ _ _ Deg.id]; simp
  inr_fst := by rw [tensor_seq _ _ _ _ Deg.id]; simp
  inr_snd := by rw [tensor_seq _ _ _ _ Deg.id]; simp [tensor_id]; rfl
  total := by
    rw [tensor_seq _ _ _ _ Deg.id,tensor_seq _ _ _ _ Deg.id]
    simp
    rw [← tensor_add,b.total,tensor_id]
    rfl
  inl_deg := Deg.id.tensor b.inl_deg
  inr_deg := Deg.id.tensor b.inr_deg
  fst_deg := Deg.id.tensor b.fst_deg
  snd_deg := Deg.id.tensor b.snd_deg
  inl_δ := by
    rw [δ_tensor,δ_tensor,Hom.mat_tensorLeft,seq_tensorδ,tensorδ_seq Z Z D _ Deg.id,
      tensor_seq _ _ _ _ Deg.id,b.inl_δ]
    simp
    rw [add_left_comm,add_assoc]
  inr_δ := (b.ι.tensorLeft Z).closed₀.symm

variable (b' : ConeView f' K')

lemma tensorRight_ι (Z) : (b.tensorRight Z).ι = b.ι.tensorRight Z := rfl
lemma tensorRight_π (Z) : (b.tensorRight Z).π = b.π.tensorRight Z := rfl
lemma tensorLeft_ι (Z) : (b.tensorLeft Z).ι = b.ι.tensorLeft Z := rfl
lemma tensorLeft_π (Z) : (b.tensorLeft Z).π = b.π.tensorLeft Z := rfl

variable {x : Hom D D' 0} {y : Hom E E' 0}

lemma sq_right (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    f.tensorRight Z ≫ᵈ y.tensor a = x.tensor a ≫ᵈ f'.tensorRight Z' := by
  simp [Hom.tensorRight_eq,sq]

lemma sq_left (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    f.tensorLeft Z ≫ᵈ a.tensor y = a.tensor x ≫ᵈ f'.tensorLeft Z' := by
  simp [Hom.tensorLeft_eq,sq]

lemma square_tensorRight (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    (b.tensorRight Z).square (b'.tensorRight Z') _ _ (sq_right sq a) =
      (b.square b' x y sq).tensor a := by
  apply (b.tensorRight Z).hom_ext
  · rw [inl_square]
    dsimp only [tensorRight,Hom.mat_tensor]
    rw [tensor_seq _ _ _ _ b'.inl_deg,tensor_seq _ _ _ _ (b.square ..).deg]
    simp
  · rw [inr_square]
    dsimp only [tensorRight,Hom.mat_tensor]
    rw [tensor_seq _ _ _ _ b'.inr_deg,tensor_seq _ _ _ _ (b.square ..).deg]
    simp

lemma square_tensorLeft (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    (b.tensorLeft Z).square (b'.tensorLeft Z') _ _ (sq_left sq a) =
      a.tensor (b.square b' x y sq) := by
  apply (b.tensorLeft Z).hom_ext
  · rw [inl_square]
    dsimp only [tensorLeft,Hom.mat_tensor]
    rw [tensor_seq _ _ _ _ Deg.id,tensor_seq _ _ _ _ a.deg]
    simp
  · rw [inr_square]
    dsimp only [tensorLeft,Hom.mat_tensor]
    rw [tensor_seq _ _ _ _ Deg.id,tensor_seq _ _ _ _ a.deg]
    simp

end ConeView

namespace Hom

/-- Tensor of a cone is the cone of the tensor, spectator on the right. -/
def rightCone (f : D ⟶ᵈ E) (Z : Dia C) :
    (f.tensorRight Z).cone.Iso (f.cone.tensor Z) :=
  (f.tensorRight Z).view.iso (f.view.tensorRight Z)

lemma rightCone_ι (f : D ⟶ᵈ E) (Z) :
    (f.tensorRight Z).ι ≫ᵈ (f.rightCone Z).hom = f.ι.tensorRight Z :=
  (f.tensorRight Z).view.ι_iso (f.view.tensorRight Z)

lemma rightCone_π (f : D ⟶ᵈ E) (Z) :
    (f.π.tensorRight Z).pre (f.rightCone Z).hom = (f.tensorRight Z).π :=
  (f.tensorRight Z).view.iso_π (f.view.tensorRight Z)

/-- Tensor of a cone is the cone of the tensor, spectator on the left. -/
def leftCone (f : D ⟶ᵈ E) (Z : Dia C) :
    (f.tensorLeft Z).cone.Iso (Z.tensor f.cone) :=
  (f.tensorLeft Z).view.iso (f.view.tensorLeft Z)

lemma leftCone_ι (f : D ⟶ᵈ E) (Z) :
    (f.tensorLeft Z).ι ≫ᵈ (f.leftCone Z).hom = f.ι.tensorLeft Z :=
  (f.tensorLeft Z).view.ι_iso (f.view.tensorLeft Z)

lemma leftCone_π (f : D ⟶ᵈ E) (Z) :
    (f.π.tensorLeft Z).pre (f.leftCone Z).hom = (f.tensorLeft Z).π :=
  (f.tensorLeft Z).view.iso_π (f.view.tensorLeft Z)

variable {x : Hom D D' 0} {y : Hom E E' 0}

lemma rightCone_natural (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    coneMap _ _ (ConeView.sq_right sq a) ≫ᵈ (f'.rightCone Z').hom =
      (f.rightCone Z).hom ≫ᵈ (coneMap x y sq).tensor a := by
  unfold rightCone
  rw [coneMap_eq,coneMap_eq, ← ConeView.square_tensorRight]
  simp [ConeView.hom_iso,ConeView.square_square]

lemma leftCone_natural (sq : f ≫ᵈ y = x ≫ᵈ f') (a : Z ⟶ᵈ Z') :
    coneMap _ _ (ConeView.sq_left sq a) ≫ᵈ (f'.leftCone Z').hom =
      (f.leftCone Z).hom ≫ᵈ a.tensor (coneMap x y sq) := by
  unfold leftCone
  rw [coneMap_eq,coneMap_eq, ← ConeView.square_tensorLeft]
  simp [ConeView.hom_iso,ConeView.square_square]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom
