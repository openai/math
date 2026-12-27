module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Family

/-! # Operations on families -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common CategoryTheory
namespace BSD.P6.PathMark

universe v u v' u'

namespace VRep
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {X Y Z : C ⥤ QP ℚ} {E F G : VRep X}
open Preadditive Limits

instance : Zero (E ⟶ F) := ⟨⟨fun _ => 0, fun f s t w => by
  change E.map f s t w ≫ 0 = 0 ≫ F.map f s t w
  simp⟩⟩

instance : Add (E ⟶ F) := ⟨fun a b => ⟨fun i => a.app i + b.app i, fun {i j _} f s t w => by
  change E.map f s t w ≫ ((a.app j).pull t + (b.app j).pull t) =
    ((a.app i).pull s + (b.app i).pull s) ≫ F.map f s t w
  rw [comp_add, add_comp, a.naturality, b.naturality]⟩⟩

instance : Neg (E ⟶ F) := ⟨fun a => ⟨fun i => -a.app i, fun {i j _} f s t w => by
  change E.map f s t w ≫ (-(a.app j).pull t) = (-(a.app i).pull s) ≫ F.map f s t w
  rw [comp_neg, neg_comp, a.naturality]⟩⟩

@[simp] theorem zero_app (i) : (0 : E ⟶ F).app i = 0 := rfl
@[simp] theorem add_app (a b : E ⟶ F) (i) : (a+b).app i = a.app i + b.app i := rfl
@[simp] theorem neg_app (a : E ⟶ F) (i) : (-a).app i = -a.app i := rfl

instance : Preadditive (VRep X) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc _ _ _ := hom_ext fun _ => add_assoc ..
    add_zero _ := hom_ext fun _ => add_zero ..
    zero_add _ := hom_ext fun _ => zero_add ..
    add_comm _ _ := hom_ext fun _ => add_comm ..
    neg_add_cancel _ := hom_ext fun _ => neg_add_cancel ..
  }
  add_comp _ _ _ _ _ _ := hom_ext fun _ => add_comp ..
  comp_add _ _ _ _ _ _ := rfl

instance (i : C) : (eval X i).Additive := ⟨rfl⟩
instance (u : Y ⟶ X) : (pulling u).Additive := ⟨rfl⟩
instance (K : D ⥤ C) : (preF X K).Additive := ⟨rfl⟩

@[simp] theorem sum_app {ι : Type*} (s : Finset ι) (f : ι → (E ⟶ F)) (i) :
    (∑ j ∈ s, f j).app i = ∑ j ∈ s, (f j).app i :=
  (eval X i).map_sum ..

theorem isZero_iff : IsZero E ↔ E.Rank 0 := by
  rw [IsZero.iff_id_eq_zero]
  simp only [Rank, ← VB.isZero_iff, IsZero.iff_id_eq_zero]
  exact ⟨fun h i => congrArg (fun a => Hom.app a i) h, fun h => hom_ext h⟩

theorem surj (a : E ⟶ F) [IsIso a] : Surj a := fun i => VB.surj (a.app i)

theorem Surj.comp {a : E ⟶ F} {b : F ⟶ G} (h : Surj a) (k : Surj b) :
    Surj (a ≫ b) := fun i => (h i).comp (k i)

theorem Surj.pull {a : E ⟶ F} (h : Surj a) (u : Y ⟶ X) : Surj (a.pull u) :=
  fun i => (h i).pull _

theorem Surj.pre {a : E ⟶ F} (h : Surj a) (K : D ⥤ C) : Surj (a.pre K) :=
  fun i => h (K.obj i)

theorem Surj.epi {a : E ⟶ F} (h : Surj a) : Epi a := by
  refine ⟨fun _ _ w => hom_ext fun i => ?_⟩
  have := (h i).epi
  exact (cancel_epi (a.app i)).mp (congrArg (fun a => Hom.app a i) w)

theorem surj_split (a : E ⟶ F) (b : F ⟶ E) (h : b ≫ a = 𝟙 _) : Surj a :=
  fun i x y => ⟨(b.app i).atPt x y, congrArg (fun a => (Hom.app a i).atPt x y) h⟩

@[instance_reducible]
def one (X : C ⥤ QP ℚ) : VRep X where
  obj _ := VB.one _
  map _ _ _ _ := 𝟙 _
  iso_map _ _ _ _ := IsIso.id _
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl
  map_pull _ _ _ _ _ := rfl

@[instance_reducible]
def free (X : C ⥤ QP ℚ) (I : Type) [Finite I] : VRep X where
  obj _ := VB.free _ I
  map _ _ _ _ := 𝟙 _
  iso_map _ _ _ _ := IsIso.id _
  map_id _ _ := rfl
  map_comp _ _ _ _ _ _ _ := rfl
  map_pull _ _ _ _ _ := rfl

variable {I : Type} [Finite I]

theorem one_rank (X : C ⥤ QP ℚ) : (one X).Rank 1 :=
  fun _ => VB.one_rank _

theorem free_rank (X : C ⥤ QP ℚ) (I : Type) [Finite I] : (free X I).Rank (Nat.card I) :=
  fun _ => VB.free_rank _ _

theorem free_fin_rank (X : C ⥤ QP ℚ) (n) : (free X (Fin n)).Rank n :=
  fun _ => VB.free_fin_rank _ _

def gen (X : C ⥤ QP ℚ) (i : I) : one X ⟶ free X I :=
  ⟨fun _ => VB.gen _ i, fun _ _ _ _ => rfl⟩
def pick (X : C ⥤ QP ℚ) (i : I) : free X I ⟶ one X :=
  ⟨fun _ => VB.pick _ i, fun _ _ _ _ => rfl⟩

def write (a : I → (one X ⟶ E)) : free X I ⟶ E :=
  ⟨fun i => VB.write (E := E.obj i) (fun j => (a j).app i), by
    intro i j T f s t w
    change VB.write (E := (E.obj j).pull t) (fun k => ((a k).app j).pull t) =
      VB.write (E := (E.obj i).pull s) (fun k => ((a k).app i).pull s) ≫ E.map f s t w
    exact VB.gen_ext fun k => by
      rw [← Category.assoc, VB.gen_write, VB.gen_write]
      exact (a k).naturality f s t w⟩

@[simp] theorem gen_write (a : I → (one X ⟶ E)) (i) :
    gen X i ≫ write a = a i :=
  hom_ext fun j => VB.gen_write (fun k => (a k).app j) i

theorem gen_ext {a b : free X I ⟶ E}
    (h : ∀ i, gen X i ≫ a = gen X i ≫ b) : a = b :=
  hom_ext fun j => VB.gen_ext fun i => congrArg (fun a => Hom.app a j) (h i)

/-! ### Binary operations -/
variable {H : VRep X}

section
variable {S : QP ℚ} {A B D G H J : VB S}

theorem prod_id (A B : VB S) :
    (𝟙 A : A ⟶ A).prod (𝟙 B) = 𝟙 _ := (VB.prodF S).map_id (A,B)

theorem prod_comp (a : A ⟶ B) (b : B ⟶ D) (c : G ⟶ H) (d : H ⟶ J) :
    (a ≫ b).prod (c ≫ d) = a.prod c ≫ b.prod d :=
  (VB.prodF S).map_comp (show (A,G) ⟶ (B,H) from ⟨a,c⟩)
    (show (B,H) ⟶ (D,J) from ⟨b,d⟩)

theorem prod_sq {I K : VB S}
    {a : A ⟶ B} {b : B ⟶ D} {c : G ⟶ H} {d : H ⟶ J}
    {a' : A ⟶ I} {b' : I ⟶ D} {c' : G ⟶ K} {d' : K ⟶ J}
    (hab : a ≫ b = a' ≫ b') (hcd : c ≫ d = c' ≫ d') :
    a.prod c ≫ b.prod d = a'.prod c' ≫ b'.prod d' := by
  rw [← prod_comp, hab, hcd, prod_comp]
end

@[instance_reducible]
def prod (E F : VRep X) : VRep X where
  obj i := (E.obj i).prod (F.obj i)
  map f s t w := (E.map f s t w).prod (F.map f s t w)
  iso_map f s t w := (VB.prodIso (asIso (E.map f s t w)) (asIso (F.map f s t w))).isIso_hom
  map_id i s := by rw [E.map_id, F.map_id]; exact prod_id _ _
  map_comp f g r s t w w' := by
    rw [E.map_comp f g r s t w w', F.map_comp f g r s t w w']
    exact prod_comp ..
  map_pull f a s t w := congrArg₂ VB.Hom.prod (E.map_pull f a s t w) (F.map_pull f a s t w)

theorem pull_prod (E F : VRep X) (u : Y ⟶ X) :
    (E.prod F).pull u = (E.pull u).prod (F.pull u) := rfl

def Hom.prod (a : E ⟶ F) (b : G ⟶ H) : E.prod G ⟶ F.prod H :=
  ⟨fun i => (a.app i).prod (b.app i), fun f s t w =>
    prod_sq (a.naturality f s t w) (b.naturality f s t w)⟩

theorem Rank.prod {r s} (h : E.Rank r) (k : F.Rank s) :
    (E.prod F).Rank (r + s) := fun i => (h i).prod (k i)

@[instance_reducible]
def prodF (X : C ⥤ QP ℚ) : VRep X × VRep X ⥤ VRep X where
  obj p := p.1.prod p.2
  map f := f.1.prod f.2
  map_id p := hom_ext fun i => prod_id (p.1.obj i) (p.2.obj i)
  map_comp a b := hom_ext fun i => prod_comp (a.1.app i) (b.1.app i) (a.2.app i) (b.2.app i)

@[instance_reducible]
def prodIso (a : E ≅ F) (b : G ≅ H) : E.prod G ≅ F.prod H :=
  (prodF X).mapIso (Iso.prod a b)

section
variable {S : QP ℚ} {A B D G H J : VB S}

theorem tensor_id (A B : VB S) :
    (𝟙 A : A ⟶ A).tensor (𝟙 B) = 𝟙 _ := (VB.tensorF S).map_id (A,B)

theorem tensor_comp (a : A ⟶ B) (b : B ⟶ D) (c : G ⟶ H) (d : H ⟶ J) :
    (a ≫ b).tensor (c ≫ d) = a.tensor c ≫ b.tensor d :=
  (VB.tensorF S).map_comp (show (A,G) ⟶ (B,H) from ⟨a,c⟩)
    (show (B,H) ⟶ (D,J) from ⟨b,d⟩)

theorem tensor_sq {I K : VB S}
    {a : A ⟶ B} {b : B ⟶ D} {c : G ⟶ H} {d : H ⟶ J}
    {a' : A ⟶ I} {b' : I ⟶ D} {c' : G ⟶ K} {d' : K ⟶ J}
    (hab : a ≫ b = a' ≫ b') (hcd : c ≫ d = c' ≫ d') :
    a.tensor c ≫ b.tensor d = a'.tensor c' ≫ b'.tensor d' := by
  rw [← tensor_comp, hab, hcd, tensor_comp]


theorem tensor_map_pull (a : A ⟶ B) (b : G ⟶ H) {T} (u : T ⟶ S) :
    (a.tensor b).pull u = (a.pull u).tensor (b.pull u) := rfl
end

@[instance_reducible]
def tensor (E F : VRep X) : VRep X where
  obj i := (E.obj i).tensor (F.obj i)
  map f s t w := (E.map f s t w).tensor (F.map f s t w)
  iso_map f s t w := (VB.tensorIso (asIso (E.map f s t w)) (asIso (F.map f s t w))).isIso_hom
  map_id i s := by rw [E.map_id, F.map_id]; exact tensor_id _ _
  map_comp f g r s t w w' := by
    rw [E.map_comp f g r s t w w', F.map_comp f g r s t w w']
    exact tensor_comp ..
  map_pull f a s t w :=
    (tensor_map_pull (E.map f s t w) (F.map f s t w) a).trans
      (congrArg₂ VB.Hom.tensor (E.map_pull f a s t w) (F.map_pull f a s t w))

theorem pull_tensor (E F : VRep X) (u : Y ⟶ X) :
    (E.tensor F).pull u = (E.pull u).tensor (F.pull u) := rfl

def Hom.tensor (a : E ⟶ F) (b : G ⟶ H) : E.tensor G ⟶ F.tensor H :=
  ⟨fun i => (a.app i).tensor (b.app i), fun f s t w =>
    by erw [tensor_map_pull, tensor_map_pull]
       exact tensor_sq (a.naturality f s t w) (b.naturality f s t w)⟩

theorem Rank.tensor {r s} (h : E.Rank r) (k : F.Rank s) :
    (E.tensor F).Rank (r * s) := fun i => (h i).tensor (k i)

@[instance_reducible]
def tensorF (X : C ⥤ QP ℚ) : VRep X × VRep X ⥤ VRep X where
  obj p := p.1.tensor p.2
  map f := f.1.tensor f.2
  map_id p := hom_ext fun i => tensor_id (p.1.obj i) (p.2.obj i)
  map_comp a b := hom_ext fun i => tensor_comp (a.1.app i) (b.1.app i) (a.2.app i) (b.2.app i)

@[instance_reducible]
def tensorIso (a : E ≅ F) (b : G ≅ H) : E.tensor G ≅ F.tensor H :=
  (tensorF X).mapIso (Iso.prod a b)

@[instance_reducible]
def comm (E F : VRep X) : E.tensor F ≅ F.tensor E :=
  mkIso (fun _ => VB.comm _ _) fun f s t w =>
    VB.comm_naturality (E.map f s t w) (F.map f s t w)

@[instance_reducible]
def assoc (E F G : VRep X) : (E.tensor F).tensor G ≅ E.tensor (F.tensor G) :=
  mkIso (fun _ => VB.assoc _ _ _) fun f s t w =>
    VB.assoc_naturality (E.map f s t w) (F.map f s t w) (G.map f s t w)

@[instance_reducible]
def leftUnit (E : VRep X) : (one X).tensor E ≅ E :=
  mkIso (fun _ => VB.leftUnit _) fun f s t w =>
    VB.leftUnit_naturality (E.map f s t w)

@[instance_reducible]
def rightUnit (E : VRep X) : E.tensor (one X) ≅ E :=
  E.comm _ ≪≫ E.leftUnit

theorem pull_map_tensor (a : E ⟶ F) (b : G ⟶ H) (u : Y ⟶ X) :
    (a.tensor b).pull u = (a.pull u).tensor (b.pull u) :=
  hom_ext fun i => tensor_map_pull (a.app i) (b.app i) (u.app i)

def inl (E F : VRep X) : E ⟶ E.prod F :=
  ⟨fun _ => VB.inl _ _, fun f s t w => (VB.inl_prod (E.map f s t w) (F.map f s t w)).symm⟩

def inr (E F : VRep X) : F ⟶ E.prod F :=
  ⟨fun _ => VB.inr _ _, fun f s t w => (VB.inr_prod (E.map f s t w) (F.map f s t w)).symm⟩

def fst (E F : VRep X) : E.prod F ⟶ E :=
  ⟨fun _ => VB.fst _ _, fun _ _ _ _ => rfl⟩

def snd (E F : VRep X) : E.prod F ⟶ F :=
  ⟨fun _ => VB.snd _ _, fun _ _ _ _ => rfl⟩

section
variable (E F)

@[simp] theorem inl_fst : inl E F ≫ fst E F = 𝟙 _ := rfl
@[simp] theorem inr_snd : inr E F ≫ snd E F = 𝟙 _ := rfl
@[simp] theorem inl_snd : inl E F ≫ snd E F = 0 := rfl
@[simp] theorem inr_fst : inr E F ≫ fst E F = 0 := rfl

theorem prod_sum : (fst E F ≫ inl E F) + (snd E F ≫ inr E F) = 𝟙 _ :=
  hom_ext fun i => VB.prod_sum (E.obj i) (F.obj i)

theorem surj_fst : Surj (fst E F) := surj_split _ _ (inl_fst E F)
theorem surj_snd : Surj (snd E F) := surj_split _ _ (inr_snd E F)
end

def prodLift (a : G ⟶ E) (b : G ⟶ F) : G ⟶ E.prod F :=
  ⟨fun i => VB.prodLift (a.app i) (b.app i), fun f s t w =>
    congrArg₂ VB.prodLift (a.naturality f s t w) (b.naturality f s t w)⟩

@[simp] theorem prodLift_fst (a : G ⟶ E) (b : G ⟶ F) :
    prodLift a b ≫ fst E F = a := rfl

@[simp] theorem prodLift_snd (a : G ⟶ E) (b : G ⟶ F) :
    prodLift a b ≫ snd E F = b := rfl

theorem prod_ext {a b : G ⟶ E.prod F}
    (h : a ≫ fst E F = b ≫ fst E F) (k : a ≫ snd E F = b ≫ snd E F) : a = b :=
  congrArg₂ prodLift h k

section
variable {Z : D ⥤ QP ℚ}

def mapProd (L : VRep X ⥤ VRep Z) [L.Additive] (E F : VRep X) :
    L.obj (E.prod F) ≅ (L.obj E).prod (L.obj F) where
  hom := prodLift (L.map (fst E F)) (L.map (snd E F))
  inv := (fst _ _ ≫ L.map (inl E F)) + (snd _ _ ≫ L.map (inr E F))
  hom_inv_id := by
    rw [comp_add, ← Category.assoc, prodLift_fst, ← Category.assoc _ (snd _ _),
      prodLift_snd, ← L.map_comp, ← L.map_comp, ← L.map_add, prod_sum, L.map_id]
  inv_hom_id := by
    apply prod_ext
    · rw [Category.assoc, prodLift_fst, add_comp, Category.assoc,
        Category.assoc, ← L.map_comp, ← L.map_comp]
      simp
    · rw [Category.assoc, prodLift_snd, add_comp, Category.assoc,
        Category.assoc, ← L.map_comp, ← L.map_comp]
      simp
end

@[instance_reducible]
def leftTensor (T : VRep X) : VRep X ⥤ VRep X :=
  (Functor.curry.obj (tensorF X)).obj T

@[instance_reducible]
def rightTensor (T : VRep X) : VRep X ⥤ VRep X :=
  (Functor.curry.obj (tensorF X)).flip.obj T

instance (T : VRep X) : (leftTensor T).Additive where
  map_add {_ _ f g} := hom_ext fun i => (VB.leftTensor (T.obj i)).map_add (f := f.app i) (g := g.app i)

instance (T : VRep X) : (rightTensor T).Additive where
  map_add {_ _ f g} := hom_ext fun i => (VB.rightTensor (T.obj i)).map_add (f := f.app i) (g := g.app i)

def leftDistrib (E F G : VRep X) :
    E.tensor (F.prod G) ≅ (E.tensor F).prod (E.tensor G) :=
  mapProd (leftTensor E) F G

def rightDistrib (E F G : VRep X) :
    (E.prod F).tensor G ≅ (E.tensor G).prod (F.tensor G) :=
  mapProd (rightTensor G) E F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VRep
