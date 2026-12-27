module
public import Mathlib.Basic.Finite.Prod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdCat

/-!
# Signed tensor product of matrices and diagrams

The sign is `(-1)^(l*r)` where `l` is the stated degree of the second matrix
and `r` is the degree in the *target* of the first matrix (i.e., source
on contravariant realizations).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace DMat

open Dia ProdCat

namespace Tensor

variable {A : Type*}

@[instance_reducible] def fastSign {M : Type} [AddCommGroup M] (l r : ℤ) (x : M) : M :=
  match l with
  | .ofNat .zero => x
  | .ofNat (.succ _) | .negSucc _ => sg (l*r) • x

lemma fastSign_eq {M : Type} [AddCommGroup M] (l r : ℤ) (x : M) :
    fastSign l r x = sg (l*r) • x := by
  cases l with
  | ofNat n =>
    cases n with
    | zero => change x = sg (0*r) • x; simp
    | succ => rfl
  | negSucc => rfl

/-- Insert the sign inside the run, skipping it when `l=0`. -/
@[instance_reducible] def sign (l r : ℤ) (w : Word A) : Word A where
  run f := fastSign l r (w.run f)
  good := by
    simp only [fastSign_eq]
    exact w.good.zsmul _

lemma sign_eq (l r : ℤ) (w : Word A) : sign l r w = sg (l*r) • w :=
  Word.ext fun _ _ _ => fastSign_eq ..

end Tensor

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']
variable {I I' I'' J J' J'' : Type}
  {X : I → C} {X' : I' → C} {X'' : I'' → C}
  {Y : J → C} {Y' : J' → C} {Y'' : J'' → C}
  {p : I → ℤ} {p' : I' → ℤ} {p'' : I'' → ℤ}
  {q : J → ℤ} {q' : J' → ℤ} {q'' : J'' → ℤ}
  {k l k' l' : ℤ}

abbrev objProd (X : I → C) (Y : J → C) (i : I × J) := X i.1 ×ᶜ Y i.2

abbrev degProd (p : I → ℤ) (q : J → ℤ) (i : I × J) := p i.1 + q i.2

/-- Signed tensor. -/
@[instance_reducible] def tensor (p' : I' → ℤ) (l : ℤ) (a : DMat X X') (b : DMat Y Y') :
    DMat (objProd X Y) (objProd X' Y') :=
  fun i => (a i.1).bind fun s =>
    Tensor.sign l (p' s.1) ((b i.2).map fun t => ⟨(s.1,t.1), pm s.2 t.2⟩)

lemma tensor_apply (p' : I' → ℤ) (l : ℤ) (a : DMat X X') (b : DMat Y Y') (i) :
    tensor p' l a b i =
      (a i.1).bind fun s =>
        sg (l * p' s.1) • (b i.2).map fun t => ⟨(s.1,t.1), pm s.2 t.2⟩ := by
  simp [tensor, Tensor.sign_eq]

lemma tensor_apply₀ (p' : I' → ℤ) (a : DMat X X') (b : DMat Y Y') (i) :
    tensor p' 0 a b i =
      (a i.1).bind fun s => (b i.2).map fun t => ⟨(s.1,t.1), pm s.2 t.2⟩ := rfl

section Add

variable (p' l)

@[simp] lemma zero_tensor (b : DMat Y Y') :
    tensor p' l (0 : DMat X X') b = 0 := rfl

@[simp] lemma add_tensor (x y : DMat X X') (b : DMat Y Y') :
    tensor p' l (x + y) b = tensor p' l x b + tensor p' l y b := rfl

@[simp] lemma neg_tensor (x : DMat X X') (b : DMat Y Y') :
    tensor p' l (-x) b = -tensor p' l x b := rfl

@[simp] lemma sub_tensor (x y : DMat X X') (b : DMat Y Y') :
    tensor p' l (x - y) b = tensor p' l x b - tensor p' l y b := rfl

@[simp] lemma nsmul_tensor (n : ℕ) (x : DMat X X') (b : DMat Y Y') :
    tensor p' l (n • x) b = n • tensor p' l x b := rfl

@[simp] lemma zsmul_tensor (n : ℤ) (x : DMat X X') (b : DMat Y Y') :
    tensor p' l (n • x) b = n • tensor p' l x b := rfl

@[simp] lemma tensor_zero (a : DMat X X') :
    tensor p' l a (0 : DMat Y Y') = 0 := by
  funext i
  simp [tensor_apply]

@[simp] lemma tensor_add (a : DMat X X') (x y : DMat Y Y') :
    tensor p' l a (x + y) = tensor p' l a x + tensor p' l a y := by
  funext i
  simp [tensor_apply, smul_add]

@[simp] lemma tensor_neg (a : DMat X X') (x : DMat Y Y') :
    tensor p' l a (-x) = -tensor p' l a x := by
  funext i
  simp [tensor_apply]

@[simp] lemma tensor_sub (a : DMat X X') (x y : DMat Y Y') :
    tensor p' l a (x - y) = tensor p' l a x - tensor p' l a y := by
  funext i
  simp [tensor_apply, smul_sub]

@[simp] lemma tensor_nsmul (a : DMat X X') (n : ℕ) (x : DMat Y Y') :
    tensor p' l a (n • x) = n • tensor p' l a x := by
  funext i
  simp [tensor_apply, smul_comm _ n]

@[simp] lemma tensor_zsmul (a : DMat X X') (n : ℤ) (x : DMat Y Y') :
    tensor p' l a (n • x) = n • tensor p' l a x := by
  funext i
  simp [tensor_apply, smul_comm _ n]

end Add

lemma Deg.tensor {a : DMat X X'} {b : DMat Y Y'} (ha : a.Deg p p' k) (hb : b.Deg q q' l) :
    (tensor p' l a b).Deg (degProd p q) (degProd p' q') (k+l) := by
  intro i
  rw [tensor_apply]
  refine (ha i.1).bind fun s hs => .zsmul ((hb i.2).map fun t ht => ?_) _
  change p i.1 + q i.2 = p' s.1 + q' t.1 + _
  omega

lemma tensor_seq (l l' : ℤ) (a : DMat X X') (b : DMat Y Y')
    {c : DMat X' X''} (hc : c.Deg p' p'' k') (d : DMat Y' Y'') :
    tensor p' l a b ≫ₘ tensor p'' l' c d =
      sg (l*k') • tensor p'' (l+l') (a ≫ₘ c) (b ≫ₘ d) := by
  funext i
  refine Word.ext fun M _ f => ?_
  simp [seq_apply, tensor_apply]
  rw [← Word.run_zsmul_fn]
  refine congrArg _ (funext fun s => ?_)
  rw [Word.run_comm, ← Word.run_zsmul_fn, ← Word.run_zsmul_fn (n := sg (l*k'))]
  refine (hc s.1).congr fun t ht => ?_
  rw [Word.run_zsmul_fn, ht, mul_add, add_mul, add_comm (l * p'' _) (l * k'),
    sg_add, sg_add, mul_smul, mul_smul]

lemma tensor_id (p : I → ℤ) (X : I → C) (Y : J → C) :
    tensor p 0 (id X) (id Y) = id _ := by
  funext i
  simp [tensor_apply₀]

lemma tensor_single₀ (p' : I' → ℤ) (r : I → I') (f : ∀ i, X i ⟶ X' (r i))
    (s : J → J') (g : ∀ j, Y j ⟶ Y' (s j)) :
    tensor p' 0 (single (Y := X') r f) (single (Y := Y') s g) =
      DMat.single (X := objProd X Y) (Y := objProd X' Y')
        (fun i => (r i.1, s i.2)) (fun i => pm (f i.1) (g i.2)) := rfl

lemma tensor_id_right (p' : I' → ℤ) (a : DMat X X') (Y : J → C) (i j) :
    tensor p' 0 a (id Y) (i,j) =
      (a i).map fun s => ⟨(s.1,j), pm s.2 (𝟙 _)⟩ := rfl

lemma tensor_id_left (p : I → ℤ) (l : ℤ) (X : I → C) (b : DMat Y Y') (i j) :
    tensor p l (id X) b (i,j) =
      sg (l * p i) • (b j).map fun s => ⟨(i,s.1), pm (𝟙 _) s.2⟩ := by
  simp [tensor_apply]

@[instance_reducible] def cmp (X : I → C) (Y : J → C) (F : C ⥤ C') :
    DMat (fun i => F.obj (objProd X Y i))
      (objProd (fun i => F.obj (X i)) (fun j => F.obj (Y j))) :=
  diag fun i => ProdCat.cmp F (X i.1) (Y i.2)

lemma tensor_cmp (p' : I' → ℤ) (l : ℤ) (a : DMat X X') (b : DMat Y Y') (F : C ⥤ C') :
    (tensor p' l a b).map F ≫ₘ cmp X' Y' F =
      cmp X Y F ≫ₘ tensor p' l (a.map F) (b.map F) := by
  funext i
  simp [seq_apply, tensor_apply, cmp, map_apply, ProdCat.cmp_natural]

end DMat

namespace Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']
variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

open DMat

@[instance_reducible] def tensorδ (D E : Dia C) :
    DMat (objProd D.X E.X) (objProd D.X E.X) :=
  tensor D.deg 0 D.δ (DMat.id E.X) + tensor D.deg 1 (DMat.id D.X) E.δ

lemma tensorδ_seq (D D' E : Dia C) (l : ℤ)
    {a : DMat D.X D'.X} (ha : a.Deg D.deg D'.deg k) (b : DMat E.X E'.X) :
    tensorδ D E ≫ₘ tensor D'.deg l a b =
      tensor D'.deg l (D.δ ≫ₘ a) b + sg k • tensor D'.deg (l+1) a (E.δ ≫ₘ b) := by
  rw [tensorδ, add_seq, tensor_seq _ _ _ _ ha, tensor_seq _ _ _ _ ha, add_comm 1]
  simp

lemma seq_tensorδ (D' E' : Dia C) (l : ℤ)
    (a : DMat D.X D'.X) (b : DMat E.X E'.X) :
    tensor D'.deg l a b ≫ₘ tensorδ D' E' =
      sg l • tensor D'.deg l (a ≫ₘ D'.δ) b + tensor D'.deg (l+1) a (b ≫ₘ E'.δ) := by
  rw [tensorδ, seq_add, tensor_seq _ _ _ _ D'.δ_deg, tensor_seq _ _ _ _ Deg.id]
  simp

lemma tensorδ_square (D E : Dia C) : tensorδ D E ≫ₘ tensorδ D E = 0 := by
  conv => lhs; lhs; rw [tensorδ]
  rw [add_seq, seq_tensorδ, seq_tensorδ]
  simp [D.δδ, E.δδ]

lemma tensor_closed (f : D.Hom D' k) (g : E.Hom E' l) :
    tensorδ D E ≫ₘ tensor D'.deg l f.mat g.mat =
      sg (k+l) • tensor D'.deg l f.mat g.mat ≫ₘ tensorδ D' E' := by
  rw [seq_tensorδ, tensorδ_seq D D' E l f.deg, f.closed, g.closed,
    zsmul_tensor, tensor_zsmul, smul_add, sg_add, mul_smul, mul_smul, sg_smul_sg]

/-- Product diagram. -/
@[instance_reducible] def tensor (D E : Dia C) : Dia C :=
  .quick (.many (D.I × E.I) (degProd D.deg E.deg)) (objProd D.X E.X) (tensorδ D E)
    ((D.δ_deg.tensor Deg.id).add (Deg.id.tensor E.δ_deg)) (tensorδ_square D E)

lemma X_tensor (D E : Dia C) (i) :
    (D.tensor E).X i = D.X i.1 ×ᶜ E.X i.2 := rfl

lemma deg_tensor (D E : Dia C) (i) :
    (D.tensor E).deg i = D.deg i.1 + E.deg i.2 := rfl

lemma δ_tensor (D E : Dia C) :
    (D.tensor E).δ = tensorδ D E := rfl

lemma δ_tensor_apply (D E : Dia C) (i : D.I) (j : E.I) :
    (D.tensor E).δ (i,j) =
      ((D.δ i).map fun s => ⟨(s.1,j), ProdCat.pm s.2 (𝟙 _)⟩) +
      sg (D.deg i) • ((E.δ j).map fun s => ⟨(i,s.1), ProdCat.pm (𝟙 _) s.2⟩) := by
  rw [δ_tensor, tensorδ, Pi.add_apply, tensor_id_right, tensor_id_left, one_mul]

namespace Hom

/-- Tensor of homogeneous morphisms, sign on contravariant realizations. -/
@[instance_reducible] def tensorDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (D.tensor E).Hom (D'.tensor E') (k+l) :=
  .quick (DMat.tensor D'.deg l f.mat g.mat) (f.deg.tensor g.deg) (tensor_closed f g)

/-- Tensor in degree zero. -/
@[instance_reducible] def tensor (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    D.tensor E ⟶ᵈ D'.tensor E' :=
  f.tensorDeg g

@[instance_reducible] def tensorLeft (g : E.Hom E' k) (D : Dia C) :
    (D.tensor E).Hom (D.tensor E') k :=
  (D.id.tensorDeg g).rez _ (zero_add k)

@[instance_reducible] def tensorRight (f : D.Hom D' k) (E : Dia C) :
    (D.tensor E).Hom (D'.tensor E) k :=
  (f.tensorDeg E.id).rez _ (add_zero k)

@[simp] lemma mat_tensorDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.tensorDeg g).mat = DMat.tensor D'.deg l f.mat g.mat := rfl

@[simp] lemma mat_tensor (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (f.tensor g).mat = DMat.tensor D'.deg 0 f.mat g.mat := rfl

@[simp] lemma mat_tensorLeft (g : E.Hom E' k) (D : Dia C) :
    (g.tensorLeft D).mat = DMat.tensor D.deg k (DMat.id D.X) g.mat := rfl

@[simp] lemma mat_tensorRight (f : D.Hom D' k) (E : Dia C) :
    (f.tensorRight E).mat = DMat.tensor D'.deg 0 f.mat (DMat.id E.X) := rfl

lemma tensorDeg_zero_zero (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    f.tensorDeg g = f.tensor g := rfl

lemma tensorLeft_eq (g : E ⟶ᵈ E') (D : Dia C) :
    g.tensorLeft D = D.id.tensor g := rfl

lemma tensorRight_eq (f : D ⟶ᵈ D') (E : Dia C) :
    f.tensorRight E = f.tensor E.id := rfl

lemma tensorDeg_seq (f : D.Hom D' k) (g : E.Hom E' l)
    (f' : D'.Hom D'' k') (g' : E'.Hom E'' l') :
    ((f.tensorDeg g).seq (f'.tensorDeg g')).rez _ (add_add_add_comm ..) =
      sg (l*k') • (f.seq f').tensorDeg (g.seq g') :=
  ext (tensor_seq _ _ _ _ f'.deg _)

@[simp] lemma tensorDeg_post (f : D.Hom D' k) (g : E.Hom E' l)
    (f' : D' ⟶ᵈ D'') (g' : E' ⟶ᵈ E'') :
    (f.tensorDeg g) ≫ᵈ (f'.tensor g') = (f ≫ᵈ f').tensorDeg (g ≫ᵈ g') := by
  apply ext
  simp [tensor_seq _ _ _ _ f'.deg]

@[simp] lemma tensorDeg_pre (f : D'.Hom D'' k) (g : E'.Hom E'' l)
    (f' : D ⟶ᵈ D') (g' : E ⟶ᵈ E') :
    (f.tensorDeg g).pre (f'.tensor g') = (f.pre f').tensorDeg (g.pre g') := by
  apply ext
  simp [tensor_seq _ _ _ _ f.deg]

@[simp] lemma tensor_post (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (f' : D' ⟶ᵈ D'') (g' : E' ⟶ᵈ E'') :
    (f.tensor g) ≫ᵈ (f'.tensor g') = (f ≫ᵈ f').tensor (g ≫ᵈ g') :=
  tensorDeg_post ..

@[simp] lemma tensor_id (D E : Dia C) :
    D.id.tensor E.id = (D.tensor E).id :=
  ext (DMat.tensor_id ..)

@[simp] lemma tensorLeft_id (D E : Dia C) :
    E.id.tensorLeft D = (D.tensor E).id :=
  tensor_id ..

@[simp] lemma seq_tensorLeft (g : E.Hom E' k) (g' : E'.Hom E'' k') (D : Dia C) :
    (g.seq g').tensorLeft D = (g.tensorLeft D).seq (g'.tensorLeft D) := by
  apply ext
  simp [tensor_seq _ _ _ _ Deg.id]

@[simp] lemma post_tensorLeft (g : E.Hom E' k) (g' : E' ⟶ᵈ E'') (D : Dia C) :
    (g ≫ᵈ g').tensorLeft D = (g.tensorLeft D) ≫ᵈ (g'.tensorLeft D) := by
  apply ext
  simp [tensor_seq _ _ _ _ Deg.id]

@[simp] lemma tensorRight_id (D E : Dia C) :
    D.id.tensorRight E = (D.tensor E).id :=
  tensor_id ..

@[simp] lemma seq_tensorRight (f : D.Hom D' k) (f' : D'.Hom D'' k') (E : Dia C) :
    (f.seq f').tensorRight E = (f.tensorRight E).seq (f'.tensorRight E) := by
  apply ext
  simp [tensor_seq _ _ _ _ f'.deg]

@[simp] lemma post_tensorRight (f : D.Hom D' k) (f' : D' ⟶ᵈ D'') (E : Dia C) :
    (f ≫ᵈ f').tensorRight E = (f.tensorRight E) ≫ᵈ (f'.tensorRight E) := by
  apply ext
  simp [tensor_seq _ _ _ _ f'.deg]

lemma tensorRight_seq_tensorLeft (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.tensorRight E).seq (g.tensorLeft D') = f.tensorDeg g := by
  apply ext
  simp [tensor_seq _ _ _ _ Deg.id]

lemma tensorLeft_seq_tensorRight (f : D.Hom D' k) (g : E.Hom E' l) :
    ((g.tensorLeft D).seq (f.tensorRight E')).rez _ (add_comm ..) =
      sg (l*k) • f.tensorDeg g := by
  apply ext
  simp [tensor_seq _ _ _ _ f.deg]

section Add

@[simp] lemma zero_tensorDeg (g : E.Hom E' l) :
    (0 : D.Hom D' k).tensorDeg g = 0 := rfl

@[simp] lemma add_tensorDeg (x y : D.Hom D' k) (g : E.Hom E' l) :
    (x + y).tensorDeg g = x.tensorDeg g + y.tensorDeg g := rfl

@[simp] lemma neg_tensorDeg (x : D.Hom D' k) (g : E.Hom E' l) :
    (-x).tensorDeg g = -x.tensorDeg g := rfl

@[simp] lemma sub_tensorDeg (x y : D.Hom D' k) (g : E.Hom E' l) :
    (x - y).tensorDeg g = x.tensorDeg g - y.tensorDeg g := rfl

@[simp] lemma nsmul_tensorDeg (n : ℕ) (x : D.Hom D' k) (g : E.Hom E' l) :
    (n • x).tensorDeg g = n • x.tensorDeg g := rfl

@[simp] lemma zsmul_tensorDeg (n : ℤ) (x : D.Hom D' k) (g : E.Hom E' l) :
    (n • x).tensorDeg g = n • x.tensorDeg g := rfl

@[simp] lemma tensorDeg_zero (f : D.Hom D' k) :
    f.tensorDeg (0 : E.Hom E' l) = 0 := by ext : 1; simp

@[simp] lemma tensorDeg_add (f : D.Hom D' k) (x y : E.Hom E' l) :
    f.tensorDeg (x + y) = f.tensorDeg x + f.tensorDeg y := by ext : 1; simp

@[simp] lemma tensorDeg_neg (f : D.Hom D' k) (x : E.Hom E' l) :
    f.tensorDeg (-x) = -f.tensorDeg x := by ext : 1; simp

@[simp] lemma tensorDeg_sub (f : D.Hom D' k) (x y : E.Hom E' l) :
    f.tensorDeg (x - y) = f.tensorDeg x - f.tensorDeg y := by ext : 1; simp

@[simp] lemma tensorDeg_nsmul (f : D.Hom D' k) (n : ℕ) (x : E.Hom E' l) :
    f.tensorDeg (n • x) = n • f.tensorDeg x := by ext : 1; simp

@[simp] lemma tensorDeg_zsmul (f : D.Hom D' k) (n : ℤ) (x : E.Hom E' l) :
    f.tensorDeg (n • x) = n • f.tensorDeg x := by ext : 1; simp

@[simp] lemma zero_tensor (g : E ⟶ᵈ E') :
    (0 : D ⟶ᵈ D').tensor g = 0 := rfl

@[simp] lemma add_tensor (x y : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (x + y).tensor g = x.tensor g + y.tensor g := rfl

@[simp] lemma neg_tensor (x : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (-x).tensor g = -x.tensor g := rfl

@[simp] lemma sub_tensor (x y : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (x - y).tensor g = x.tensor g - y.tensor g := rfl

@[simp] lemma tensor_zero (f : D ⟶ᵈ D') :
    f.tensor (0 : E ⟶ᵈ E') = 0 := by ext : 1; simp

@[simp] lemma tensor_add (f : D ⟶ᵈ D') (x y : E ⟶ᵈ E') :
    f.tensor (x + y) = f.tensor x + f.tensor y := by ext : 1; simp

@[simp] lemma tensor_neg (f : D ⟶ᵈ D') (x : E ⟶ᵈ E') :
    f.tensor (-x) = -f.tensor x := by ext : 1; simp

@[simp] lemma tensor_sub (f : D ⟶ᵈ D') (x y : E ⟶ᵈ E') :
    f.tensor (x - y) = f.tensor x - f.tensor y := by ext : 1; simp

end Add
end Hom

@[instance_reducible] def Iso.tensor (f : D.Iso D') (g : E.Iso E') :
    (D.tensor E).Iso (D'.tensor E') :=
  .quick (f.hom.tensor g.hom) (f.inv.tensor g.inv) (by simp) (by simp)

@[simp] lemma Iso.hom_tensor (f : D.Iso D') (g : E.Iso E') :
    (f.tensor g).hom = f.hom.tensor g.hom := rfl

@[simp] lemma Iso.inv_tensor (f : D.Iso D') (g : E.Iso E') :
    (f.tensor g).inv = f.inv.tensor g.inv := rfl

section Cmp

/-- Comparison of product diagrams. -/
@[instance_reducible] def tensorCmp (D E : Dia C) (F : C ⥤ C') :
    (D.tensor E).map F ⟶ᵈ (D.map F).tensor (E.map F) :=
  .quick₀ (DMat.cmp D.X E.X F) Deg.diag (by
    rw [δ_map, δ_tensor, δ_tensor]
    unfold tensorδ
    erw [DMat.map_add, add_seq, seq_add, tensor_cmp, tensor_cmp, map_id, map_id]
    rfl)

lemma tensorCmp_natural (f : D.Hom D' k) (g : E.Hom E' l) (F : C ⥤ C') :
    (f.tensorDeg g).map F ≫ᵈ D'.tensorCmp E' F =
      ((f.map F).tensorDeg (g.map F)).pre (D.tensorCmp E F) :=
  Hom.ext (tensor_cmp ..)

lemma tensorCmp_natural₀ (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (F : C ⥤ C') :
    (f.tensor g).map F ≫ᵈ D'.tensorCmp E' F =
      D.tensorCmp E F ≫ᵈ (f.map F).tensor (g.map F) :=
  tensorCmp_natural ..

lemma mat_tensorCmp (D E : Dia C) (F : C ⥤ C') :
    (D.tensorCmp E F).mat = cmp D.X E.X F := rfl

lemma tensorCmp_identity (D E : Dia C) :
    D.tensorCmp E (𝟭 C) = (D.tensor E).id := by
  apply Hom.ext
  funext i
  rw [mat_tensorCmp, DMat.cmp, diag_apply, ProdCat.cmp_identity]
  rfl

lemma tensorCmp_comp (D E : Dia C) (F : C ⥤ C') (G : C' ⥤ C'') :
    D.tensorCmp E (F ⋙ G) =
      (D.tensorCmp E F).map G ≫ᵈ (D.map F).tensorCmp (E.map F) G := by
  apply Hom.ext
  funext i
  rw [mat_tensorCmp, DMat.cmp, diag_apply, ProdCat.cmp_comp]
  rfl

lemma tensorCmp_nat (D E : Dia C) {F G : C ⥤ C'} (η : F ⟶ G) :
    (D.tensor E).nat η ≫ᵈ D.tensorCmp E G =
      D.tensorCmp E F ≫ᵈ (D.nat η).tensor (E.nat η) := by
  apply Hom.ext
  funext i
  exact congrArg
    (fun p => (Word.single ⟨i,p⟩ :
      Word (Σ j : D.I × E.I, F.obj (D.X i.1 ×ᶜ E.X i.2) ⟶
        G.obj (D.X j.1) ×ᶜ G.obj (E.X j.2))))
    (ProdCat.cmp_nat η (D.X i.1) (E.X i.2))

def tensorCmpIso (D E : Dia C) (F : C ⥤ C') (h : ProdCat.Preserves F) :
    ((D.tensor E).map F).Iso ((D.map F).tensor (E.map F)) := by
  letI : ∀ X Y, IsIso (ProdCat.cmp F X Y) := h
  let g : DMat (objProd (fun i => F.obj (D.X i)) (fun j => F.obj (E.X j)))
      (fun i : D.I × E.I => F.obj (D.X i.1 ×ᶜ E.X i.2)) :=
    diag fun i => inv (ProdCat.cmp F (D.X i.1) (E.X i.2))
  refine .ofMat (D.tensorCmp E F) g Deg.diag ?_ ?_
  all_goals
    funext i
    simp [seq_apply, mat_tensorCmp, DMat.cmp, g]

@[simp] lemma hom_tensorCmpIso (D E : Dia C) (F : C ⥤ C') (h : ProdCat.Preserves F) :
    (D.tensorCmpIso E F h).hom = D.tensorCmp E F := rfl

end Cmp
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
