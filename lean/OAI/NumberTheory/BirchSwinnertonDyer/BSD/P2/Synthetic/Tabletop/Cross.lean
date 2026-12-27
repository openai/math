module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Tabletop.Act

/-!
Tensoring realizations along the disjoint-axes Kronecker product.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
    [MonoidalCategory C] [TensorExact C]
variable {W : Wire C} {f : ℝ} {A I J K : Type}

open OAI.NumberTheory.BirchSwinnertonDyer (CategoryTheory.End.coeHom)
open Test Box Log
namespace Tabletop

variable {D : Type*} [Category* D] [Abelian D] [Length D]
variable [Length.Complete C] [SymmetricCategory C]
variable (t : Tabletop W f A D)

attribute [local instance] Abelian.hasFiniteBiproducts

variable (e : (I ⊕ J) ≃ K) (k : K ↪ A)

abbrev left := (lhs e).trans k
abbrev right := (rhs e).trans k

lemma fork : Forked (Set.range (left e k)) (Set.range (right e k)) (Set.range k) where
  left := by rintro _ ⟨i,rfl⟩; exact ⟨lhs e i,rfl⟩
  right := by rintro _ ⟨i,rfl⟩; exact ⟨rhs e i,rfl⟩
  disjoint := Set.disjoint_left.mpr (by
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    cases e.injective (k.injective h))

variable [Finite I] [Finite J] [Finite K]

lemma find_pair (a : t.S k) (x : t.S (left e k)) (y : t.S (right e k))
    (h : a.val = x.val * y.val) :
    t.find k a = join e (t.find _ x) (t.find _ y) :=
  t.bench.inj k (by rw [t.bench.compat]; simp [find,h,left,right])

variable (u : K → Label W)

def piece : coeff u ≅ coeff (u ∘ lhs e) ⊗ coeff (u ∘ rhs e) :=
  tensorPi.byTwo e (fun i => (u i).wire.obj Pole.H)

lemma act_pair (a : t.S k) (x : t.S (left e k)) (y : t.S (right e k))
    (h : a.val = x.val * y.val) :
    (piece e u).hom ≫ ((t.act (left e k) _ x).coeHom ⊗ₘ
        (t.act (right e k) _ y).coeHom) ≫ (piece e u).inv =
      (t.act k u a).coeHom := by
  let b := tensorPi.byTwo e (fun _ => W.obj Pole.H)
  have sq : mixInc u (ref K) ≫ b.hom =
      (piece e u).hom ≫ (mixInc (u ∘ lhs e) (ref I) ⊗ₘ mixInc (u ∘ rhs e) (ref J)) :=
    tensorPi.byTwo_naturality e (fun i => (u i).inc.app Pole.H)
  erw [← cancel_mono (mixInc u (ref K) ≫ b.hom), act_inc_assoc,
    find_pair t e k a x y h]
  change _ = _ ≫ (b.hom ≫ (_ ⊗ₘ _) ≫ b.inv) ≫ b.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, sq, Iso.inv_hom_id_assoc]
  erw [tensorHom_comp_tensorHom, act_inc, act_inc, ← tensorHom_comp_tensorHom,
    ← Category.assoc, ← sq, Category.assoc]

abbrev cross : Kronecker (RawOver.ctrl (t.S (left e k))) (RawOver.ctrl (t.S (right e k)))
    (RawOver.ctrl (t.S k)) := t.bench.M.kron (fork e k)

local notation "L" => left e k
local notation "R'" => right e k
local notation "F" => t.mat (left e k) (u ∘ lhs e)
local notation "G" => t.mat (right e k) (u ∘ rhs e)
local notation "Jt" => t.cross e k

variable (X : RawOver (t.S (left e k))) (Y : RawOver (t.S (right e k)))

@[instance_reducible]
def woven : Raw.Frame (t.act k u) ((RawOver.restrict _).obj ((Jt).obj X Y)) where
  obj := (F X).obj ⊗ (G Y).obj
  incl i := (piece e u).hom ≫ ((F X).incl i.1 ⊗ₘ (G Y).incl i.2)
  proj i := ((F X).proj i.1 ⊗ₘ (G Y).proj i.2) ≫ (piece e u).inv
  incl_proj i j := by
    rw [Category.assoc, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
      Raw.Frame.incl_proj, Raw.Frame.incl_proj]
    exact t.act_pair e k u _ _ _ rfl
  total := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom]
    erw [Fintype.sum_prod_type]
    simp only [← tensor_sum, ← sum_tensor]
    erw [(F X).total,(G Y).total,id_tensorHom_id]

lemma woven_map {X' Y'} (p : X ⟶ X') (q : Y ⟶ Y') :
    (t.woven e k u X Y).map (t.woven e k u X' Y')
      ((RawOver.restrict _).map ((Jt).map p q)) =
    ((t.run L (u ∘ lhs e)).map p ⊗ₘ (t.run R' (u ∘ rhs e)).map q) := by
  let mp := (RawOver.restrict _).map p
  let mq := (RawOver.restrict _).map q
  refine (t.woven e k u X Y).entry_ext _ fun i j => ?_
  rw [Raw.Frame.incl_map_proj]
  change _ =
    ((piece e u).hom ≫ ((F X).incl i.1 ⊗ₘ (G Y).incl i.2)) ≫
    ((F X).map (F X') mp ⊗ₘ (G Y).map (G Y') mq) ≫
    ((F X').proj j.1 ⊗ₘ (G Y').proj j.2) ≫ (piece e u).inv
  rw [Category.assoc, ← Category.assoc _ (_ ⊗ₘ _) (piece e u).inv,
    tensorHom_comp_tensorHom, ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
    Raw.Frame.incl_map_proj, Raw.Frame.incl_map_proj]
  symm
  exact t.act_pair e k u _ _ _ (by
    change ((Jt).map p q).mat () j i = _
    rw [Kronecker.mat_map]
    rfl)

def combine :
    ((t.run L (u ∘ lhs e)).obj X ⊗ (t.run R' (u ∘ rhs e)).obj Y) ≅
      (t.run k u).obj ((Jt).obj X Y) :=
  (t.woven e k u X Y).transportIso (t.mat k u _) (.refl _) (by simp [Raw.Frame.Compatible])

@[reassoc] lemma combine_natural {X' Y'} (p : X ⟶ X') (q : Y ⟶ Y') :
    ((t.run L (u ∘ lhs e)).map p ⊗ₘ (t.run R' (u ∘ rhs e)).map q) ≫
      (t.combine e k u X' Y').hom =
    (t.combine e k u X Y).hom ≫ (t.run k u).map ((Jt).map p q) := by
  erw [← t.woven_map e k u X Y p q]
  exact (t.woven e k u X Y).transport_natural _ (t.mat k u _) (t.mat k u _) (𝟙 _)
    (by simp [Raw.Frame.Compatible]) (by simp [Raw.Frame.Compatible]) _ (by simp)

abbrev pin : (Jt).obj (t.one L) (t.one R') ⟶ t.one k :=
  ((Jt).lunit (t.bench.M.enlarge (fork e k).right) (t.one R')).hom

lemma combine_unit :
    (piece e u).hom ≫ ((t.unit L (u ∘ lhs e)).hom ⊗ₘ (t.unit R' (u ∘ rhs e)).hom) ≫
      (t.combine e k u (t.one L) (t.one R')).hom ≫ (t.run k u).map (t.pin e k) =
    (t.unit k u).hom := by
  let m := (RawOver.restrict _).map (t.pin e k)
  let U := t.woven e k u (t.one L) (t.one R')
  let V := t.mat k u ((Jt).obj (t.one L) (t.one R'))
  let Z := t.mat k u (t.one k)
  erw [← Category.assoc]
  change U.incl ((),()) ≫ U.transport V (𝟙 _) ≫ V.map Z m = Z.incl ()
  rw [U.incl_transport_assoc _ _ (by simp [Raw.Frame.Compatible]),Category.id_comp]
  refine Z.proj_ext (fun _ => ?_)
  rw [Category.assoc, Raw.Frame.incl_map_proj, Z.incl_proj]
  rfl

end Tabletop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic
