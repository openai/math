module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Kunneth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Pair.Kunneth
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Künneth criterion for the evaluation of products on diagrams

For linear theories over a field: vertexwise Künneth property implies
Künneth for the evaluated pairing. Over a commutative ring, corresponding
criteria that the map from the tensor product of complexes be an isomorphism
or a quasi-isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Dia Function

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Theory

variable (R : Type) [CommRing R] (T : Theory C) (U : Theory C')
  [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
  [T.Linear R] [U.Linear R]

/-- External tensor product of two theories. -/
@[instance_reducible] def box : Theory (C × C') where
  obj Z := DG.tensor R (T.obj Z.1) (U.obj Z.2)
  pull f := DG.tensor.mapL₀ R _ _ (T.pull_linear R f.1) (U.pull_linear R f.2)
  pull_id X z := by
    simp
    induction z using DG.tensor.induction <;> simp [*]
  pull_comp f g z := by
    simp
    induction z using DG.tensor.induction <;> simp [*]

instance (Z) : Module R ((box R T U).obj Z) :=
  (inferInstance : Module R (DG.tensor R (T.obj Z.1) (U.obj Z.2)))

instance : (box R T U).Linear R where
  obj Z := (inferInstance : (DG.tensor R (T.obj Z.1) (U.obj Z.2)).Linear R)
  pull f := DG.tensor.mapL₀_linear R _ _ (T.pull_linear R f.1) (U.pull_linear R f.2)

@[instance_reducible] def tmul : Bipair T U (box R T U) where
  app X Y := DG.tmul R (T.obj X) (U.obj Y)
  natural f g x y := DG.tensor.mapL₀_tmul R _ _ (T.pull_linear R f) (U.pull_linear R g) x y

lemma tmul_bilinear : (tmul R T U).Bilinear R :=
  fun X Y => DG.tmul_bilinear R (T.obj X) (U.obj Y)

def tensorEval (D : Dia C) (E : Dia C') :
    (DG.tensor R (D.eval T) (E.eval U)).Hom ((D.box E).eval (box R T U)) :=
  ((tmul R T U).eval D E).liftTensor ((tmul_bilinear R T U).eval D E).balanced

lemma tensorEval_tmul (D : Dia C) (E : Dia C') (x y) :
    tensorEval R T U D E (DG.tmul _ _ _ x y) = (tmul R T U).eval D E x y :=
  DG.Pair.liftTensor_tmul ..

lemma tensorEval_linear (D : Dia C) (E : Dia C') :
    (tensorEval R T U D E).Linear R :=
  ((tmul_bilinear R T U).eval D E).linear_liftTensor

open scoped TensorProduct

private theorem tensor_pi_bijective
    {I J : Type} [Finite I] [Finite J]
    {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (a : I → Type) (b : J → Type)
    [∀ i, AddCommGroup (a i)] [∀ i, Module R (a i)]
    [∀ j, AddCommGroup (b j)] [∀ j, Module R (b j)]
    (f : A ⊗[R] B →+ C)
    (eA : A ≃ₗ[R] (∀ i, a i))
    (eB : B ≃ₗ[R] (∀ j, b j))
    (eC : C ≃ₗ[R] (∀ i : I × J, a i.1 ⊗[R] b i.2))
    (p : ∀ i, J → (a i ≃ₗ[R] a i))
    (h : ∀ x y i j, eC (f (x ⊗ₜ y)) (i,j) = (p i j (eA x i)) ⊗ₜ (eB y j)) :
    Bijective f := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := TensorProduct.congr eA eB ≪≫ₗ TensorProduct.piLeft R _ _ ≪≫ₗ
    LinearEquiv.piCongrRight fun i =>
      TensorProduct.piRight R R _ _ ≪≫ₗ
        LinearEquiv.piCongrRight fun j => TensorProduct.congr (p i j) (LinearEquiv.refl R _)
  let c : C ≃ₗ[R] (∀ i j, a i ⊗[R] b j) :=
    eC ≪≫ₗ
      { toFun := fun z i j => z (i,j)
        invFun := fun z i => z i.1 i.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have g : c ∘ f = ⇑e := by
    funext z
    induction z with
    | tmul x y =>
      funext i j
      exact h x y i j
    | add z z' ih ih' =>
      simp only [Function.comp_apply, map_add] at *
      rw [ih, ih']
  apply (c.bijective.of_comp_iff' _).mp
  rw [g]
  exact e.bijective

omit [T.Linear R] in
private def rows (D : Dia C) : D.eval T ≃ₗ[R] ∀ i, T.obj (D.X i) where
  __ := D.get T
  map_smul' := D.get_smul T
  invFun := D.pack T
  left_inv := D.pack_get T
  right_inv := D.get_pack T

private def parity (A : DG) [Module R A] [A.Linear R] (n : ℤ) : A ≃ₗ[R] A where
  __ := A.par n
  map_smul' := A.par_smul n
  invFun := A.par n
  left_inv := A.par_par n
  right_inv := A.par_par n

lemma tensorEval_bijective (D : Dia C) (E : Dia C') :
    Bijective (tensorEval R T U D E) := by
  refine tensor_pi_bijective R
    (fun i => T.obj (D.X i)) (fun j => U.obj (E.X j))
    (tensorEval R T U D E).toAddMonoidHom
    (rows R T D) (rows R U E) (rows R (box R T U) (D.box E))
    (fun i j => parity R _ (E.deg j)) (fun x y i j => ?_)
  change (D.box E).get _ (tensorEval R T U D E (DG.tmul _ _ _ x y)) (i,j) = _
  rw [tensorEval_tmul]
  rfl

end Theory

namespace Bipair.Bilinear

variable {R : Type} [CommRing R]
  {T : Theory C} {U : Theory C'} {V : Theory (C × C')}
  [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
  [T.Linear R] [U.Linear R]
  {p : Bipair T U V}

def liftTensor (h : p.Bilinear R) : (Theory.box R T U).Hom V where
  app Z := (p.app Z.1 Z.2).liftTensor (h _ _).balanced
  natural {Z Z'} f z := by
    change (p.app _ _).liftTensor _ (DG.tensor.mapL₀ R (T.pull f.1) (U.pull f.2) _ _ z) =
      V.pull f ((p.app _ _).liftTensor _ z)
    induction z using DG.tensor.induction with
    | add => simp [*]
    | tmul x y =>
      simp
      exact (p.natural f.1 f.2 x y).symm

lemma liftTensor_linear (h : p.Bilinear R) : h.liftTensor.Linear R :=
  fun Z => (h Z.1 Z.2).linear_liftTensor

lemma liftTensor_tmul (h : p.Bilinear R) (X Y x y) :
    h.liftTensor.app (X,Y) (DG.tmul _ _ _ x y) = p.app X Y x y :=
  DG.Pair.liftTensor_tmul ..

lemma liftTensor_eval (h : p.Bilinear R) (D : Dia C) (E : Dia C') :
    (p.eval D E).liftTensor (h.eval D E).balanced =
      (h.liftTensor.eval (D.box E)).comp (Theory.tensorEval R T U D E) := by
  refine DG.tensor.hom_ext (fun x y => ?_)
  rw [DG.Pair.liftTensor_tmul, DG.Hom.comp_apply, Theory.tensorEval_tmul]
  refine eval_ext fun ⟨i,j⟩ => ?_
  rw [Theory.Hom.get_eval₀, get_eval, get_eval]
  exact (h.liftTensor_tmul _ _ _ _).symm

lemma eval_bijective (h : p.Bilinear R) (D : Dia C) (E : Dia C')
    (hb : ∀ i j, Bijective ((p.app (D.X i) (E.X j)).liftTensor (h _ _).balanced)) :
    Bijective ((p.eval D E).liftTensor (h.eval D E).balanced) := by
  rw [h.liftTensor_eval]
  exact (h.liftTensor.eval_bijective (D.box E) (fun i => hb i.1 i.2)).comp (Theory.tensorEval_bijective ..)

lemma eval_qi (h : p.Bilinear R) (D : Dia C) (E : Dia C')
    (hq : ∀ i j, ((p.app (D.X i) (E.X j)).liftTensor (h _ _).balanced).QI) :
    ((p.eval D E).liftTensor (h.eval D E).balanced).QI := by
  rw [h.liftTensor_eval]
  exact (h.liftTensor.eval_qi (D.box E) (fun i => hq i.1 i.2)).comp
    (DG.Hom.qi_of_bijective _ (Theory.tensorEval_bijective ..))

variable {K : Type} [Field K]
  [∀ X, Module K (T.obj X)] [∀ X, Module K (U.obj X)] [∀ X, Module K (V.obj X)]
  [T.Linear K] [U.Linear K] [V.Linear K]

lemma eval_kunneth (h : p.Bilinear K) (D : Dia C) (E : Dia C')
    (hk : ∀ i j, (p.app (D.X i) (E.X j)).Kunneth K) :
    (p.eval D E).Kunneth K :=
  (DG.Pair.kunneth_iff (h.eval D E)).mpr
    (h.eval_qi D E (fun i j => (DG.Pair.kunneth_iff (h _ _)).mp (hk i j)))

end Bipair.Bilinear

namespace Theory.Pair.Bilinear

variable [ProdCat C]
variable {R : Type} [CommRing R]
  {T : Theory C} {U : Theory C} {V : Theory C}
  [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
  [T.Linear R] [U.Linear R]
  {p : T.Pair U V}

lemma eval_pre_kunneth_iff [ProdCat C'] [V.Linear R] (h : p.Bilinear R)
    (F : C' ⥤ C) (hF : ProdCat.Preserves F) (D E : Dia C') :
    ((p.pre F).eval D E).Kunneth R ↔ (p.eval (D.map F) (E.map F)).Kunneth R := by
  let e := D.tensorCmpIso E F hF
  have hq : ((p.pre F).eval D E) =
      (p.eval (D.map F) (E.map F)).post (e.hom.eval V) :=
    DG.Pair.ext (p.eval_pre F D E)
  rw [hq]
  exact DG.Pair.kunneth_post_iff _ (h.eval (D.map F) (E.map F))
    (e.hom.eval_linear V R) (DG.Hom.qi_of_bijective _ (e.eval_bijective V))

lemma eval_bijective (h : p.Bilinear R) (D : Dia C) (E : Dia C)
    (hb : ∀ i j, Bijective ((p.outer (D.X i) (E.X j)).liftTensor (h.outer _ _).balanced)) :
    Bijective ((p.eval D E).liftTensor (h.eval D E).balanced) :=
  h.bipair.eval_bijective D E hb

lemma eval_qi (h : p.Bilinear R) (D : Dia C) (E : Dia C)
    (hq : ∀ i j, ((p.outer (D.X i) (E.X j)).liftTensor (h.outer _ _).balanced).QI) :
    ((p.eval D E).liftTensor (h.eval D E).balanced).QI :=
  h.bipair.eval_qi D E hq

variable {K : Type} [Field K]
  [∀ X, Module K (T.obj X)] [∀ X, Module K (U.obj X)] [∀ X, Module K (V.obj X)]
  [T.Linear K] [U.Linear K] [V.Linear K]

lemma eval_kunneth (h : p.Bilinear K) (D : Dia C) (E : Dia C)
    (hk : ∀ i j, (p.outer (D.X i) (E.X j)).Kunneth K) :
    (p.eval D E).Kunneth K :=
  (DG.Pair.kunneth_iff (h.eval D E)).mpr
    (h.eval_qi D E (fun i j => (DG.Pair.kunneth_iff (h.outer _ _)).mp (hk i j)))

end Theory.Pair.Bilinear

namespace Theory

variable (C) (A : DG)
  {R : Type} [CommRing R] [Module R A]

@[instance_reducible] def constant : Theory C where
  obj _ := A
  pull _ := A.id
  pull_id _ _ := rfl
  pull_comp _ _ _ := rfl

instance (X) : Module R ((constant C A).obj X) := (inferInstance : Module R A)

instance [A.Linear R] : (constant C A).Linear R where
  obj _ := (inferInstance : A.Linear R)
  pull _ _ _ := rfl

end Theory

namespace Drum

variable {R : Type} [CommRing R]
  {A : DG} {U V : Theory C'}
  [Module R A] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
  {p : Drum A U V}

variable (C) in
@[instance_reducible] def bipair (p : Drum A U V) :
    Bipair (Theory.constant C A) U (V.pre (CategoryTheory.Prod.snd C C')) where
  app _ Y := p.app Y
  natural _ g _ _ := p.natural g _ _

namespace Bilinear

variable (C) in
lemma bipair (h : p.Bilinear R) : (p.bipair C).Bilinear R :=
  fun _ Y => h Y

variable [A.Linear R] [U.Linear R]

lemma bipair_liftTensor (h : p.Bilinear R) (X : C) (E : Dia C') :
    ((p.bipair C).eval (of X) E).liftTensor ((h.bipair C).eval (of X) E).balanced =
      ((ofBox X E).hom.eval (V.pre (CategoryTheory.Prod.snd C C'))).comp
        ((p.eval E).liftTensor (h.eval E).balanced) := by
  refine DG.tensor.hom_ext fun x y => ?_
  simp only [DG.Pair.liftTensor_tmul]
  exact (p.bipair C).eval_of_left X E x y

lemma eval_bijective (h : p.Bilinear R) (E : Dia C')
    (hb : ∀ j, Bijective ((p.app (E.X j)).liftTensor (h _).balanced)) :
    Bijective ((p.eval E).liftTensor (h.eval E).balanced) := by
  have t := (h.bipair (Type)).eval_bijective (of Unit) E (fun _ j => hb j)
  rw [h.bipair_liftTensor] at t
  have e := ((ofBox Unit E).eval_bijective (V.pre (CategoryTheory.Prod.snd (Type) C')))
  exact (e.of_comp_iff' _).mp t

lemma eval_qi (h : p.Bilinear R) (E : Dia C')
    (hq : ∀ j, ((p.app (E.X j)).liftTensor (h _).balanced).QI) :
    ((p.eval E).liftTensor (h.eval E).balanced).QI := by
  have t := (h.bipair (Type)).eval_qi (of Unit) E (fun _ j => hq j)
  rw [h.bipair_liftTensor] at t
  have e := ((ofBox Unit E).eval_bijective (V.pre (CategoryTheory.Prod.snd (Type) C')))
  exact (DG.Hom.qi_of_bijective _ e).comp_left_iff.mp t

variable {K : Type} [Field K]
  [Module K A] [∀ X, Module K (U.obj X)] [∀ X, Module K (V.obj X)]
  [A.Linear K] [U.Linear K] [V.Linear K]

lemma eval_kunneth (h : p.Bilinear K) (E : Dia C')
    (hk : ∀ j, (p.app (E.X j)).Kunneth K) :
    (p.eval E).Kunneth K :=
  (DG.Pair.kunneth_iff (h.eval E)).mpr
    (h.eval_qi E (fun j => (DG.Pair.kunneth_iff (h _)).mp (hk j)))

end Bilinear
end Drum
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
