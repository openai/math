import OAI.CategoryTheory.BigradedDG.OneObject

/-!
These small differential graded categories are enriched in bigraded complexes over the complex
numbers.
-/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex
open BigradedDG
noncomputable section

structure DGCategory extends Semicategory where
  units : toSemicategory.Units

instance : CoeOut DGCategory Semicategory := ⟨DGCategory.toSemicategory⟩

namespace DGCategory
variable (A : DGCategory)

@[inline] abbrev unit := A.units.u
lemma unit_deg {a} : A.unit a ∈ (A.homComplex a a).G 0 := A.units.deg a
lemma unit_closed (a) : (A.homComplex a a).d (A.unit a) = 0 := A.units.d a
@[simp] lemma id_comp {a b} (f : A.homComplex a b) : (A.comp a a b).e f (A.unit a) = f := A.units.before _ _ f
@[simp] lemma comp_id {a b} (f : A.homComplex a b) : (A.comp a b b).e (A.unit b) f = f := A.units.after _ _ f

def op : DGCategory where
  toSemicategory := (A:Semicategory).op
  units := {
    u := A.units.u
    deg := A.units.deg
    d := A.units.d
    after a b f := by
      change (A.comp b b a).braided.e (A.unit b) f = f
      induction f using (A.homComplex b a).cx.toGrading.induction with
      | H i f h => erw [Pairing.braided_apply _ h A.unit_deg,A.id_comp];simp [koszulSign]
      | A f g h k => rw [map_add,h,k]
    before a b f := by
      change (A.comp b a a).braided.e f (A.unit a)=f
      induction f using (A.homComplex b a).cx.toGrading.induction with
      | H i f h => erw [Pairing.braided_apply _ A.unit_deg h,A.comp_id];simp [koszulSign]
      | A f g h k => rw [map_add,LinearMap.add_apply,h,k] }

end DGCategory

structure DGFunctor (A B : DGCategory) where
  obj : A.Obj → B.Obj
  map : ∀ a b, Hom (A.homComplex a b) (B.homComplex (obj a) (obj b))
  map_comp : ∀ {a b c} x y, map a c ((A.comp a b c).e x y) =
                                (B.comp (obj a) (obj b) (obj c)).e (map b c x) (map a b y)
  map_unit : ∀ a, map a a (A.unit a) = B.unit (obj a)

namespace DGFunctor
variable {A B C : DGCategory}

def id (A : DGCategory) : DGFunctor A A where
  obj := _root_.id
  map a b := (A.homComplex a b).id
  map_comp _ _ := rfl
  map_unit _ := rfl

def comp (G : DGFunctor B C) (F : DGFunctor A B) : DGFunctor A C where
  obj a := G.obj (F.obj a)
  map a b := (G.map (F.obj a) (F.obj b)).comp (F.map a b)
  map_comp := by simp [F.map_comp,G.map_comp]
  map_unit := by simp [F.map_unit,G.map_unit]

end DGFunctor

end

end OAI.CategoryTheory.DGCat

namespace OAI.CategoryTheory.DGCat

open BigradedDG OAI.Algebra.BigradedComplex
noncomputable section

variable {A B C D E G H : DGCategory}
/-- Tensor product of differential graded categories. -/
abbrev DGCategory.tensor (A B : DGCategory) : DGCategory where
  toSemicategory := (A:Semicategory).prod B
  units := A.units.prod B.units
lemma DGCategory.comp_prod (a b c : (A.tensor B).Obj) {i j x y}
    (hx : x ∈ (B.homComplex b.2 c.2).G i) (hy : y ∈ (A.homComplex a.1 b.1).G j) u v :
    ((A.tensor B).comp a b c).e ((product _ _).e u x) ((product _ _).e y v) =
      koszulSign i j • (product _ _).e ((A.comp a.1 b.1 c.1).e u y) ((B.comp a.2 b.2 c.2).e x v) :=
  Semicategory.comp_product _ _ _ hx hy _ _
lemma DGCategory.prod_unit (a : (A.tensor B).Obj) : (A.tensor B).unit a = (product _ _).e (A.unit a.fst) (B.unit a.snd) := rfl

namespace DGFunctor
lemma ext' {F G : DGFunctor A B} (e : F.obj = G.obj) (h : ∀ a b, HEq (F.map a b) (G.map a b)) : F = G := by
  cases F; cases G
  obtain rfl := e
  simp_all only [heq_eq_eq]
  congr!; ext
  exact h _ _
lemma ext_cast {F G : DGFunctor A B} (e : ∀ a, F.obj a = G.obj a) (h : ∀ a b, HEq (F.map a b) (G.map a b)) : F = G := ext' (funext e) h

def tensor (F : DGFunctor A C) (L : DGFunctor B D) : DGFunctor (A.tensor B) (C.tensor D) where
  obj := fun x => (F.obj x.1, L.obj x.2)
  map := fun a b => Tensor.map (F.map a.1 b.1) (L.map a.2 b.2)
  map_comp := by
    intro a b c x y
    induction x using Tensor.ind with
    | ha x x' h k =>
      simp [*]
    | hp x x' i j hx hx' =>
      induction y using Tensor.ind with
      | ha y y' h k =>
        simp [*]
      | hp y y' k k' hy hy'=>

        change Tensor.map _ _ (((A.tensor B).comp a b c).e _ _) = _
        rw [DGCategory.comp_prod _ _ _ hx' hy,CochainMap.map_smul,Tensor.map_prod,Tensor.map_prod,Tensor.map_prod,
          DGCategory.comp_prod _ _ _ ((L.map _ _).preservesDegree hx') ((F.map _ _).preservesDegree hy), F.map_comp, L.map_comp]
  map_unit := by
    intro a; rw [DGCategory.prod_unit,Tensor.map_prod,F.map_unit,L.map_unit]; rfl

@[simp] lemma tensor_apply (F : DGFunctor A C) (L : DGFunctor B D) (a b : (A.tensor B).Obj) x y :
   (F.tensor L).map a b ((product (A.homComplex a.1 b.1) (B.homComplex a.2 b.2)).e x y) =
    (product _ _).e (F.map a.1 b.1 x) (L.map a.2 b.2 y) := Tensor.map_prod ..

theorem tensor_comp (p : DGFunctor C E) (q : DGFunctor D H) (F : DGFunctor A C) (L : DGFunctor B D) :
    (p.tensor q).comp (F.tensor L) = (p.comp F).tensor (q.comp L) :=
  ext' rfl (fun _ _ => heq_of_eq (Tensor.comp ..))
@[simp] lemma tensor_id (A B : DGCategory) : DGFunctor.tensor (id A) (id B) = id (A.tensor B) := by
  refine ext' rfl fun a b => ?_
  exact heq_of_eq Tensor.id

def braiding (A B : DGCategory) : DGFunctor (A.tensor B) (B.tensor A) where
  obj x := (x.2,x.1)
  map _ _ := Tensor.symmH _ _
  map_comp := by
    intro a b c x y
    induction x using Tensor.ind with
    | ha x y h k =>
      simp [*]
    | hp x x' i j hx hx' =>
      induction y using Tensor.ind with
      | ha x y h k =>
        simp [*]
      | hp y y' k k' hy hy' =>
        rw [DGCategory.comp_prod _ _ _ hx' hy, CochainMap.map_smul,
          Tensor.symmH_eq _ _ ((A.comp _ _ _).deg hx hy) ((B.comp _ _ _).deg hx' hy'),
          Tensor.symmH_eq _ _ hx hx', Tensor.symmH_eq _ _ hy hy',map_smul,
          map_smul,LinearMap.smul_apply,DGCategory.comp_prod _ _ _ hx hy',
          koszulSign_add, add_koszulSign, add_koszulSign, koszulSign_comm j k, smul_smul, smul_smul, smul_smul]
        congr 1
        calc
          _ = (koszulSign k j * koszulSign k j) * (koszulSign i j * (koszulSign k k' * koszulSign i k')) := by ac_rfl
          _ = _ := by rw [koszulSign_sq,one_mul]; ac_rfl
  map_unit := by
    intro a; rw [DGCategory.prod_unit,Tensor.symmH_eq _ _ A.unit_deg B.unit_deg, koszulSign_zero, one_smul]; rfl

@[simp] lemma braiding_braiding (A B : DGCategory) : (braiding B A).comp (braiding A B) = id (A.tensor B) := by
  refine ext' rfl fun a b => heq_of_eq ?_
  apply CochainMap.eq_of_apply_eq; intro x
  exact Tensor.symmH_cancel _ _ _
end DGFunctor

end

end OAI.CategoryTheory.DGCat

/-! ## Tensor unit -/

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
section

namespace TensorUnit

open LinearMap Submodule

/-- Chain concentrated in bidegree `(0,0)` with zero differential. -/
def trivialGrading (R : Type) [AddCommGroup R] [Module ℂ R] : Grading ℂ R where
  proj i := by exact if i = 0 then (LinearMap.id : R →ₗ[ℂ] R) else 0
  proj_idempotent i := by split_ifs <;> simp
  proj_orthogonal i j x h := by
    by_cases e : i=0
    · subst i; simp [Ne.symm h]
    simp [e]
  spans p a g x := g 0 x (by simp)

abbrev scalarComplex : Cochain := {
  V := ℂ
  group := inferInstanceAs (AddCommGroup ℂ)
  mod := inferInstanceAs (Module ℂ ℂ)
  cx := (Cochain.zeroDifferential (trivialGrading ℂ)).cx }
lemma mem_degree_zero (x : scalarComplex) : x ∈ scalarComplex.G 0 := by
  refine (trivialGrading ℂ).mem_component.mpr ?_
  simp [trivialGrading]
lemma eq_zero_of_degree_ne_zero {i} (d : i≠0) {x : scalarComplex} (hx : x ∈ scalarComplex.G i) : x = 0 := by
  have h := (trivialGrading ℂ).mem_component.mp hx
  simpa [trivialGrading,d] using h.symm

@[simp] lemma differential_zero (x : scalarComplex) : scalarComplex.d x = 0 := rfl
@[simp] lemma parity_id (x : scalarComplex) : scalarComplex.parity x = x := by rw [scalarComplex.parity_G (mem_degree_zero x), sign_zero,one_smul]

def mul : Pairing scalarComplex scalarComplex scalarComplex where
  e := LinearMap.mul ℂ ℂ
  deg i j x y hx hy := by
    by_cases p : i=0
    · subst i
      by_cases p : j=0
      · subst j; rw [zero_add]; exact mem_degree_zero _
      rw [eq_zero_of_degree_ne_zero p hy,map_zero]; exact zero_mem _
    rw [eq_zero_of_degree_ne_zero p hx,map_zero,zero_apply]; exact zero_mem _
  diff i x hx y := by rw [differential_zero,differential_zero,differential_zero]; simp

abbrev oneObj : DGCategory where
  Obj := Unit
  homComplex _ _ := scalarComplex
  comp _ _ _ := mul
  assoc' z y x := (mul_assoc (z : ℂ) (y : ℂ) (x : ℂ)).symm
  units := {
    u _ := (1:ℂ)
    deg _ := mem_degree_zero _
    d _ := rfl
    after _ _ x := one_mul (x : ℂ)
    before _ _ x := mul_one (x : ℂ) }

/-- Scalar multiplication gives the action of the tensor unit. -/
def point (A : DGCategory) (a : A.Obj) : DGFunctor oneObj A where
  obj _ := a
  map _ _ := {
    map := (LinearMap.toSpanSingleton ℂ (A.homComplex a a) (A.unit a))
    preservesDegree i x h := by
      change (x:ℂ) • A.unit a ∈ _
      by_cases e : i=0
      · subst i; exact smul_mem _ _ A.unit_deg
      rw [eq_zero_of_degree_ne_zero (x:=x) e h]; simp
    comm x := by
      change (LinearMap.toSpanSingleton ℂ (A.homComplex a a) (A.unit a)) (0:ℂ) = (A.homComplex a a).d ((x:ℂ) • A.unit a)
      rw [map_smul, A.unit_closed]; simp }
  map_comp := by
    intro d b c x y
    change ((x:ℂ)*(y:ℂ)) • A.unit a = (A.comp a a a).e ((x:ℂ) • A.unit a) ((y:ℂ) • A.unit a)
    rw [map_smul, map_smul, LinearMap.smul_apply,A.id_comp, smul_smul, mul_comm]
  map_unit := by intro a; exact one_smul ℂ _

variable (X : Cochain)
/-- The unitor for the tensor product of complexes. -/
def scalarAction : Pairing scalarComplex X X where
  e := LinearMap.id.smulRight ((LinearMap.id : X →ₗ[ℂ] X))
  deg i j x y hx hy := by
    change (x:ℂ) • y ∈ X.G (i+j)
    by_cases p : i=0
    · subst i; rw [zero_add]; exact smul_mem _ _ hy
    rw [eq_zero_of_degree_ne_zero p hx, zero_smul]; exact zero_mem _
  diff i x hx y := by
    change X.d ((x:ℂ) • y) = (0:ℂ) • y + sign ℂ i • ((x:ℂ) • X.d y)
    rw [map_smul, zero_smul, zero_add]
    by_cases p : i = 0
    · subst i; rw [sign_zero,one_smul]
    rw [eq_zero_of_degree_ne_zero p hx,zero_smul, smul_zero]

def leftUnitorIso : Iso (tensor scalarComplex X).cx X.cx where
  hom := Tensor.lift (scalarAction X)
  inv := {
    map := (product scalarComplex X).e (1:ℂ)
    preservesDegree i y h := by simpa using (product _ _).deg (mem_degree_zero (1:ℂ)) h
    comm x := by erw [(product _ _).deriv,differential_zero]; erw [parity_id _,map_zero];simp }
  inv_hom_apply x := by
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod a x =>
      change (product _ _).e (1:ℂ) ((a:ℂ) • x) = (product scalarComplex X).e a x
      rw [map_smul]
      have aa : (a:ℂ) • (1:ℂ) = a := mul_one a
      rw [← aa]
      rw [map_smul,LinearMap.smul_apply,aa]
  hom_inv_apply x := one_smul ℂ x

@[simp] lemma leftUnitor_hom (a x) : (leftUnitorIso X).hom ((product _ _).e a x) = (a:ℂ) • x := rfl
@[simp] lemma leftUnitor_inv (x) : (leftUnitorIso X).inv x = (product _ _).e (1:ℂ) x := rfl

def rightUnitorIso (X : Cochain) : Iso (tensor X scalarComplex).cx X.cx :=
  (Tensor.symmIso X scalarComplex).trans (leftUnitorIso X)
lemma rightUnitor_inv (x) : (rightUnitorIso X).inv x = (product _ _).e x (1:ℂ) := by
  change Tensor.symmH _ _ ((leftUnitorIso X).inv x) = _
  rw [leftUnitor_inv]
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H i x h => rw [Tensor.symmH_eq _ _ (mem_degree_zero _) h,zero_koszulSign,one_smul]
lemma rightUnitor_hom (x a) : (rightUnitorIso X).hom ((product _ _).e x a) = (a:ℂ) • x := by
  change (leftUnitorIso X).hom (Tensor.symmH _ _ _) = _
  induction x using X.cx.toGrading.induction with
  | A => simp [*,smul_add]
  | H i x h => rw [Tensor.symmH_eq _ _ h (mem_degree_zero _),koszulSign_zero,one_smul,leftUnitor_hom]

end TensorUnit
end

namespace DGFunctor
open TensorUnit
variable {A B C : DGCategory}
/-- Unitors as strict functors. -/
def leftUnitor (A : DGCategory) : DGFunctor (oneObj.tensor A) A where
  obj a := a.2
  map _ _ := (leftUnitorIso _).hom
  map_comp := by
    intro a b c x y
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod x y' =>
      induction y using Tensor.ind with
      | ha => simp [*]
      | hp y yb i j hy hj =>

        induction y' using (A.homComplex b.2 c.2).cx.toGrading.induction with
        | A => simp [*]
        | H l z h =>
          erw [DGCategory.comp_prod _ _ _ h (mem_degree_zero y), koszulSign_zero, one_smul]
          rw [leftUnitor_hom, leftUnitor_hom, leftUnitor_hom]
          change ((x:ℂ)*y) • _ = _
          rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]
  map_unit := by
    intro a; rw [DGCategory.prod_unit]; exact one_smul ℂ _

def leftUnitorInv (A : DGCategory) : DGFunctor A (oneObj.tensor A) where
  obj a := ((),a)
  map _ _ := (leftUnitorIso _).inv
  map_comp := by
    intro a b c x y
    induction y using (A.homComplex a b).cx.toGrading.induction with
    | A => simp [*]
    | H i y h =>
      induction x using (A.homComplex b c).cx.toGrading.induction with
      | A => simp [*]
      | H j x k =>
        erw [TensorUnit.leftUnitor_inv, TensorUnit.leftUnitor_inv,TensorUnit.leftUnitor_inv,DGCategory.comp_prod _ _ _ k (mem_degree_zero _), koszulSign_zero, one_smul]

        congr 2
        change (1:ℂ) = 1 * 1
        simp
  map_unit := by intro a; rfl

def rightUnitor (A : DGCategory) : DGFunctor (A.tensor oneObj) A :=
  (leftUnitor A).comp (braiding _ _)

def rightUnitorInv (A : DGCategory) : DGFunctor A (A.tensor oneObj) :=
  (braiding _ _).comp (leftUnitorInv A)

lemma rightUnitorInv_map (a b) : (rightUnitorInv A).map a b = (rightUnitorIso _).inv := rfl

@[simp] lemma leftUnitor_inv (A) : (leftUnitor A).comp (leftUnitorInv A) = id A :=
  ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq (fun x => (leftUnitorIso _).hom_inv_apply x
  ))
@[simp] lemma inv_leftUnitor (A) : (leftUnitorInv A).comp (leftUnitor A) = id (oneObj.tensor A) :=
  ext' (by funext ⟨_,_⟩; cases ‹oneObj.Obj›; rfl) fun
    | ((),a), ((),b) => heq_of_eq (CochainMap.eq_of_apply_eq fun x => (leftUnitorIso _).inv_hom_apply x)
@[simp] lemma rightUnitor_inv (A) : (rightUnitor A).comp (rightUnitorInv A) = id A :=
  ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq (fun x => (rightUnitorIso _).hom_inv_apply x))
@[simp] lemma inv_rightUnitor (A) : (rightUnitorInv A).comp (rightUnitor A) = id (A.tensor oneObj) :=
  ext' (by funext ⟨_,_⟩; cases ‹oneObj.Obj›; rfl) fun
    | (a,()), (b,()) => heq_of_eq (CochainMap.eq_of_apply_eq fun x => (rightUnitorIso _).inv_hom_apply x)
end DGFunctor

end

end OAI.CategoryTheory.DGCat

/-! ## Tensor associator -/

namespace OAI.CategoryTheory

open OAI.Algebra.BigradedComplex BigradedDG
noncomputable section
namespace DGCat.DGFunctor

def associator (A B C : DGCategory) : DGFunctor ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  obj a := (a.1.1,(a.1.2,a.2))
  map _ _ := (Tensor.assocIso _ _ _).hom
  map_comp := @fun _ _ _ => Tensor.triple_comp _ _ _
  map_unit a := by simp [DGCategory.prod_unit,Tensor.assocIso_prod]

def associatorInv (A B C : DGCategory) : DGFunctor (A.tensor (B.tensor C)) ((A.tensor B).tensor C) where
  obj a := ((a.1,a.2.1),a.2.2)
  map _ _ := (Tensor.assocIso _ _ _).inv
  map_comp := by
    intro a b c x y
    apply Function.LeftInverse.injective (f := (Tensor.assocIso _ _ _).hom)
      (Tensor.assocIso (A.homComplex a.1 c.1) (B.homComplex a.2.1 c.2.1) (C.homComplex a.2.2 c.2.2)).inv_hom_apply
    rw [Iso.hom_inv_apply]
    change (Tensor.pair _ (Tensor.pair _ _)).e x y = _
    erw [Tensor.triple_comp]
    rw [Iso.hom_inv_apply,Iso.hom_inv_apply]
  map_unit a := by
    rw [DGCategory.prod_unit,DGCategory.prod_unit a.2,Tensor.assocIso_symm_prod]
    rfl

end DGCat.DGFunctor

namespace DGCat.DGFunctor

variable {A B C : DGCategory}

@[simp] lemma associatorInv_associator (A B C) : (associatorInv A B C).comp (associator A B C) = id ((A.tensor B).tensor C) :=
  ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq (Tensor.assocIso _ _ _).inv_hom_apply)
@[simp] lemma associator_associatorInv (A B C) : (associator A B C).comp (associatorInv A B C) = id (A.tensor (B.tensor C)) :=
  ext' rfl fun _ _ => heq_of_eq (CochainMap.eq_of_apply_eq (Tensor.assocIso _ _ _).hom_inv_apply)

end DGCat.DGFunctor

end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DGCat

open OAI.Algebra.BigradedComplex BigradedDG

noncomputable section
open scoped Classical

variable {A B C : DGCategory} (f : DGFunctor A B)

private lemma opposite_pair_natural {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Cochain} (p : Pairing X₁ Y₁ Z₁) (r : Pairing X₂ Y₂ Z₂)
    (f : Hom Z₁ Z₂) (g : Hom X₁ X₂) (h : Hom Y₁ Y₂)
    (v : ∀ x y,f (p.e x y) = r.e (g x) (h y)) (y x) :
    f (p.braided.e y x) = r.braided.e (h y) (g x) := by
 induction x using X₁.cx.toGrading.induction with
 | H i x u=>
   induction y using Y₁.cx.toGrading.induction with
   | H j y k => rw [p.braided_apply u k, r.braided_apply (x:=g x) (y:=h y) (g.preservesDegree u) (h.preservesDegree k), CochainMap.map_smul,v]
   | A a b u t=> simp [u,t]
 | A a b u t=> simp [u,t]
def DGFunctor.op (f : DGFunctor A B) : DGFunctor A.op B.op where
  obj a := f.obj a
  map a b := f.map b a
  map_unit := f.map_unit
  map_comp {_ _ _} x y := opposite_pair_natural _ _ _ _ _ (fun z w=> f.map_comp z w) x y

def toDoubleOpposite : DGFunctor A A.op.op where
  obj := _root_.id
  map a b := CochainMap.id _
  map_unit _ := rfl
  map_comp := by
    intro a b c x y; change _=(A.comp a b c).braided.braided.e x y; rw [Pairing.braided_braided]; rfl

def fromDoubleOpposite : DGFunctor A.op.op A where
  obj := _root_.id
  map a b := CochainMap.id _
  map_unit _ := rfl
  map_comp := by intro a b c x y; change (A.comp a b c).braided.braided.e x y = _; rw [Pairing.braided_braided]; rfl

end

end OAI.CategoryTheory.DGCat
