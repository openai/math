module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Transform

/-!
# Kronecker products of matrix families; external product of projectives
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log
universe u v

variable {I : Type u} {R : I → Type v} [∀ i, Ring (R i)]
variable {m n m' n' k k' : I → Shape}

namespace MF

/-- Kronecker product (pointwise the mathlib one). -/
def kron (a : MF R m n) (b : MF R m' n') : MF R (m*m') (n*n') :=
  fun i => Matrix.of (fun x y => a i x.1 y.1 * b i x.2 y.2)

@[simp] theorem kron_apply (a : MF R m n) (b : MF R m' n') (i x y) :
    a.kron b i x y = a i x.1 y.1 * b i x.2 y.2 := rfl

@[simp] theorem zero_kron (b : MF R m' n') :
    (0 : MF R m n).kron b = 0 := by ext; simp

@[simp] theorem kron_zero (a : MF R m n) :
    a.kron (0 : MF R m' n') = 0 := by ext; simp

@[simp] theorem one_kron_one : (1 : MF R m m).kron (1 : MF R m' m') = 1 := by
  ext i x y
  rw [MF.one_apply, Matrix.one_apply]
  rcases x with ⟨x,x'⟩
  rcases y with ⟨y,y'⟩
  simp [Matrix.one_apply]
  change _ = if ((x,x') : (m i) × (m' i)) = (y,y') then 1 else 0
  split <;> simp_all

theorem add_kron (a c : MF R m n) (b : MF R m' n') :
    (a+c).kron b = a.kron b + c.kron b := by ext; simp [_root_.add_mul]

theorem kron_add (a : MF R m n) (b d : MF R m' n') :
    a.kron (b+d) = a.kron b + a.kron d := by ext; simp [_root_.mul_add]

theorem sub_kron (a c : MF R m n) (b : MF R m' n') :
    (a-c).kron b = a.kron b - c.kron b := by ext; simp [_root_.sub_mul]

theorem kron_sub (a : MF R m n) (b d : MF R m' n') :
    a.kron (b-d) = a.kron b - a.kron d := by ext; simp [_root_.mul_sub]

theorem kron_mul (a : MF R m k) (b : MF R m' k') (c : MF R k n) (d : MF R k' n')
    (h : ∀ i x y x' y', Commute (c i x y) (b i x' y')) :
    a.kron b * c.kron d = (a*c).kron (b*d) := by
  ext i x y
  simp only [mul_apply, Matrix.mul_apply, kron_apply, Finset.sum_mul, Finset.mul_sum]
  erw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  exact (h i p y.1 x.2 q).symm.mul_mul_mul_comm _ _

end MF

/-- Condition for the Kronecker product on matrices to give a biadditive
product of controlled projectives. -/
structure Kronecker (C D E : Control R) : Prop where
  commute {m n m' n' : I → Shape} {a : MF R m n} {b : MF R m' n'} :
    C.Good a → D.Good b → ∀ i x y x' y', Commute (a i x y) (b i x' y')
  good {m n m' n' : I → Shape} {a : MF R m n} {b : MF R m' n'} :
    C.Good a → D.Good b → E.Good (a.kron b)
  small₁ {m n m' n' : I → Shape} {a : MF R m n} {b : MF R m' n'} :
    C.Small a → D.Good b → E.Small (a.kron b)
  small₂ {m n m' n' : I → Shape} {a : MF R m n} {b : MF R m' n'} :
    C.Good a → D.Small b → E.Small (a.kron b)

namespace Kronecker
variable {C D E : Control R} (K : Kronecker C D E)
include K

theorem rel₁ {a c : MF R m n} {b : MF R m' n'} (ha : C.Rel a c) (hb : D.Good b) :
    E.Rel (a.kron b) (c.kron b) := by
  rw [Control.Rel, ← MF.sub_kron]
  exact K.small₁ ha hb

theorem rel₂ {a : MF R m n} {b d : MF R m' n'} (ha : C.Good a) (hb : D.Rel b d) :
    E.Rel (a.kron b) (a.kron d) := by
  rw [Control.Rel, ← MF.kron_sub]
  exact K.small₂ ha hb

theorem size (hm : C.Size m) (hm' : D.Size m') : E.Size (m*m') :=
  (K.good (C.good_one hm) (D.good_one hm')).rows

open Proj

@[instance_reducible]
def obj (X : Proj C) (Y : Proj D) : Proj E where
  n := X.n * Y.n
  e := X.e.kron Y.e
  good := K.good X.good Y.good
  idem := by
    rw [MF.kron_mul _ _ _ _ (K.commute X.good Y.good)]
    exact (K.rel₁ X.idem' (Y.good.mul Y.good)).trans (K.rel₂ X.good Y.idem')

variable {X X' X'' : Proj C} {Y Y' Y'' : Proj D}

def mapRep (a : Rep X X') (b : Rep Y Y') : Rep (K.obj X Y) (K.obj X' Y') where
  mat := a.mat.kron b.mat
  good := K.good a.good b.good
  right := by
    dsimp only [obj]
    rw [MF.kron_mul _ _ _ _ (K.commute X.good b.good)]
    exact (K.rel₁ a.right (b.good.mul Y.good)).trans (K.rel₂ a.good b.right)
  left := by
    dsimp only [obj]
    rw [MF.kron_mul _ _ _ _ (K.commute a.good Y'.good)]
    exact (K.rel₁ a.left (Y'.good.mul b.good)).trans (K.rel₂ a.good b.left)

/-- External product on morphisms. -/
def map : (X ⟶ X') → (Y ⟶ Y') → (K.obj X Y ⟶ K.obj X' Y') :=
  Hom.lift₂ (fun a b => (K.mapRep a b).arrow)
    (fun _ b _ h => (Rep.arrow_eq_iff ..).mpr (K.rel₁ h b.good))
    (fun a _ _ h => (Rep.arrow_eq_iff ..).mpr (K.rel₂ a.good h))

@[simp] theorem map_arrow (a : Rep X X') (b : Rep Y Y') :
    K.map a.arrow b.arrow = (K.mapRep a b).arrow :=
  Hom.lift₂_arrow ..

theorem rel_mat_map (f : X ⟶ X') (g : Y ⟶ Y') :
    E.Rel (K.map f g).mat (f.mat.kron g.mat) := by
  have e := (K.mapRep f.rep g.rep).rel_mat_arrow
  rw [← map_arrow, Hom.arrow_rep, Hom.arrow_rep] at e
  exact e

@[simp] theorem mat_map [E.Exact] (f : X ⟶ X') (g : Y ⟶ Y') :
    (K.map f g).mat = f.mat.kron g.mat := (K.rel_mat_map ..).eq

@[simp] theorem map_id : K.map (𝟙 X) (𝟙 Y) = 𝟙 (K.obj X Y) :=
  K.map_arrow (Rep.id X) (Rep.id Y)

theorem map_comp (f : X ⟶ X') (h : X' ⟶ X'')
    (g : Y ⟶ Y') (i : Y' ⟶ Y'') :
    K.map (f ≫ h) (g ≫ i) = K.map f g ≫ K.map h i := by
  induction f using Hom.induction
  induction g using Hom.induction
  induction h using Hom.induction
  induction i using Hom.induction
  rename_i a b c d
  rw [Rep.arrow_comp_arrow, Rep.arrow_comp_arrow, map_arrow, map_arrow, map_arrow, Rep.arrow_comp_arrow]
  exact congrArg Rep.arrow (Rep.ext (MF.kron_mul _ _ _ _ (K.commute a.good d.good)).symm)

@[simp] theorem map_add₁ (f h : X ⟶ X') (g : Y ⟶ Y') :
    K.map (f+h) g = K.map f g + K.map h g := by
  induction f using Hom.induction
  induction h using Hom.induction
  induction g using Hom.induction
  simp only [Rep.arrow_add_arrow, map_arrow]
  exact congrArg Rep.arrow (Rep.ext (MF.add_kron ..))

@[simp] theorem map_add₂ (f : X ⟶ X') (g h : Y ⟶ Y') :
    K.map f (g+h) = K.map f g + K.map f h := by
  induction f using Hom.induction
  induction g using Hom.induction
  induction h using Hom.induction
  simp only [Rep.arrow_add_arrow, map_arrow]
  exact congrArg Rep.arrow (Rep.ext (MF.kron_add ..))

@[simp] theorem map_zero₁ (g : Y ⟶ Y') :
    K.map (0 : X ⟶ X') g = 0 := by
  simpa using (K.map_add₁ (0 : X ⟶ X') 0 g)

@[simp] theorem map_zero₂ (f : X ⟶ X') :
    K.map f (0 : Y ⟶ Y') = 0 := by
  simpa using (K.map_add₂ f (0 : Y ⟶ Y') 0)

@[instance_reducible] def uncurry : (Proj C × Proj D) ⥤ Proj E where
  obj x := K.obj x.1 x.2
  map f := K.map f.1 f.2
  map_id _ := K.map_id
  map_comp _ _ := K.map_comp ..

@[instance_reducible] def functor : Proj C ⥤ Proj D ⥤ Proj E where
  obj X :=
    { obj := K.obj X
      map := K.map (𝟙 X)
      map_id _ := K.map_id
      map_comp f g := by simpa using K.map_comp (𝟙 X) (𝟙 X) f g }
  map f :=
    { app := fun Y => K.map f (𝟙 Y)
      naturality := by
        intro Y Y' g
        change K.map _ _ ≫ K.map _ _ = K.map _ _ ≫ K.map _ _
        rw [← K.map_comp, ← K.map_comp]
        simp }
  map_id X := by ext Y : 2; exact K.map_id
  map_comp f g := by
    ext Y : 2
    exact (congrArg (K.map (f ≫ g)) (Category.id_comp (𝟙 Y)).symm).trans (K.map_comp ..)


instance (X : Proj C) : (K.functor.obj X).Additive := ⟨K.map_add₂ ..⟩
instance (Y : Proj D) : (K.functor.flip.obj Y).Additive := ⟨K.map_add₁ ..⟩
end Kronecker
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
