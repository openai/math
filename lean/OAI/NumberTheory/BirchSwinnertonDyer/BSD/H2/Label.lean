module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rate
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TransferInstance

/-!
# Letter and Label

A skeleton of all finite abelian-group alphabets with literal binary products.
`Label σ` is a sequence of letters of finite rate (pass `none` as
the parameter instead of a Scale to take *all* sequences). This file supplies the permutation
groupoids and evaluation. Isomorphisms of labels are termwise bijections
and need not preserve addition. For the additive category on these labels,
see `Lab.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count
open Filter
open scoped ENNReal

namespace BSD.H2

inductive Letter
  | atom (n : ℕ) (grp : AddCommGroup (Fin n))
  | unit
  | prod (A B : Letter)

namespace Letter

/-- Keep the chosen group structure in the type of atom letters to avoid
an accidental instance diamond with e.g. addition on Fin. -/
structure Point (n : ℕ) (_grp : AddCommGroup (Fin n)) where
  val : Fin n

namespace Point

variable (n : ℕ) (g : AddCommGroup (Fin n))

def equiv : Point n g ≃ Fin n := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Point n g) := @Equiv.addCommGroup _ _ (equiv n g) g

instance : Finite (Point n g) := Finite.of_equiv _ (equiv n g).symm

end Point

abbrev carrier : Letter → Type :=
  Letter.rec Point Unit (fun _ _ a b => a × b)

instance : CoeSort Letter Type := ⟨carrier⟩

instance grp : (A : Letter) → AddCommGroup A :=
  Letter.rec (fun n g => inferInstanceAs (AddCommGroup (Point n g))) (inferInstanceAs (AddCommGroup Unit))
    (fun A B _ _ => inferInstanceAs (AddCommGroup (A × B)))

instance fin : (A : Letter) → Finite A :=
  Letter.rec (fun n g => inferInstanceAs (Finite (Point n g))) (inferInstanceAs (Finite Unit))
    (fun A B _ _ => inferInstanceAs (Finite (A × B)))

def of (X : Type*) [AddCommGroup X] [Finite X] : Letter :=
  .atom _ (Finite.equivFin X).symm.addCommGroup

def equiv (X : Type*) [AddCommGroup X] [Finite X] : X ≃+ of X :=
  (show of X ≃+ X from
    ((Point.equiv _ (Finite.equivFin X).symm.addCommGroup).trans
      (Finite.equivFin X).symm).addEquiv).symm

variable {A B C D : Letter}

structure Hom (A B : Letter) where
  e : A ≃ B

instance : Groupoid Letter where
  Hom := Hom
  id _ := ⟨.refl _⟩
  comp f g := ⟨f.e.trans g.e⟩
  inv f := ⟨f.e.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp f := congrArg Hom.mk (Equiv.symm_trans_self f.e)
  comp_inv f := congrArg Hom.mk (Equiv.self_trans_symm f.e)

instance : CoeFun (A ⟶ B) (fun _ => A → B) := ⟨fun f => f.e⟩

@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  congrArg Hom.mk (Equiv.ext h)

def iso (e : A ≃ B) : A ≅ B :=
  ⟨⟨e⟩, Groupoid.inv ⟨e⟩, Groupoid.comp_inv _, Groupoid.inv_comp _⟩

instance : MonoidalCategory Letter where
  tensorObj := prod
  tensorUnit := unit
  whiskerLeft _ _ _ f := ⟨Equiv.prodCongr (.refl _) f.e⟩
  whiskerRight f _ := ⟨Equiv.prodCongr f.e (.refl _)⟩
  tensorHom f g := ⟨Equiv.prodCongr f.e g.e⟩
  associator A B C := iso (.prodAssoc A B C)
  leftUnitor A := iso (.punitProd A)
  rightUnitor A := iso (.prodPUnit A)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory Letter where
  braiding A B := iso (.prodComm A B)
  braiding_naturality_left _ _ := rfl
  braiding_naturality_right _ _ _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

@[simp] theorem id_apply (x : A) : (𝟙 A) x = x := rfl
@[simp] theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl
@[simp] theorem tensor_apply (f : A ⟶ C) (g : B ⟶ D) (x : (A ⊗ B : Letter)) :
    (f ⊗ₘ g) x = (f x.1, g x.2) := rfl
@[simp] theorem braiding_apply (x : (A ⊗ B : Letter)) :
    (β_ A B).hom x = (x.2, x.1) := rfl

/-- The controlled permutation applying `g a` to B when A has value `a`. -/
def controlled (g : A → Equiv.Perm B) : A ⊗ B ⟶ A ⊗ B :=
  ⟨{
    toFun x := (x.1, g x.1 x.2)
    invFun x := (x.1, (g x.1).symm x.2)
    left_inv x := Prod.ext rfl ((g x.1).symm_apply_apply x.2)
    right_inv x := Prod.ext rfl ((g x.1).apply_symm_apply x.2)
  }⟩

/-- The shear `(a,b) ↦ (a,b+f a)`. -/
def shear (f : A → B) : A ⊗ B ⟶ A ⊗ B :=
  controlled (fun a => Equiv.addRight (f a))

@[simp] theorem shear_apply (f : A → B) (x : (A ⊗ B : Letter)) :
    shear f x = (x.1, x.2 + f x.1) := rfl

end Letter

open BSD.P2

abbrev RateBound (s : Option Scale) (f : ℕ → Letter) : Prop :=
  s.elim True (fun σ => rate σ (fun n => Nat.card (f n)) ≠ ∞)

structure Label (σ : Option Scale) where
  val : ℕ → Letter
  bounded : RateBound σ val

namespace Label

variable {σ : Option Scale}

instance : CoeFun (Label σ) (fun _ => ℕ → Letter) := ⟨val⟩

abbrev Map (A B : Label σ) := ∀ n, A n → B n

def rate {σ : Scale} (A : Label σ) : ℝ :=
  (Count.rate σ (fun n => Nat.card (A n))).toReal

theorem rate_nonneg {σ : Scale} (A : Label σ) : 0 ≤ A.rate := ENNReal.toReal_nonneg

def unit : Label σ where
  val _ := 𝟙_ Letter
  bounded := by
    cases σ with
    | none => trivial
    | some σ => exact (rate_const _ _).trans_ne ENNReal.zero_ne_top

theorem prod_aux {σ : Scale} (A B : Label σ) :
    Count.rate σ (fun n => Nat.card (A n × B n)) =
      Count.rate σ (fun n => Nat.card (A n)) + Count.rate σ (fun n => Nat.card (B n)) := by
  simp only [Nat.card_prod]
  exact rate_mul (Eventually.of_forall fun _ => Nat.card_pos)
    (Eventually.of_forall fun _ => Nat.card_pos)

def prod (A B : Label σ) : Label σ where
  val n := A n ⊗ B n
  bounded := by
    cases σ with
    | none => trivial
    | some σ =>
      exact (prod_aux A B).trans_ne (ENNReal.add_ne_top.mpr ⟨A.bounded,B.bounded⟩)

variable {A B C D : Label σ}

/-- An internal permutation. -/
structure Hom (A B : Label σ) where
  e : ∀ n, A n ≃ B n

instance : Groupoid (Label σ) where
  Hom := Hom
  id _ := ⟨fun _ => .refl _⟩
  comp f g := ⟨fun n => (f.e n).trans (g.e n)⟩
  inv f := ⟨fun n => (f.e n).symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp f := congrArg Hom.mk (funext fun n => Equiv.symm_trans_self (f.e n))
  comp_inv f := congrArg Hom.mk (funext fun n => Equiv.self_trans_symm (f.e n))

instance : CoeFun (A ⟶ B) (fun _ => Map A B) := ⟨fun f n => f.e n⟩

@[ext] theorem hom_ext {f g : A ⟶ B} (h : ∀ n x, f n x = g n x) : f = g :=
  congrArg Hom.mk (funext fun n => Equiv.ext (h n))

def iso (e : ∀ n, A n ≃ B n) : A ≅ B :=
  ⟨⟨e⟩, Groupoid.inv ⟨e⟩, Groupoid.comp_inv _, Groupoid.inv_comp _⟩

instance : MonoidalCategory (Label σ) where
  tensorObj := prod
  tensorUnit := unit
  whiskerLeft _ _ _ f := ⟨fun n => Equiv.prodCongr (.refl _) (f.e n)⟩
  whiskerRight f _ := ⟨fun n => Equiv.prodCongr (f.e n) (.refl _)⟩
  tensorHom f g := ⟨fun n => Equiv.prodCongr (f.e n) (g.e n)⟩
  associator A B C := iso (fun n => .prodAssoc (A n) (B n) (C n))
  leftUnitor A := iso (fun n => .punitProd (A n))
  rightUnitor A := iso (fun n => .prodPUnit (A n))
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom _ _ _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

instance : SymmetricCategory (Label σ) where
  braiding A B := iso (fun n => .prodComm (A n) (B n))
  braiding_naturality_left _ _ := rfl
  braiding_naturality_right _ _ _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

@[simp] theorem rate_unit {σ : Scale} : (𝟙_ (Label σ)).rate = 0 :=
  (congrArg ENNReal.toReal (rate_const _ (Nat.card Unit))).trans ENNReal.toReal_zero

@[simp] theorem rate_tensor {σ : Scale} (A B : Label σ) : (A ⊗ B).rate = A.rate + B.rate :=
  (congrArg ENNReal.toReal (prod_aux A B)).trans (ENNReal.toReal_add A.bounded B.bounded)

theorem rate_eq {σ : Scale} {A B : Label σ} (f : A ⟶ B) : A.rate = B.rate :=
  congrArg ENNReal.toReal (rate_congr (Eventually.of_forall fun n => Nat.card_congr (f.e n)))

@[simp] theorem id_apply (n) (x : A n) : (𝟙 A) n x = x := rfl
@[simp] theorem comp_apply (f : A ⟶ B) (g : B ⟶ C) (n) (x : A n) :
    (f ≫ g) n x = g n (f n x) := rfl
@[simp] theorem tensor_apply (f : A ⟶ C) (g : B ⟶ D) (n) (x : (A ⊗ B) n) :
    (f ⊗ₘ g) n x = (f n x.1, g n x.2) := rfl
@[simp] theorem braiding_apply (n) (x : (A ⊗ B) n) :
    (β_ A B).hom n x = (x.2, x.1) := rfl

def controlled (g : ∀ n, A n → Equiv.Perm (B n)) : A ⊗ B ⟶ A ⊗ B :=
  ⟨fun n => (Letter.controlled (g n)).e⟩

def shear (f : Map A B) : A ⊗ B ⟶ A ⊗ B :=
  ⟨fun n => (Letter.shear (f n)).e⟩

@[simp] theorem shear_apply (f : Map A B) (n) (x : (A ⊗ B) n) :
    shear f n x = (x.1, x.2 + f n x.1) := rfl

/-- Evaluation functor to an individual letter. -/
def eval (n : ℕ) : Label σ ⥤ Letter where
  obj A := A n
  map f := ⟨f.e n⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : ℕ) : (eval (σ := σ) n).Braided where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  η := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl
  ε_η := rfl
  η_ε := rfl
  μ_δ _ _ := rfl
  δ_μ _ _ := rfl
  braided _ _ := rfl

def of (σ : Scale) (X : ℕ → Type*) [∀ n, AddCommGroup (X n)] [∀ n, Finite (X n)]
    (h : Count.rate σ (fun n => Nat.card (X n)) ≠ ∞) : Label σ where
  val n := Letter.of (X n)
  bounded := (rate_congr (Eventually.of_forall fun n =>
    Nat.card_congr (Letter.equiv (X n)).symm.toEquiv)).trans_ne h

def equiv (σ : Scale) (X : ℕ → Type*) [∀ n, AddCommGroup (X n)] [∀ n, Finite (X n)]
    (h : Count.rate σ (fun n => Nat.card (X n)) ≠ ∞) (n : ℕ) :
    X n ≃+ of σ X h n := Letter.equiv _

/-- Forget the rate bound. -/
def includeAll (σ : Option Scale) : Label σ ⥤ Label none where
  obj A := ⟨A.val, trivial⟩
  map f := ⟨f.e⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (includeAll σ).Braided where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  η := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl
  ε_η := rfl
  η_ε := rfl
  μ_δ _ _ := rfl
  δ_μ _ _ := rfl
  braided _ _ := rfl

end Label
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
