module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Arity

open CategoryTheory Limits

variable {C : Type*} [Category C] {I : Type}

/-- Sum/product property for displayed families of arrows. -/
def Sums {x : I → C} {y : C} (j : ∀ i, x i ⟶ y) : Prop :=
  ∀ z, Function.Bijective (fun f : y ⟶ z => fun i => j i ≫ f)

def Prods {x : I → C} {y : C} (p : ∀ i, y ⟶ x i) : Prop :=
  ∀ z, Function.Bijective (fun f : z ⟶ y => fun i => f ≫ p i)

variable {x : I → C} {y : C} {j : ∀ i, x i ⟶ y} {p : ∀ i, y ⟶ x i}

theorem Sums.ext (s : Sums j) {z} {f g : y ⟶ z}
    (e : ∀ i, j i ≫ f = j i ≫ g) : f = g :=
  (s z).1 (funext e)

theorem Prods.ext (s : Prods p) {z} {f g : z ⟶ y}
    (e : ∀ i, f ≫ p i = g ≫ p i) : f = g :=
  (s z).1 (funext e)

theorem Sums.desc (s : Sums j) {z} (k : ∀ i, x i ⟶ z) :
    ∃ f, ∀ i, j i ≫ f = k i := by
  obtain ⟨f,e⟩ := (s z).2 k; exact ⟨f,congrFun e⟩

theorem Prods.lift (s : Prods p) {z} (k : ∀ i, z ⟶ x i) :
    ∃ f, ∀ i, f ≫ p i = k i := by
  obtain ⟨f,e⟩ := (s z).2 k; exact ⟨f,congrFun e⟩

theorem Sums.iso (s : Sums j) {z} {k : ∀ i, x i ⟶ z} (t : Sums k) :
    ∃ e : y ≅ z, ∀ i, j i ≫ e.hom = k i := by
  obtain ⟨u,a⟩ := s.desc k
  obtain ⟨v,b⟩ := t.desc j
  exact ⟨⟨u,v,s.ext (fun i => by rw [← Category.assoc,a,b,Category.comp_id]),
    t.ext (fun i => by rw [← Category.assoc,b,a,Category.comp_id])⟩,a⟩

theorem Prods.iso (s : Prods p) {z} {k : ∀ i, z ⟶ x i} (t : Prods k) :
    ∃ e : y ≅ z, ∀ i, e.hom ≫ k i = p i := by
  obtain ⟨u,a⟩ := t.lift p
  obtain ⟨v,b⟩ := s.lift k
  exact ⟨⟨u,v,s.ext (fun i => by rw [Category.assoc,b,a,Category.id_comp]),
    t.ext (fun i => by rw [Category.assoc,a,b,Category.id_comp])⟩,a⟩

theorem sigma_sums (x : I → C) [HasCoproduct x] : Sums (Sigma.ι x) := by
  intro z
  exact ⟨fun _ _ h => Sigma.hom_ext _ _ (congrFun h),
    fun f => ⟨Sigma.desc f,funext (Sigma.ι_comp_desc _)⟩⟩

theorem pi_prods (x : I → C) [HasProduct x] : Prods (Pi.π x) := by
  intro z
  exact ⟨fun _ _ h => Pi.hom_ext _ _ (congrFun h),
    fun f => ⟨Pi.lift f,funext (Pi.lift_comp_π _)⟩⟩


def Sums.colimit (s : Sums j) : IsColimit (Cofan.mk y j) :=
  Cofan.IsColimit.mk _ (fun t => (s.desc t.inj).choose)
    (fun t => (s.desc t.inj).choose_spec)
    (fun t _ h => s.ext (fun i => (h i).trans ((s.desc t.inj).choose_spec i).symm))

def Prods.limit (s : Prods p) : IsLimit (Fan.mk y p) :=
  Fan.IsLimit.mk _ (fun t => (s.lift t.proj).choose)
    (fun t => (s.lift t.proj).choose_spec)
    (fun t _ h => s.ext (fun i => (h i).trans ((s.lift t.proj).choose_spec i).symm))

theorem coproducts (h : ∀ (I : Type) (x : I → C), ∃ (y : C) (j : ∀ i, x i ⟶ y), Sums j) :
    HasCoproducts.{0} C := by
  choose y j s using h
  exact hasCoproducts_of_colimit_cofans (fun x => Cofan.mk _ (j _ x)) (fun x => (s _ x).colimit)

theorem products (h : ∀ (I : Type) (x : I → C), ∃ (y : C) (p : ∀ i, y ⟶ x i), Prods p) :
    HasProducts.{0} C := by
  choose y p s using h
  exact hasProducts_of_limit_fans (fun x => Fan.mk _ (p _ x)) (fun x => (s _ x).limit)

/-- Triangulated compactness; maps into sums are generated additively by the inclusions. -/
def FinSupp [Preadditive C] (c : C) : Prop :=
  ∀ ⦃I : Type⦄ ⦃x : I → C⦄ ⦃y⦄ ⦃j : ∀ i, x i ⟶ y⦄, Sums j →
    ∀ P : (c ⟶ y) → Prop, P 0 →

    (∀ u v, P u → P v → P (u+v)) →
    (∀ i f, P (f ≫ j i)) → ∀ u, P u

end Arity
end OAI.NumberTheory.Langlands.DG
