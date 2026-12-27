module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Module.Pi

/-!
# Linearity of transport
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory
open _root_.CategoryTheory

open CategoryTheory Limits

variable {I : Type w}

variable {K : Type*} [Semiring K]

section

variable {A : I → Type*} [∀ i, Category* (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear K (A i)]

instance Pi.linear : Linear K (∀ i, A i) where
  homModule X Y := inferInstanceAs (Module K (∀ i, X i ⟶ Y i))
  smul_comp _ _ _ r f g := funext fun i => Linear.smul_comp _ _ _ r (f i) (g i)
  comp_smul _ _ _ f r g := funext fun i => Linear.comp_smul _ _ _ (f i) r (g i)

lemma Pi.smul_apply {X Y : ∀ i, A i} (r : K) (f : X ⟶ Y) (i : I) :
    (r • f) i = r • f i := rfl

instance (i : I) : (Pi.eval A i).Linear K where
  map_smul _ _ := rfl

instance {E : Type*} [Category* E] [Preadditive E] [CategoryTheory.Linear K E]
    (H : ∀ i, E ⥤ A i) [∀ i, (H i).Linear K] : (Functor.pi' H).Linear K where
  map_smul f r := funext fun i => (H i).map_smul r f

instance {B : I → Type*} [∀ i, Category* (B i)] [∀ i, Preadditive (B i)]
    [∀ i, Linear K (B i)]
    (H : ∀ i, A i ⥤ B i) [∀ i, (H i).Linear K] : (Functor.pi H).Linear K where
  map_smul f r := funext fun i => (H i).map_smul r (f i)

instance {J : Type*} (f : J → I) : (Pi.comap A f).Linear K where
  map_smul _ _ := rfl

end

section

variable {A B E : Type*}
variable [Category* A] [Preadditive A] [CategoryTheory.Linear K A]
variable [Category* B] [Preadditive B] [CategoryTheory.Linear K B]
variable [Category* E] [Preadditive E] [CategoryTheory.Linear K E]
variable (K)

lemma Functor.linear_comp_iff_of_faithful (F : A ⥤ B) (G : B ⥤ E)
    [G.Linear K] [G.Faithful] :
    (F ⋙ G).Linear K ↔ F.Linear K := by
  refine ⟨fun _ => ⟨fun f r => G.map_injective ?_⟩, fun _ => inferInstance⟩
  rw [G.map_smul]
  exact (F ⋙ G).map_smul r f

lemma Functor.linear_comp_iff_of_essSurj (F : A ⥤ B) (G : B ⥤ E)
    [F.Linear K] [F.EssSurj] :
    (F ⋙ G).Linear K ↔ G.Linear K := by
  refine ⟨fun _ => ?_, fun _ => inferInstance⟩
  rw [Functor.linear_iff]
  intro X r
  let e := F.objObjPreimageIso X
  rw [← cancel_epi (G.map e.hom), ← G.map_comp]
  have w : e.hom ≫ (r • 𝟙 _) = F.map (r • 𝟙 _) ≫ e.hom := by simp
  have q : G.map (F.map (r • 𝟙 (F.objPreimage X))) = r • 𝟙 _ := by
    change (F ⋙ G).map _ = _
    rw [(F ⋙ G).map_smul, (F ⋙ G).map_id]
    rfl
  rw [w, G.map_comp, q]
  simp

instance (P : ObjectProperty B) (F : A ⥤ B) [F.Linear K] (h : ∀ X, P (F.obj X)) :
    (P.lift F h).Linear K :=
  (Functor.linear_comp_iff_of_faithful K _ P.ι).mp (show F.Linear K from inferInstance)

end

end CategoryTheory

namespace BSD.SharedCat.Transport

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {K : Type*} [Semiring K]

/-- Linearity of transport. -/
class IsLinear (R : Transport C D) (K : Type*) [Semiring K]
    [∀ i, Linear K (C i)] [Linear K D] : Prop where
  linear : R.F.Linear K

variable {R : Transport C D}

instance [∀ i, Linear ℚ (C i)] [Linear ℚ D] : R.IsLinear ℚ :=
  ⟨inferInstance⟩

variable [∀ i, Linear K (C i)] [Linear K D]

instance {E : Type*} [Category* E] [Abelian E] [Linear K E]
    [R.IsLinear K] (F : D ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Linear K] : (R.post F).IsLinear K := by
  have := IsLinear.linear (R := R) (K := K)
  exact ⟨inferInstanceAs ((R.F ⋙ F).Linear K)⟩

instance (F : (∀ i, C i) ⥤ D) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Linear K] : (total F).IsLinear K :=
  ⟨inferInstanceAs (((⊤ : ObjectProperty (∀ i, C i)).ι ⋙ F).Linear K)⟩

instance (i : I) (F : C i ⥤ D) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Linear K] : (eval i F).IsLinear K := by
  unfold eval
  infer_instance

namespace Rep

variable [R.IsLinear K]
variable {X Y : ∀ i, C i} {A B : D}
variable {x : R.Rep X A} {y : R.Rep Y B}

lemma Hom.smul {f : ∀ i, X i ⟶ Y i} {a : A ⟶ B} (h : x.Hom y f a) (r : K) :
    x.Hom y (fun i => r • f i) (r • a) := by
  have := IsLinear.linear (R := R) (K := K)
  apply Hom.of_comm
  change R.F.map (r • x.liftHom y f) ≫ _ = _
  rw [R.F.map_smul, Linear.smul_comp, Linear.comp_smul, h.comm]

variable (K) in
def mapLinearMap (x : R.Rep X A) (y : R.Rep Y B) :
    (∀ i, X i ⟶ Y i) →ₗ[K] (A ⟶ B) where
  __ := x.mapAddHom y
  map_smul' r f := ((x.hom_map y f).smul r).eq

end Rep

end BSD.SharedCat.Transport

end OAI.NumberTheory.BirchSwinnertonDyer
