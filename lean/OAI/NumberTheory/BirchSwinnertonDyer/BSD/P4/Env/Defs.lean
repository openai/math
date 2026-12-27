module
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace BSD.P4.Env

variable (E : Type u) [Category.{v} E] [Preadditive E]

/-- Selected conflations, with enough weak pushouts of inflations.

Here we permit isomorphisms among the inflations whether or not they
come from a selected conflation, so that we can use no conflations for
the free abelian construction. -/
structure ExactData where
  confl : ShortComplex E → Prop
  mono_f ⦃S⦄ : confl S → Mono S.f
  epi_g ⦃S⦄ : confl S → Epi S.g
  prop_f ⦃S⦄ : confl S → ∀ ⦃X⦄ (x : X ⟶ S.X₂), x ≫ S.g = 0 → ∃ f, f ≫ S.f = x
  prop_g ⦃S⦄ : confl S → ∀ ⦃X⦄ (x : S.X₂ ⟶ X), S.f ≫ x = 0 → ∃ f, S.g ≫ f = x
  infl ⦃X Y : E⦄ : (X ⟶ Y) → Prop
  id_mem X : infl (𝟙 X)
  comp_mem ⦃X Y Z⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄ : infl f → infl g → infl (f ≫ g)
  confl_of_infl ⦃X Y⦄ {f : X ⟶ Y} : infl f →
    IsIso f ∨ ∃ (Z : E) (g : Y ⟶ Z) (h : _), confl (ShortComplex.mk f g h)
  push ⦃S⦄ : confl S → ∀ ⦃Z⦄ (f : S.X₁ ⟶ Z),
    ∃ (B : E) (j : Z ⟶ B) (g : S.X₂ ⟶ B), infl j ∧ f ≫ j = S.f ≫ g

/-- The structure with no relations imposed. -/
def empty : ExactData E where
  confl _ := False
  infl _ _ f := IsIso f
  mono_f := by exact fun {_} h => h.elim
  epi_g := by exact fun {_} h => h.elim
  prop_f := by exact fun {_} h => h.elim
  prop_g := by exact fun {_} h => h.elim
  id_mem := by intros; infer_instance
  comp_mem := by intros; infer_instance
  confl_of_infl _ _ _ := Or.inl
  push := by exact fun {_} h => h.elim

variable {E} (σ : ExactData E)

lemma ExactData.mono {X Y : E} {f : X ⟶ Y} (h : σ.infl f) : Mono f := by
  rcases σ.confl_of_infl h with h | ⟨_, _, _, h⟩
  · infer_instance
  · exact σ.mono_f h

variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Exactness requirement on the extension problem for the abelian envelope. -/
def ExactData.mapsSES (F : E ⥤ D) [F.Additive] : Prop :=
  ∀ ⦃S⦄, σ.confl S → (S.map F).ShortExact


lemma empty_mapsSES (F : E ⥤ D) [F.Additive] : (empty E).mapsSES F :=
  fun _ h => False.elim h

lemma ExactData.mapsSES.mono {σ : ExactData E} {F : E ⥤ D} [F.Additive]
    (hF : σ.mapsSES F) {X Y : E} {f : X ⟶ Y} (h : σ.infl f) :
    Mono (F.map f) := by
  rcases σ.confl_of_infl h with h | ⟨_, _, _, h⟩
  · infer_instance
  · exact (hF h).mono_f

/-- Effacement property of an embedding into an abelian category. -/
def Effaces (U : E ⥤ D) : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y) [Mono f] ⦃A⦄ (g : X ⟶ U.obj A),
    ∃ (B : E) (i : A ⟶ B), σ.infl i ∧ ∃ h, g ≫ U.map i = f ≫ h

/-- Target-wise universal property. -/
structure UniversalAt {A : Type u''} [Category.{v''} A] [Abelian A]
    (U : E ⥤ A) (D : Type u') [Category.{v'} D] [Abelian D] : Prop where
  lift (F : E ⥤ D) [F.Additive] (h : σ.mapsSES F) :
    ∃ G : A ⥤ D, G.Additive ∧ PreservesFiniteLimits G ∧
      PreservesFiniteColimits G ∧ Nonempty (U ⋙ G ≅ F)
  liftHom (F G : A ⥤ D) [F.Additive] [PreservesFiniteLimits F]
      [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
      [PreservesFiniteColimits G] :
    Function.Bijective (fun f : F ⟶ G => Functor.whiskerLeft U f)


/-- An envelope model; smallness and the same-universe universal
property suffice to characterize this up to equivalence. -/
structure Model where
  A : Type (max u v)
  [cat : SmallCategory A]
  [ab : Abelian A]
  U : E ⥤ A
  [add : U.Additive]
  [full : U.Full]
  [faithful : U.Faithful]
  exact : σ.mapsSES U
  effaces : Effaces σ U
  universal (D : Type (max u v)) [SmallCategory D] [Abelian D] : UniversalAt σ U D

attribute [instance] Model.cat Model.ab Model.add Model.full Model.faithful

end BSD.P4.Env

end OAI.NumberTheory.BirchSwinnertonDyer
