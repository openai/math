module

public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Reflection of monoidal structures

* `Functor.MonoidalLift`: test candidate structural isomorphisms
  after composing with a faithful monoidal functor.
* `Functor.MonoidalPullback`: along a fully faithful functor transport
  monoidal structure to the source category, given lifts of the unit and
  tensor product objects.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Functor

open Category MonoidalCategory
open LaxMonoidal OplaxMonoidal _root_.CategoryTheory.Functor.Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

section

variable [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D]

/-- Braiding law of a monoidal functor. -/
def BraidedLaw (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∀ X Y, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X

lemma braidedLaw (F : C ⥤ D) [F.Braided] : F.BraidedLaw :=
  fun X Y => LaxBraided.braided X Y

end

section Lift

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  (F : C ⥤ D) (G : D ⥤ E) [G.Monoidal] [(F ⋙ G).Monoidal]

/-- Data to make a functor monoidal, by lifting from the composite with
a faithful monoidal functor `G`: supply structural isomorphisms with
compatibility triangles. -/
structure MonoidalLift where
  unit : 𝟙_ D ≅ F.obj (𝟙_ C)
  tensor (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)
  comm_unit : ε G ≫ G.map unit.hom = ε (F ⋙ G)
  comm_tensor (X Y : C) : μ G _ _ ≫ G.map (tensor X Y).hom = μ (F ⋙ G) X Y

namespace MonoidalLift

variable {F G} (l : MonoidalLift F G)

attribute [reassoc] comm_unit comm_tensor

variable [G.Faithful]

/-- Lift the monoidal structure. -/
@[instance_reducible]
def monoidal : F.Monoidal := CoreMonoidal.toMonoidal {
  εIso := l.unit
  μIso := l.tensor
  μIso_hom_natural_left {X Y} f X' := by
    apply G.map_injective
    rw [G.map_comp, G.map_comp, ← cancel_epi (μ G _ _),
      ← μ_natural_left_assoc, l.comm_tensor, l.comm_tensor_assoc]
    exact μ_natural_left (F ⋙ G) f X'
  μIso_hom_natural_right {X Y} X' f := by
    apply G.map_injective
    rw [G.map_comp, G.map_comp, ← cancel_epi (μ G _ _),
      ← μ_natural_right_assoc, l.comm_tensor, l.comm_tensor_assoc]
    exact μ_natural_right (F ⋙ G) X' f
  associativity X Y Z := by
    apply G.map_injective
    rw [G.map_comp, G.map_comp, G.map_comp, G.map_comp,
      ← cancel_epi (μ G _ _), ← cancel_epi (μ G _ _ ▷ _),
      LaxMonoidal.associativity_assoc G, ← μ_natural_left_assoc,
      ← μ_natural_right_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      l.comm_tensor, l.comm_tensor_assoc, l.comm_tensor, l.comm_tensor]
    exact LaxMonoidal.associativity (F ⋙ G) X Y Z
  left_unitality X := by
    apply G.map_injective
    rw [G.map_comp, G.map_comp, ← cancel_epi (μ G _ _), ← cancel_epi (ε G ▷ _),
      ← LaxMonoidal.left_unitality G, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
      l.comm_unit, l.comm_tensor_assoc]
    exact LaxMonoidal.left_unitality (F ⋙ G) X
  right_unitality X := by
    apply G.map_injective
    rw [G.map_comp, G.map_comp, ← cancel_epi (μ G _ _), ← cancel_epi (_ ◁ ε G),
      ← LaxMonoidal.right_unitality G, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, l.comm_unit, l.comm_tensor_assoc]
    exact LaxMonoidal.right_unitality (F ⋙ G) X
}

theorem braidedLaw [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    (hG : G.BraidedLaw) (h : (F ⋙ G).BraidedLaw) :
    letI := l.monoidal
    F.BraidedLaw := by
  intro X Y
  change (l.tensor X Y).hom ≫ _ = _ ≫ (l.tensor Y X).hom
  apply G.map_injective
  rw [G.map_comp, G.map_comp, ← cancel_epi (μ G _ _),
    l.comm_tensor_assoc, reassoc_of% (hG (F.obj X) (F.obj Y)), l.comm_tensor]
  exact h X Y

variable (F G)

/-- Automatic lift data through a fully faithful functor. -/
noncomputable def ofFullyFaithful [G.Full] : F.MonoidalLift G where
  unit := G.preimageIso ((εIso G).symm ≪≫ εIso (F ⋙ G))
  tensor X Y := G.preimageIso ((μIso G _ _).symm ≪≫ μIso (F ⋙ G) X Y)
  comm_unit := by simp
  comm_tensor X Y := by simp

end MonoidalLift
end Lift

section Pullback

variable [MonoidalCategory E] (G : D ⥤ E)

/-- To put a monoidal structure on the source of a fully faithful
functor it suffices to prescribe the tensor on objects and
comparison isomorphisms. -/
structure MonoidalPullback where
  unit : D
  tensor : D → D → D
  unitIso : 𝟙_ E ≅ G.obj unit
  tensorIso (X Y : D) : G.obj X ⊗ G.obj Y ≅ G.obj (tensor X Y)

namespace MonoidalPullback

noncomputable section
variable {G} [G.Faithful] [G.Full] (p : G.MonoidalPullback)

@[instance_reducible]
def struct : MonoidalCategoryStruct D where
  tensorUnit := p.unit
  tensorObj := p.tensor
  whiskerLeft X _ _ g := G.preimage ((p.tensorIso _ _).inv ≫ G.obj X ◁ G.map g ≫
    (p.tensorIso _ _).hom)
  whiskerRight f Y := G.preimage ((p.tensorIso _ _).inv ≫ G.map f ▷ G.obj Y ≫
    (p.tensorIso _ _).hom)
  tensorHom f g := G.preimage ((p.tensorIso _ _).inv ≫ (G.map f ⊗ₘ G.map g) ≫
    (p.tensorIso _ _).hom)
  associator X Y Z := G.preimageIso (
    ((p.tensorIso _ _).symm ≪≫ ((p.tensorIso _ _).symm ⊗ᵢ .refl _)) ≪≫
      α_ (G.obj X) (G.obj Y) (G.obj Z) ≪≫
      ((.refl _ ⊗ᵢ p.tensorIso _ _) ≪≫ p.tensorIso _ _))
  leftUnitor X := G.preimageIso (((p.tensorIso _ _).symm ≪≫ (p.unitIso.symm ⊗ᵢ .refl _))
    ≪≫ λ_ (G.obj X))
  rightUnitor X := G.preimageIso (((p.tensorIso _ _).symm ≪≫ (.refl _ ⊗ᵢ p.unitIso.symm))
    ≪≫ ρ_ (G.obj X))

open CategoryTheory.Monoidal

def data : letI := p.struct; InducingFunctorData G :=
  letI := p.struct
  { μIso := p.tensorIso
    εIso := p.unitIso
    whiskerLeft_eq := by intros; exact G.map_preimage _
    whiskerRight_eq := by intros; exact G.map_preimage _
    tensorHom_eq := by intros; exact G.map_preimage _
    associator_eq := by intros; exact G.map_preimage _
    leftUnitor_eq := by intros; exact G.map_preimage _
    rightUnitor_eq := by intros; exact G.map_preimage _ }

/-- The pulled-back monoidal structure. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory D :=
  letI := p.struct
  induced G p.data

/-- The embedding is monoidal. -/
@[instance_reducible]
def monoidal : letI := p.monoidalCategory; G.Monoidal :=
  letI := p.struct
  fromInducedMonoidal G p.data

end
end MonoidalPullback
end Pullback

/-- Compatibility with `BraidedCategory.ofFullyFaithful`. -/
lemma braidedLaw_ofFullyFaithful [MonoidalCategory D] [MonoidalCategory E] [BraidedCategory E]
    (G : D ⥤ E) [G.Monoidal] [G.Faithful] [G.Full] :
    letI := BraidedCategory.ofFullyFaithful G
    G.BraidedLaw := by
  intro X Y
  change μ G _ _ ≫ G.map (G.preimage
    ((μIso G _ _).symm ≪≫ β_ (G.obj X) (G.obj Y) ≪≫ μIso G _ _).hom) = _
  simp

open BraidedCategory SymmetricCategory

/-- Symmetry descends through an essentially surjective braided functor. -/
@[instance_reducible]
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.SymmetricCategory.ofEssSurj
    [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.EssSurj] : SymmetricCategory D where
  symmetry X Y := by
    have h (X Y : C) :
        (β_ (F.obj X) (F.obj Y)).hom ≫ (β_ (F.obj Y) (F.obj X)).hom = 𝟙 _ := by
      rw [← cancel_mono (μ F _ _), assoc, ← LaxBraided.braided, ← LaxBraided.braided_assoc,
        ← F.map_comp, symmetry, F.map_id, comp_id, id_comp]
    rw [← cancel_epi ((F.objObjPreimageIso X).hom ⊗ₘ (F.objObjPreimageIso Y).hom),
      braiding_naturality_assoc, braiding_naturality, ← assoc, h, id_comp, comp_id]

section Comparisons
variable [MonoidalCategory C] [MonoidalCategory D]

/-- Candidate structural isomorphisms of a monoidal functor. -/
structure Comparisons (F : C ⥤ D) where
  unit : 𝟙_ D ≅ F.obj (𝟙_ C)
  tensor (X Y : C) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)

/-- Comparison maps of a monoidal functor. -/
def comparisons (F : C ⥤ D) [F.Monoidal] : F.Comparisons :=
  ⟨εIso F, μIso F⟩

namespace Comparisons

variable {F : C ⥤ D} (p : F.Comparisons)

/-- The comparison maps give a monoidal structure. -/
def Lawful : Prop :=
  ∃ _ : F.Monoidal, F.comparisons = p

lemma lawful (F : C ⥤ D) [F.Monoidal] : F.comparisons.Lawful :=
  ⟨inferInstance, rfl⟩

lemma ext {p q : F.Comparisons}
    (hu : p.unit.hom = q.unit.hom) (ht : ∀ X Y, (p.tensor X Y).hom = (q.tensor X Y).hom) :
    p = q := by
  have hu' : p.unit = q.unit := Iso.ext hu
  have ht' : p.tensor = q.tensor := funext₂ fun _ _ => Iso.ext (ht _ _)
  cases p; cases q
  congr

lemma lawful_of_monoidal [F.Monoidal] (hu : ε F = p.unit.hom)
    (ht : ∀ X Y, μ F X Y = (p.tensor X Y).hom) : p.Lawful :=
  ⟨inferInstance, ext hu ht⟩

/-- The monoidal structure with precisely the requested structural maps, given
a proof of existence. -/
@[instance_reducible]
def monoidal (h : p.Lawful) : F.Monoidal := CoreMonoidal.toMonoidal {
  εIso := p.unit
  μIso := p.tensor
  μIso_hom_natural_left := by
    obtain ⟨_, rfl⟩ := h
    exact μ_natural_left F
  μIso_hom_natural_right := by
    obtain ⟨_, rfl⟩ := h
    exact μ_natural_right F
  associativity := by
    obtain ⟨_, rfl⟩ := h
    exact LaxMonoidal.associativity F
  left_unitality := by
    obtain ⟨_, rfl⟩ := h
    exact LaxMonoidal.left_unitality F
  right_unitality := by
    obtain ⟨_, rfl⟩ := h
    exact LaxMonoidal.right_unitality F
}

lemma comparisons_monoidal (h : p.Lawful) :
    letI := p.monoidal h
    F.comparisons = p :=
  rfl

lemma injective : Function.Injective (fun _ : F.Monoidal => F.comparisons) := by
  intro _ _ h
  refine Monoidal.ext (congrArg (fun c => c.unit.hom) h)
    (congrArg (fun c X Y => (c.tensor X Y).hom) h)
    (congrArg (fun c => c.unit.inv) h)
    (congrArg (fun c X Y => (c.tensor X Y).inv) h)

end Comparisons

lemma Monoidal.ext_hom {F : C ⥤ D} (m n : F.Monoidal)
    (hu : (letI := m; ε F) = (letI := n; ε F))
    (ht : ∀ X Y, (letI := m; μ F X Y) = (letI := n; μ F X Y)) : m = n :=
  Comparisons.injective (Comparisons.ext hu ht)

end Comparisons

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor
