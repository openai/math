module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower.Milnor
public import OAI.NumberTheory.BirchSwinnertonDyer.ProIso
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Acyclicity of a pro-zero tower

Also preservation of Milnor acyclicity under a tower map with pro-zero cokernel,
such as a pro-isomorphism (assuming countable products are exact).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

variable {C : Type*} [Category* C] [Abelian C]
variable (X : ℕᵒᵖ ⥤ C)

/-- A tower with eventually vanishing transitions. -/
@[expose] def ProZero : Prop :=
  ∀ n : ℕ, ∃ (m : ℕ) (f : op m ⟶ op n), X.map f = 0

variable {X}

lemma ProZero.isZero [HasLimit X] (h : ProZero X) : IsZero (limit X) := by
  rw [IsZero.iff_id_eq_zero]
  apply limit.hom_ext
  rintro ⟨n⟩
  obtain ⟨m,f,hf⟩ := h n
  rw [Category.id_comp, zero_comp, ← limit.w X f, hf, comp_zero]

variable [HasCountableLimits C]

set_option backward.isDefEq.respectTransparency false in
private lemma affine_epi (h : ProZero X) {B : C} (f : ∀ n, B ⟶ X.obj (op n)) :
    Epi (affineBase X f) := by
  let Z := (Functor.const ℕᵒᵖ).obj B
  let g : affine X f ⟶ Z := NatTrans.ofOpSequence (fun _ => biprod.fst) (fun n => by
    change step _ _ ≫ _ = _ ≫ 𝟙 _
    erw [step_affine, affineStep, biprod.lift_fst, Category.comp_id])
  let i : X ⟶ affine X f := NatTrans.ofOpSequence (fun _ => biprod.inr) (fun n => by
    change step X n ≫ _ = _ ≫ step (affine X f) n
    rw [step_affine, affineStep]
    apply biprod.hom_ext <;> simp)
  have hg : g.IsProIso := by
    rintro ⟨n⟩
    obtain ⟨m,u,hu⟩ := h n
    refine ⟨op m, u, biprod.inl ≫ (affine X f).map u, ?_, ?_⟩
    · change biprod.fst ≫ _ = _
      apply biprod.hom_ext'
      · rw [biprod.inl_fst_assoc]
      · rw [biprod.inr_fst_assoc, zero_comp]
        change 0 = i.app (op m) ≫ _
        rw [← i.naturality, hu, zero_comp]
    · rw [Category.assoc, g.naturality]
      change biprod.inl ≫ biprod.fst ≫ _ = _
      rw [biprod.inl_fst_assoc]
  rw [← affineπ_fst X f 0]
  change Epi (limit.π _ (op 0) ≫ g.app _)
  rw [← limMap_π]
  have := hg.isIso_lim
  let s : Cone Z := ⟨B, 𝟙 Z⟩
  have : Epi (limit.π Z (op 0)) := epi_of_epi_fac
    (show limit.lift Z s ≫ limit.π Z (op 0) = 𝟙 _ from limit.lift_π s (op 0))
  infer_instance

lemma ProZero.acyclic (h : ProZero X) : Acyclic X :=
  acyclic_of_affine _ (affine_epi h _)

variable {Y : ℕᵒᵖ ⥤ C}

omit [HasCountableLimits C] in
lemma proZero_cokernel_of_proIso {f : X ⟶ Y} (hf : f.IsProIso) :
    ProZero (cokernel f) := by
  intro n
  obtain ⟨⟨m⟩,u,v,_,hu⟩ := hf (op n)
  refine ⟨m,u,?_⟩
  rw [← cancel_epi ((cokernel.π f).app (op m)), ← NatTrans.naturality,
    ← hu, Category.assoc, ← NatTrans.comp_app, cokernel.condition]
  simp

variable [CountableAB4Star C]

lemma Acyclic.of_proZero_cokernel (h : Acyclic X) (f : X ⟶ Y) (hf : ProZero (cokernel f)) :
    Acyclic Y := by
  have s : IsSES (image.ι f) (cokernel.π f) := by
    refine ⟨?_, inferInstance, inferInstance⟩
    rw [← exactPair_epi_comp_iff (factorThruImage f), image.fac]
    exact .cokernel f
  exact acyclic_extension s.shortExact (h.of_epi (factorThruImage f)) hf.acyclic

lemma Acyclic.of_proIso (h : Acyclic X) {f : X ⟶ Y} (hf : f.IsProIso) :
    Acyclic Y :=
  h.of_proZero_cokernel f (proZero_cokernel_of_proIso hf)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tower
