module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element.ElementSubobject

/-!
# Exactness on Banach vectors

Wrapper around the element criterion for exactness in reduced abelian
sheaves. (All exactness and mono/epi here refer to the underlying
sheaves, except isomorphism which is detected there.)
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Vol.Ban
open Probe
variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜] {X Y Z : Ban 𝕜 P}

lemma mono_hom_iff_act (f : X ⟶ Y) : Mono f.hom ↔ Function.Injective f.act :=
  Element.mono_iff_act f.hom
lemma epi_hom_iff_act (f : X ⟶ Y) : Epi f.hom ↔ Function.Surjective f.act :=
  Element.epi_iff_act f.hom
lemma iso_iff_act (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f.act :=
  (isIso_hom_iff _).symm.trans (Element.isIso_iff_act f.hom)

lemma act_injective (f : X ⟶ Y) [Mono f.hom] : Function.Injective f.act :=
  (mono_hom_iff_act _).mp inferInstance
lemma act_surjective (f : X ⟶ Y) [Epi f.hom] : Function.Surjective f.act :=
  (epi_hom_iff_act _).mp inferInstance

lemma exact_iff_act (f : X ⟶ Y) (g : Y ⟶ Z) (w : f.hom ≫ g.hom = 0) :
    (ShortComplex.mk f.hom g.hom w).Exact ↔
      ∀ y, g.act y = 0 → ∃ x, f.act x = y :=
  Element.exact_mk_iff_act f.hom g.hom w

lemma exact_iff_act_exact (f : X ⟶ Y) (g : Y ⟶ Z) (w : f.hom ≫ g.hom = 0) :
    (ShortComplex.mk f.hom g.hom w).Exact ↔ Function.Exact f.act g.act :=
  Element.exact_iff_act_function_exact _

lemma shortExact_iff_act (f : X ⟶ Y) (g : Y ⟶ Z) (w : f.hom ≫ g.hom = 0) :
    (ShortComplex.mk f.hom g.hom w).ShortExact ↔
      Function.Injective f.act ∧
        (∀ y, g.act y = 0 → ∃ x, f.act x = y) ∧ Function.Surjective g.act :=
  Element.shortExact_mk_iff_act f.hom g.hom w

lemma sub_le_iff_emem {S T : Subobject X.obj} :
    S ≤ T ↔ ∀ ⦃x : X.E⦄, x ∈ₑ S.part → x ∈ₑ T.part := Element.sub_ele
lemma sub_ext_emem {S T : Subobject X.obj}
    (h : ∀ x : X.E, x ∈ₑ S.part ↔ x ∈ₑ T.part) : S = T := Element.sub_eext h
lemma factors_iff_act {S : Subobject Y.obj} {f : X ⟶ Y} :
    S.Factors f.hom ↔ ∀ x, f.act x ∈ₑ S.part := Element.factors_emem

namespace E

variable {S T : Subobject X.obj} {x : X.E}

@[simp] lemma mem_part_mk {f : Y ⟶ X} [Mono f.hom] :
    x ∈ₑ (Subobject.mk f.hom).part ↔ ∃ y, f.act y = x := Element.emem_part_mk

@[simp] lemma mem_part_kernel {f : X ⟶ Y} :
    x ∈ₑ (kernelSubobject f.hom).part ↔ f.act x = 0 := Element.emem_part_kernel

@[simp] lemma mem_part_image {f : Y ⟶ X} :
    x ∈ₑ (imageSubobject f.hom).part ↔ ∃ y, f.act y = x := Element.emem_part_image

@[simp] lemma mem_part_push {U : Subobject Y.obj} {f : Y ⟶ X} :
    x ∈ₑ (U.push f.hom).part ↔ ∃ y : Y.E, y ∈ₑ U.part ∧ f.act y = x := Element.emem_part_push

@[simp] lemma mem_part_pull {U : Subobject Y.obj} {f : X ⟶ Y} :
    x ∈ₑ (U.pull f.hom).part ↔ f.act x ∈ₑ U.part := Element.emem_part_pull

@[simp] lemma mem_part_inf :
    x ∈ₑ (S ⊓ T).part ↔ x ∈ₑ S.part ∧ x ∈ₑ T.part := Element.emem_part_inf

@[simp] lemma mem_part_sup :
    x ∈ₑ (S ⊔ T).part ↔ ∃ y : X.E, y ∈ₑ S.part ∧ ∃ z : X.E, z ∈ₑ T.part ∧ y+z = x :=
  Element.emem_part_sup

@[simp] lemma mem_part_iInf {ι : Sort*} {S : ι → Subobject X.obj} :
    x ∈ₑ (⨅ i, S i).part ↔ ∀ i, x ∈ₑ (S i).part := Element.emem_part_iInf

end E

/-- Construct a morphism on vectors. -/
def ofAct (f : X.E →ₗ[𝕜] Y.E) (comm : ∀ (p : P.Operator) x, f (p • x) = p • f x) :
    X ⟶ Y :=
  ⟨Element.ofElt f.toAddMonoidHom comm, by
    intro a
    refine Element.act_ext fun x => ?_
    rw [Element.act_comp, Element.act_comp, Element.act_ofElt]
    exact f.map_smul a x⟩

@[simp] lemma ofAct_act (f : X.E →ₗ[𝕜] Y.E) (comm) : (ofAct f comm).act = f := by
  ext
  exact DFunLike.congr_fun (Element.act_ofElt f.toAddMonoidHom comm) _

end BSD.P3.Vol.Ban

end OAI.NumberTheory.BirchSwinnertonDyer
