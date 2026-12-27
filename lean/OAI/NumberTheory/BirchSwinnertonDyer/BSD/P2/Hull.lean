module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Stencil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram

/-!
# Stickers: degree bounds; normal closures
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open IntermediateField
open scoped Classical

namespace Primary.Sticker

variable (s t : Sticker)

abbrev K := IntermediateField.adjoin ℚ (s : Set Qbar)
abbrev Emb := s.K →ₐ[ℚ] Qbar


def equal (g h : GQ) : IntermediateField ℚ Qbar where
  carrier := {x | g x = h x}
  add_mem' := by simp; intros; simp_all
  mul_mem' := by simp; intros; simp_all
  inv_mem' := by simp
  algebraMap_mem' := by simp

local instance fd : FiniteDimensional ℚ s.K :=
  finiteDimensional_adjoin fun _ _ ↦ Algebra.IsIntegral.isIntegral _

lemma card_emb : Nat.card s.Emb = s.degree :=
  Nat.card_eq_fintype_card.trans (AlgHom.card ..)


lemma extend (i : s.Emb) : ∃ g : GQ, ∀ x : s.K, g x = i x := by
  obtain ⟨g,h⟩ := (Algebra.IsAlgebraic.algEquivEquivAlgHom ℚ Qbar).surjective
    (i.liftNormal Qbar)
  change g.toAlgHom = _ at h
  refine ⟨g,fun x ↦ ?_⟩
  change g.toAlgHom _ = _
  rw [h]
  exact i.liftNormal_commutes Qbar x

lemma agree (g h : GQ) (he : ∀ x ∈ s, g x = h x) :
    s.K ≤ equal g h :=
  adjoin_le_iff.mpr he

lemma degree_code {α : Type*} [Finite α] (f : GQ → α)
    (hf : ∀ g h, f g = f h → ∀ x ∈ s, g x = h x) :
    s.degree ≤ Nat.card α := by
  choose b hb using s.extend
  rw [← card_emb]
  refine Nat.card_le_card_of_injective (f ∘ b) ?_
  intro i j e
  ext x
  rw [← hb, ← hb]
  exact s.agree _ _ (hf _ _ e) x.property

lemma degree_union :
    degree (s ∪ t) ≤ s.degree * t.degree := by
  rw [degree, Finset.coe_union, adjoin_union]
  exact finrank_sup_le ..

def normal : FiniteGaloisIntermediateField ℚ Qbar where
  toIntermediateField := normalClosure ℚ s.K Qbar
  isGalois := by infer_instance

def hull (F : Level) : Level where
  field := F.field ⊔ s.normal
  isTotallyComplex := by
    let : Algebra F (F.field ⊔ s.normal : FiniteGaloisIntermediateField ℚ Qbar) :=
      (inclusion le_sup_left).toAlgebra
    exact NumberField.isTotallyComplex_of_algebra F _


variable (F : Level)

lemma hull_eq : (s.hull F).toIntermediateField =
    F.toIntermediateField ⊔ normalClosure ℚ s.K Qbar := rfl

lemma le_hull : F ≤ s.hull F := by rw [Level.le_iff,hull_eq]; exact le_sup_left

lemma hull_mem {x} (hx : x ∈ s) : x ∈ (s.hull F).toIntermediateField := by
  have : s.K ≤ (s.hull F).toIntermediateField := by
    rw [hull_eq]; exact s.K.le_normalClosure.trans le_sup_right
  exact this (subset_adjoin ℚ _ hx)

lemma res_hull {g h : GQ} (he : F.res g = F.res h)
    (hc : ∀ i : s.Emb, ∀ x, g (i x) = h (i x)) :
    (s.hull F).res g = (s.hull F).res h := by
  suffices le : (s.hull F).toIntermediateField ≤ equal g h by
    refine AlgEquiv.ext (fun x ↦ Subtype.ext ?_)
    rw [Level.coe_res,Level.coe_res]
    exact le x.property
  rw [hull_eq]
  refine sup_le ?_ (normalClosure_le_iff.mpr ?_)
  · intro x hx
    exact (F.coe_res g ⟨x,hx⟩).symm.trans (by rw [he,F.coe_res])
  · intro i x hx
    obtain ⟨y,rfl⟩ := hx
    exact hc i y


lemma fix_hull (g : GQ) (hg : F.res g = 1)
    (fix : ∀ b : GQ, ∀ x ∈ s, (b⁻¹*g*b) x = x) :
    (s.hull F).res g = 1 := by
  rw [← map_one (s.hull F).res]
  refine s.res_hull F (by rw [hg,map_one]) (fun i x ↦ ?_)
  obtain ⟨b,hb⟩ := s.extend i
  rw [← hb]
  apply b.symm.injective
  change (b⁻¹*g*b) x = b.symm (b x)
  rw [b.symm_apply_apply]
  exact s.agree _ 1 (fix b) x.property

end Primary.Sticker


namespace Level

variable (F : Level)

open Primary



def spark : Qbar :=
  (Field.exists_primitive_element ℚ F).choose

lemma spark_mem : F.spark ∈ F.toIntermediateField :=
  (Field.exists_primitive_element ℚ F).choose.property

lemma spark_le {K : IntermediateField ℚ Qbar} (h : F.spark ∈ K) :
    F.toIntermediateField ≤ K := by
  let i := F.toIntermediateField.val
  have le : ⊤ ≤ K.comap i := by
    refine (Field.exists_primitive_element ℚ F).choose_spec.ge.trans ?_
    rw [adjoin_simple_le_iff]
    exact h
  intro x hx
  exact le (show (⟨x,hx⟩ : F) ∈ (⊤ : IntermediateField ℚ F) from trivial)

lemma spark_res (g h : GQ) (he : g F.spark = h F.spark) : F.res g = F.res h := by
  have le : F.toIntermediateField ≤ Sticker.equal g h := F.spark_le he
  refine AlgEquiv.ext (fun x ↦ Subtype.ext ?_)
  rw [coe_res,coe_res]
  exact le x.property

end Level

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
