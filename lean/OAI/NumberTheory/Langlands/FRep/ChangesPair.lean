module

public import OAI.NumberTheory.Langlands.FRep.BaseChangePair
public import OAI.NumberTheory.Langlands.FRep.Changes
import OAI.NumberTheory.Langlands.FRep.BaseChangeInjective

/-!
# Base change pairs from pointwise compatibility
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

open scoped TensorProduct

variable {E : Type} [NontriviallyNormedField E]
    {L : Type} [NormedField L] [NormedAlgebra E L]
    {G : Type} [Group G] [TopologicalSpace G]
    {X : FRep E G}

lemma changes_extendZ1 (c : X.Z1) : Changes E c (X.extendZ1 L c) := by
  let i := TensorProduct.mk E L X 1
  refine ⟨i.toAddMonoidHom, fun a x => ?_, fun _ _ => rfl, fun _ => rfl⟩
  change i (a • x) = algebraMap E L a • i x
  rw [map_smul, IsScalarTower.algebraMap_smul]

lemma baseChangePair_of_changes {m : Submodule E X.H1}
    {n : Submodule L (X.baseChange L).H1}
    (up : ∀ {c d}, Changes E c d → X.mkH1 c ∈ m → (X.baseChange L).mkH1 d ∈ n)
    (down : ∀ {c d}, Changes E d c → (X.baseChange L).mkH1 d ∈ n → X.mkH1 c ∈ m) :
    BaseChangePair m n := by
  intro z
  constructor
  · intro hz
    rw [mem_baseChange_iff_contract]
    intro r
    obtain ⟨d,c,hd,hc,h⟩ := X.baseChangeH1_representatives L z r
    rw [hc]
    apply down _ (hd ▸ hz)
    refine ⟨(contract r).toAddMonoidHom, ?_, X.contract_intertwines r, fun g => (h g).symm⟩
    intro a (x : L ⊗[E] X)
    change contract r (algebraMap E L a • x) = a • contract r x
    rw [IsScalarTower.algebraMap_smul, map_smul]
  · rintro ⟨w,rfl⟩
    induction w using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add, map_add]; exact n.add_mem ih ih'
    | tmul a x =>
      change X.baseChangeH1 L (a ⊗ₜ[E] x.val) ∈ n
      rw [baseChangeH1_tmul]
      obtain ⟨c,hc⟩ := X.mkH1_surjective x.val
      rw [← hc, extendH1_mkH1]
      exact n.smul_mem a (up (changes_extendZ1 c) (hc.symm ▸ x.property))

end OAI.NumberTheory.Langlands.FRep
