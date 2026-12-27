module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Extension

/-!
# Embedding valued extensions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter IsLocalRing Polynomial

namespace BSD.P4.Disk.Pairs

variable {C K : Type} [Field C] [Field K] [IsAlgClosed C]
    {O : ValuationSubring C} {V : ValuationSubring K} {g : C →+* K}

lemma closed_residue : IsAlgClosed (ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ fun p hm hi => ?_
  have hl : p ∈ lifts (residue O) := map_surjective _ residue_surjective p
  obtain ⟨q,hq,hd,m⟩ := lifts_and_degree_eq_and_monic hl hm
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero C q
    (by rw [hd]; exact hi.degree_pos.ne')
  obtain ⟨x,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral O x from ⟨q,m,hx⟩)
  rw [aeval_def, eval₂_at_apply] at hx
  exact ⟨residue O x, by rw [← hq, eval_map_apply,
    (IsFractionRing.injective O C) (hx.trans (map_zero _).symm), map_zero]⟩

lemma Above.embedding_field (h : Above O V g) (hm : maximalIdeal O ≠ ⊥) :
    ∃ (u : Ultrafilter (Finset V)) (j : K →+* Up u C),
      j.comp g = Pairs.diag u ∧ ∀ x ∈ V, j x ∈ upVal u O := by
  let := (cut g h.maps).toAlgebra
  have : FaithfulSMul O V :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr fun _ _ e =>
      Subtype.ext (g.injective (congrArg Subtype.val e))
  have : IsLocalHom (algebraMap O V) := h.cut_local
  have : IsAlgClosed (ResidueField O) := closed_residue
  obtain ⟨u,f,hf,ef⟩ := embedding (S := V) C hm
  let f' := (upMap u (incl O)).comp f
  have hf' : Function.Injective f' := (upMap_inj _ _ Subtype.val_injective).comp hf
  refine ⟨u, IsFractionRing.lift hf', ?_, ?_⟩
  · refine IsFractionRing.ringHom_ext fun x : O => ?_
    change IsFractionRing.lift hf' ((algebraMap V K) (algebraMap O V x)) = _
    rw [IsFractionRing.lift_algebraMap]
    exact congrArg (upMap u (incl O)) (ef x)
  · intro x hx
    exact (mem_upVal ..).mpr ⟨f ⟨x,hx⟩, (IsFractionRing.lift_algebraMap hf' (K := K) ⟨x,hx⟩).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
