module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level

open NumberField Topology

theorem exists_sup_field (E : Level) (L : FiniteGaloisIntermediateField ℚ Qbar) :
    ∃ F : Level, F.field = E.field ⊔ L := by
  let M := E.field ⊔ L
  let : Algebra E M := (IntermediateField.inclusion le_sup_left).toAlgebra
  exact ⟨⟨M, isTotallyComplex_of_algebra E M⟩, rfl⟩

lemma ker_res_of_sup_field (E F : Level) (L : FiniteGaloisIntermediateField ℚ Qbar)
    (h : F.field = E.field ⊔ L) :
    F.res.ker = E.res.ker ⊓ L.toIntermediateField.fixingSubgroup := by
  rw [ker_res, ker_res, ← IntermediateField.fixingSubgroup_sup]
  unfold toIntermediateField; rw [h]; rfl

theorem exists_ker_res_subset {s : Set GQ} (hs : s ∈ 𝓝 1) :
    ∃ F : Level, (F.res.ker : Set GQ) ⊆ s := by
  obtain ⟨L, hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois s).mp hs
  obtain ⟨E⟩ := (inferInstance : Nonempty Level)
  obtain ⟨F,hF⟩ := exists_sup_field E L
  refine ⟨F, ?_⟩
  rw [ker_res_of_sup_field E F L hF]
  exact fun _ h => hL h.2

theorem exists_ker_res_eq (E : Level) (S : Subgroup GQ) [S.Normal]
    (ho : IsOpen (S : Set GQ)) (hle : S ≤ E.res.ker) :
    ∃ F : Level, E ≤ F ∧ F.res.ker = S := by
  obtain ⟨L,hL⟩ := GalAbs.exists_quotient_ker_eq S ho
  rw [GalAbs.quotient_ker_val] at hL
  obtain ⟨F,hF⟩ := exists_sup_field E L
  refine ⟨F, ?_, ?_⟩
  · change E.field ≤ F.field; rw [hF]; exact le_sup_left
  · rw [ker_res_of_sup_field E F L hF, hL, inf_eq_right.mpr hle]

/-- Continuous maps to discrete spaces factor through levels. -/
theorem exists_res_eq_imp {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    {f : GQ → X} (hf : Continuous f) :
    ∃ F : Level, ∀ g h, F.res g = F.res h → f g = f h := by
  let u : Set (GQ × GQ) := {p | f (p.1 * p.2) = f p.2}
  have hu : IsOpen u :=
    (isOpen_discrete {x : X × X | x.1 = x.2}).preimage
      ((hf.comp (continuous_fst.mul continuous_snd)).prodMk (hf.comp continuous_snd))
  have hs : {1} ×ˢ Set.univ ⊆ u := by
    rintro ⟨x,y⟩ ⟨hx,_⟩
    change x = 1 at hx
    simp [u, hx]
  obtain ⟨v, w, hv, _, hone, hw, hvw⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hu hs
  obtain ⟨F,hF⟩ := exists_ker_res_subset (hv.mem_nhds (hone (Set.mem_singleton _)))
  refine ⟨F, fun g h he => ?_⟩
  have hv' : g * h⁻¹ ∈ v := hF (show F.res _ = 1 by simp [he])
  have : f ((g * h⁻¹) * h) = _ := hvw (Set.mk_mem_prod hv' (hw (Set.mem_univ h)))
  simpa using this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level
