module

public import OAI.AlgebraicGeometry.Langlands.CFF.Width

/-! # All affine rings in a curve function field are Noetherian -/

@[expose] public section

noncomputable section
open IntermediateField Set

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]

/-- Quotient dimension estimate via width. -/
theorem finite_lift (R : Subalgebra k F) {A : Type*} [CommRing A] [Algebra k A]
    (f : R →ₐ[k] A) (hs : Function.Surjective f)
    {t : R} (ht : t ≠ 0) (hf : f t = 0) :
    Module.Finite k A := by
  cases subsingleton_or_nontrivial A
  · infer_instance
  let T : F := t
  have hT : Transcendental k T := by
    apply transcendental_of_not_const
    intro a ha
    have : algebraMap k R a = t := Subtype.ext ha
    rw [← this, AlgHom.commutes, map_eq_zero] at hf
    exact ht (this.symm.trans (by rw [hf, map_zero]))
  have := finite_gen hT
  let b := Module.Free.chooseBasis k A
  choose v hv using fun i ↦ hs (b i)
  have : Finite (Module.Free.ChooseBasisIndex k A) := by
    apply (width R t (fun h ↦ ht (Subtype.ext h)) v _).finite
    intro s c hh
    obtain ⟨d, hd⟩ := hh
    apply linearIndependent_iff'.mp b.linearIndependent
    have H := congrArg f hd
    simpa only [map_sum, map_smul, hv, map_mul, hf, zero_mul] using H
  exact Module.Finite.of_basis b

theorem finite_quotient (R : Subalgebra k F) {I : Ideal R} (hI : I ≠ ⊥) :
    Module.Finite k (R ⧸ I) := by
  obtain ⟨t, ht, ht'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  exact finite_lift R _ (Ideal.Quotient.mkₐ_surjective k I) ht'
    (Ideal.Quotient.eq_zero_iff_mem.mpr ht)

theorem noetherian (R : Subalgebra k F) : IsNoetherianRing R := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  obtain rfl | hI := eq_or_ne I ⊥
  · exact Submodule.fg_bot
  obtain ⟨t, ht, ht'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let J := Ideal.span ({t} : Set R)
  have : Module.Finite k (R ⧸ J) := finite_quotient R
    (by simpa [J] using ht')
  have : IsNoetherian R (R ⧸ J) := isNoetherian_of_tower k inferInstance
  apply Submodule.fg_of_fg_map_of_fg_inf_ker J.mkQ
  · exact IsNoetherian.noetherian _
  · rw [Submodule.ker_mkQ, inf_of_le_right (show J ≤ I from Ideal.span_le.mpr (singleton_subset_iff.mpr ht))]
    exact Submodule.fg_span_singleton _

end OAI.AlgebraicGeometry.Langlands.CFF
