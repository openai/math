module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ZHat.ZHatLift
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Construction of the degree homomorphism
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace LocalDegreeImpl

section
open FiniteField Function
variable (k l : Type*) [Field k] [Fintype k] [Field l] [Algebra k l]
    [Algebra.IsAlgebraic k l]

private lemma restrict_frob (E : Type*) [Field E] [Finite E] [Algebra k E] (i : E →ₐ[k] l) :
    galRestrict i (frobeniusAlgEquivOfAlgebraic k l) = frobeniusAlgEquivOfAlgebraic k E := by
  apply DFunLike.ext _ _
  intro x
  apply (show Injective i from i.injective)
  rw [galRestrict_apply, coe_frobeniusAlgEquivOfAlgebraic,
    coe_frobeniusAlgEquivOfAlgebraic, map_pow]

private lemma dense_frob : DenseRange (fun n : ℕ => frobeniusAlgEquivOfAlgebraic k l ^ n) := by
  intro σ
  apply mem_closure_iff.mpr
  intro U hU hσ
  have h : (σ * ·) ⁻¹' U ∈ nhds 1 :=
    (hU.preimage (by fun_prop)).mem_nhds (by simpa)
  obtain ⟨E,hE,h⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  have : Finite E := Module.finite_of_finite k
  obtain ⟨n,hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k E).2 (galRestrict E.val σ)
  dsimp only at hn
  refine ⟨_,?_,n.val,rfl⟩
  let τ := frobeniusAlgEquivOfAlgebraic k l ^ n.val
  have he : galRestrict E.val (σ⁻¹ * τ) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one]
    rw [← hn, ← restrict_frob k l E E.val, ← map_pow]
  have hf : σ⁻¹ * τ ∈ E.fixingSubgroup := by
    apply (E.mem_fixingSubgroup_iff _).mpr
    intro x hx
    have := galRestrict_apply E.val (σ⁻¹ * τ) ⟨x,hx⟩
    rw [he] at this
    exact this.symm
  simpa using h hf

lemma finite_degree_iso [IsAlgClosure k l] :
    ∃ d : Gal(l/k) →ₜ* Multiplicative ZHat, Bijective d ∧
      d (frobeniusAlgEquivOfAlgebraic k l) = ZHat.gen := by
  have : IsAlgClosed l := IsAlgClosure.isAlgClosed k
  obtain ⟨f,hf⟩ := ZHat.exists_lift (frobeniusAlgEquivOfAlgebraic k l)
  have hfi : Injective f := by
    apply (injective_iff_map_eq_one f).mpr
    intro x hx
    apply Multiplicative.toAdd.injective
    apply ZHat.ext
    intro n
    have : Fact (Nat.Prime (ringChar k)) := ⟨CharP.prime_ringChar k⟩
    let E := Extension k (ringChar k) n
    let i : E →ₐ[k] l := IsAlgClosed.lift
    change ZHat.evalMul n x = ZHat.evalMul n 1
    rw [map_one, ← ZHat.map_eq_one_iff ((galRestrict i).comp f)]
    · simp [hx]
    · change orderOf (galRestrict i (f ZHat.gen)) = _
      rw [hf, restrict_frob,
        orderOf_frobeniusAlgEquivOfAlgebraic]
      exact finrank_extension ..
  have hfs : Surjective f := by
    intro σ
    exact (dense_frob k l).induction_on σ (isCompact_range f.continuous).isClosed
      (fun n => ⟨ZHat.gen ^ n,by rw [map_pow, hf]⟩)
  let e := MulEquiv.ofBijective f ⟨hfi,hfs⟩
  let h := e.toEquiv.toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap
  refine ⟨⟨e.symm.toMonoidHom,h.symm.continuous⟩, e.symm.bijective, ?_⟩
  rw [← hf]
  exact e.symm_apply_apply _
end

open scoped LocalNorm

lemma exists_map (F : Type*) [NontriviallyNormedField F] [LocalFld F] :
    ∃ d : GalAbs F →ₜ* Multiplicative ZHat, Function.Surjective d ∧
      d.ker = localInertia F ∧
      ∀ σ, IsLocalArithFrob F σ ↔ d σ = ZHat.gen := by
  let := Fintype.ofFinite (LocalRes F)
  obtain ⟨d,hd,hd1⟩ := finite_degree_iso (LocalRes F) (LocalRes (AlgebraicClosure F))
  refine ⟨d.comp (residueGal F), hd.2.comp (residueGal_surjective F), ?_, fun σ => ?_⟩
  · rw [← ker_residueGal]
    ext σ
    change d (residueGal F σ) = 1 ↔ residueGal F σ = 1
    rw [← map_one d, hd.1.eq_iff]
  · change _ ↔ d (residueGal F σ) = _
    rw [isLocalArithFrob_iff_residue, ← hd1, hd.1.eq_iff, DFunLike.ext_iff,
      Nat.card_eq_fintype_card]
    rfl

end LocalDegreeImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
