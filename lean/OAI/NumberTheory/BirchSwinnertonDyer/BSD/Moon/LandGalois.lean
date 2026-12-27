module

public import Mathlib.FieldTheory.KrullTopology

/-!
# Compactness of absolute Galois groups

We use this for function fields of arithmetic schemes, including
positive characteristic. We want the group of the algebraic closure,
even when not a Galois extension.
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open IntermediateField Filter Topology

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- Compactness in the Krull topology (no perfectness required). -/
theorem compact_galois [Algebra.IsAlgebraic K L] : CompactSpace Gal(L/K) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.mpr fun q _ => ?_⟩
  let l : Filter Gal(L/K) := ↑q
  -- On any finite subextension the ultrafilter eventually agrees on values.
  have agree (E : IntermediateField K L) [FiniteDimensional K E] :
      ∃ f : E →ₐ[K] L, ∀ᶠ σ in l, ∀ x : E, σ x = f x := by
    let S (f : E →ₐ[K] L) := {σ : Gal(L/K) | ∀ x : E, σ x = f x}
    have : (⋃ f ∈ Set.univ, S f) ∈ q := by
      apply Filter.mem_of_superset (univ_mem (f := l)) ?_
      exact fun σ _ => Set.mem_iUnion₂.mpr ⟨σ.toAlgHom.comp E.val, trivial, fun _ => rfl⟩
    obtain ⟨f, -, h⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp this
    exact ⟨f, h⟩
  have atVal (x : L) : ∃ y, ∀ᶠ σ in l, σ x = y := by
    have : FiniteDimensional K K⟮x⟯ :=
      adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    obtain ⟨f, h⟩ := agree K⟮x⟯
    let x' : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
    exact ⟨f x', h.mono fun _ hs => hs x'⟩
  choose b hb using atVal
  let f : L →ₐ[K] L := {
    toFun := b
    map_zero' := by obtain ⟨σ, h⟩ := (hb 0).exists; rw [← h, map_zero]
    map_one' := by obtain ⟨σ, h⟩ := (hb 1).exists; rw [← h, map_one]
    map_add' x y := by
      obtain ⟨σ, h, hx, hy⟩ := ((hb (x + y)).and ((hb x).and (hb y))).exists
      rw [← h, ← hx, ← hy, map_add]
    map_mul' x y := by
      obtain ⟨σ, h, hx, hy⟩ := ((hb (x * y)).and ((hb x).and (hb y))).exists
      rw [← h, ← hx, ← hy, map_mul]
    commutes' x := by obtain ⟨σ, h⟩ := (hb (algebraMap K L x)).exists; rw [← h, σ.commutes]
  }
  let τ : Gal(L/K) := AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f)
  refine ⟨τ, trivial, fun s hs => ?_⟩
  have hs' : (τ * ·) ⁻¹' s ∈ 𝓝 1 :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff K L _).mp hs'
  obtain ⟨g, hg⟩ := agree E
  refine hg.mono fun σ hσ => ?_
  have : τ⁻¹ * σ ∈ E.fixingSubgroup := by
    refine (E.mem_fixingSubgroup_iff _).mpr fun x hx => ?_
    obtain ⟨δ, hδ, hx'⟩ := (hg.and (hb x)).exists
    have : σ x = τ x := (hσ ⟨x, hx⟩).trans ((hδ ⟨x, hx⟩).symm.trans hx')
    rw [AlgEquiv.mul_apply, this]
    exact τ.symm_apply_apply x
  change σ ∈ s
  simpa using h this

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
