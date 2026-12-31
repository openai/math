module

public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Conjugacy of absolute Galois restriction maps
-/

public section
namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L M N : Type} [Field K] [Field L] [Field M] [Field N]

lemma exists_conj {i j : ClosureHom K L} (h : i.base = j.base) :
    ∃ s : AbsGal K, ∀ g, s * i.galMap g = j.galMap g * s := by
  obtain ⟨s, rfl⟩ := i.exists_auto j h
  refine ⟨s⁻¹, fun g => ?_⟩
  rw [comp_galMap_apply, auto_galMap_apply, mul_inv_cancel_right]

lemma exists_conj_square
    {i : ClosureHom K L} {j : ClosureHom L N}
    {i' : ClosureHom K M} {j' : ClosureHom M N}
    (h : j.base.comp i.base = j'.base.comp i'.base) :
    ∃ s : AbsGal K, ∀ g, s * i.galMap (j.galMap g) = i'.galMap (j'.galMap g) * s := by
  simp_rw [← comp_galMap_apply]
  exact exists_conj h

end OAI.NumberTheory.Langlands.ClosureHom
