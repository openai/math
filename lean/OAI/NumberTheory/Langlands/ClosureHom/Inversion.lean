module

public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Inverting closure homomorphisms
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {K L : Type} [Field K] [Field L]

theorem exists_inverse (f : ClosureHom K L) (h : Function.Surjective f.base) :
    ∃ g : ClosureHom L K, f.comp g = id L ∧ g.comp f = id K := by
  let e := RingEquiv.ofBijective f.base ⟨f.base.injective, h⟩
  let b := of e.symm.toRingHom
  obtain ⟨σ, hσ⟩ := exists_auto (f.comp b) (id L)
    (RingHom.ext fun x => e.apply_symm_apply x)
  rw [comp_assoc] at hσ
  exact ⟨_, hσ, f.comp_left_cancel (by rw [← comp_assoc, hσ, id_comp, comp_id])⟩

theorem bijective_galMap (f : ClosureHom K L) (h : Function.Surjective f.base) :
    Function.Bijective f.galMap := by
  obtain ⟨g, hfg, hgf⟩ := exists_inverse f h
  have left : Function.LeftInverse g.galMap f.galMap :=
    fun x => by rw [← comp_galMap_apply, hfg, id_galMap_apply]
  have right : Function.RightInverse g.galMap f.galMap :=
    fun x => by rw [← comp_galMap_apply, hgf, id_galMap_apply]
  exact ⟨left.injective, right.surjective⟩

end OAI.NumberTheory.Langlands.ClosureHom
