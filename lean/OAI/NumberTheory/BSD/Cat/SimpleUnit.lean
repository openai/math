module

public import OAI.NumberTheory.BSD.Cat.Tensor
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.ScaleDefs

/-!
# Simplicity of the unit with strictly positive multiplicative length
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open Obj HeckeWeil.AR

variable (G : Stage) [G.Tensor] [G.TensorVol] [G.Strict]

theorem unit_cut (U : G.unit.Cut) : U = ⊥ ∨ U = ⊤ := by
  have := G.tensorFlat_of_vol

  -- Tensor of subobject and quotient vanishes. This uses that the two
  -- orders of applying the inclusion and the projection agree. We include
  -- the unit comparison explicitly to avoid needing coherence here.
  let t := G.unit.unitLeft.symm.trans G.unit.unitRight
  let p := U.proj ∘ₒ t.hom
  have hp : Function.Surjective p := U.proj_surjective.comp t.surjective
  have hz : p ∘ₒ G.unit.unitLeft.hom ∘ₒ U.incl ⊗ₕ G.unit.id = 0 := by
    change U.proj ∘ₒ G.unit.unitRight.hom ∘ₒ
      (G.unit.unitLeft.symm.hom ∘ₒ G.unit.unitLeft.hom) ∘ₒ U.incl ⊗ₕ G.unit.id = _
    rw [Iso.symm_hom_comp, Hom.id_comp, unitRight_nat]
    ext
    simp
  have he : (U.incl ⊗ₕ U.quot.id) ∘ₒ U.sub.id ⊗ₕ p = 0 := by
    rw [← Hom.tens_comp, Hom.comp_id, Hom.id_comp,
      ← Hom.id_comp U.incl, ← Hom.comp_id p, Hom.tens_comp]
    apply (Hom.cancel_left U.quot.unitLeft.bijective.1).mp
    rw [← Hom.assoc, unitLeft_nat, Hom.assoc, hz]
    simp
  have trivialCut : (⊤ : (U.sub ⊗ₒ U.quot).Cut) = ⊥ := by
    apply le_bot_iff.mp
    intro x _
    obtain ⟨y,rfl⟩ := Hom.id_tens_surjective hp U.sub x
    apply Hom.tens_id_injective U.incl_injective U.quot.flat
    rw [map_zero]
    exact DFunLike.congr_fun he y
  have e : (U.sub ⊗ₒ U.quot).vol = 0 := (congrArg len trivialCut).trans Cut.len_bot
  rw [TensorVol.vol_tens, Cut.vol_sub, Cut.vol_quot] at e
  rcases mul_eq_zero.mp e with e|e
  · exact .inl (eq_of_len_eq bot_le (Cut.len_bot.trans e.symm)).symm
  · exact .inr (eq_of_len_eq le_top (sub_eq_zero.mp e).symm)

end OAI.NumberTheory.ShaFiniteness.Stage
