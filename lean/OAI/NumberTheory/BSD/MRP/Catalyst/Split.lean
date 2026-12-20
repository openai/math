module
public import OAI.NumberTheory.BSD.MRP.Catalyst.Defs
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj
import OAI.NumberTheory.BSD.MRP.Catalyst.Attains

/-!
# Splitting after tensoring with a catalyst
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Catalyst
open ShaFiniteness Stage Obj HeckeWeil.AR Filter Function

variable {C : Stage} [C.Tensor] [C.TensorVol] [Catalyst C]
variable {W X Y Z : C.Obj}

private theorem eventually_bridge_self (f : W ⟶ₒ X) (g : X ⟶ₒ Z) :
    ∀ᶠ B in catalysts C, Attains (f ⊗ₕ B.id) (g ⊗ₕ B.id) (min f.rk g.rk) := by
  obtain ⟨A, hA, t, ht⟩ := bridge f g
  have h : Attains (f ⊗ₕ A.id) (g ⊗ₕ A.id) (min f.rk g.rk) := ⟨t, ht⟩
  filter_upwards [eventually_mem_cone hA] with B hB
  obtain ⟨D, hD, ⟨e⟩⟩ := hB
  have := (h.tensRight D).assoc.spectator e
  rwa [hD, mul_one] at this

/-- Rectangular variant; and quantifies over all sufficiently divisible spectators. -/
theorem eventually_bridge (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) :
    ∀ᶠ B in catalysts C, ∃ t : X ⊗ₒ B ⟶ₒ Y ⊗ₒ B,
      (g ⊗ₕ B.id ∘ₒ t ∘ₒ f ⊗ₕ B.id).rk = min f.rk g.rk := by
  filter_upwards [eventually_bridge_self (X.inl Y ∘ₒ f) (g ∘ₒ X.snd Y)] with B h
  have hs : Surjective (X.snd Y) := fun y => ⟨(0,y),rfl⟩
  rw [Hom.rk_comp_of_injective inl_injective, Hom.rk_comp_of_surjective _ hs,
    ← Hom.id_comp B.id, Hom.tens_comp, Hom.tens_comp] at h
  exact h.of_middle

theorem eventually_compare (X Y : C.Obj) :
    ∀ᶠ B in catalysts C, ∃ t : X ⊗ₒ B ⟶ₒ Y ⊗ₒ B, t.rk = min X.vol Y.vol := by
  simpa only [id_tens_id, Hom.id_comp, Hom.comp_id, Hom.rk_id] using eventually_bridge X.id Y.id

variable [C.Strict]

theorem eventually_iso (h : X.vol = Y.vol) :
    ∀ᶠ B in catalysts C, Nonempty (X ⊗ₒ B ≅ₒ Y ⊗ₒ B) := by
  filter_upwards [eventually_compare X Y, eventually_vol_one C] with B he hB
  obtain ⟨t, ht⟩ := he
  refine ⟨⟨t, Hom.rk_eq_src.mp ?_, Hom.rk_eq_tgt.mp ?_⟩⟩ <;>
    simp only [ht, TensorVol.vol_tens, hB, mul_one, h, min_self]

theorem eventually_split_mono (f : X ⟶ₒ Y) (hf : Injective f) :
    ∀ᶠ B in catalysts C, ∃ g, g ∘ₒ (f ⊗ₕ B.id) = (X ⊗ₒ B).id := by
  filter_upwards [eventually_bridge f X.id, eventually_vol_one C] with B he hB
  obtain ⟨t, ht⟩ := he
  have h : (t ∘ₒ f ⊗ₕ B.id).rk = (X ⊗ₒ B).vol := by
    simpa only [id_tens_id, Hom.id_comp, Hom.rk_id, Hom.rk_of_injective hf, min_self,
      TensorVol.vol_tens, hB, mul_one] using ht
  let e : X ⊗ₒ B ≅ₒ X ⊗ₒ B := ⟨_, Hom.rk_eq_src.mp h, Hom.rk_eq_tgt.mp h⟩
  exact ⟨e.symm.hom ∘ₒ t, Hom.ext e.symm_apply_apply⟩

theorem eventually_split_epi (f : X ⟶ₒ Y) (hf : Surjective f) :
    ∀ᶠ B in catalysts C, ∃ g, (f ⊗ₕ B.id) ∘ₒ g = (Y ⊗ₒ B).id := by
  filter_upwards [eventually_bridge Y.id f, eventually_vol_one C] with B he hB
  obtain ⟨t, ht⟩ := he
  have h : (f ⊗ₕ B.id ∘ₒ t).rk = (Y ⊗ₒ B).vol := by
    simpa only [id_tens_id, Hom.comp_id, Hom.rk_id, Hom.rk_of_surjective hf, min_self,
      TensorVol.vol_tens, hB, mul_one] using ht
  let e : Y ⊗ₒ B ≅ₒ Y ⊗ₒ B := ⟨_, Hom.rk_eq_src.mp h, Hom.rk_eq_tgt.mp h⟩
  exact ⟨t ∘ₒ e.symm.hom, Hom.ext e.apply_symm_apply⟩

theorem eventually_proj_tens (U : X.Cut) :
    ∀ᶠ B in catalysts C, ∃ p : X ⊗ₒ B ⟶ₒ X ⊗ₒ B, p.IsProj (B.tensRight.cut U) := by
  filter_upwards [eventually_split_mono U.incl U.incl_injective] with B h
  obtain ⟨g, hg⟩ := h
  exact ⟨_, Hom.IsProj.of_comp hg⟩

end OAI.NumberTheory.BSD.MRP.Catalyst
