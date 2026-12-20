module

public import OAI.NumberTheory.BSD.Cat.Arrow.Tensor
import OAI.NumberTheory.BSD.Cat.Arrow.Perturb

/-!
# Attainable bridge ranks

Internal helper lemmas for both the consequences and the construction
of the catalyst property.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP.Catalyst

open ShaFiniteness Stage Obj HeckeWeil.AR

variable {C : Stage} {W X Y Z : C.Obj}

@[expose] def Attains (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) (r : ℝ) : Prop :=
  ∃ t : X ⟶ₒ Y, (g ∘ₒ t ∘ₒ f).rk = r

namespace Attains

variable {W' X' Y' Z' : C.Obj}
variable {f : W ⟶ₒ X} {g : Y ⟶ₒ Z} {r : ℝ}

theorem zero (f : W ⟶ₒ X) (g : Y ⟶ₒ Z) : Attains f g 0 :=
  ⟨0, by simp⟩

theorem le (h : Attains f g r) : r ≤ min f.rk g.rk := by
  obtain ⟨t,rfl⟩ := h
  exact le_min ((g.rk_comp_le_right _).trans (t.rk_comp_le_right f)) (g.rk_comp_le_left _)

/-- Replace outer legs by other arrows with the same range and kernel. -/
theorem congr (h : Attains f g r) {f' : W' ⟶ₒ X} {g' : Y ⟶ₒ Z'}
    (hf : f.range = f'.range) (hg : g.ker = g'.ker) : Attains f' g' r := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t, by rw [Hom.rk_sandwich_gap, Hom.rk_sandwich_gap, hf, hg]⟩

/-- Remove middle factors by absorbing them into the bridge. -/
theorem of_middle {u : X ⟶ₒ X'} {v : Y' ⟶ₒ Y}
    (h : Attains (u ∘ₒ f) (g ∘ₒ v) r) : Attains f g r := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨v ∘ₒ t ∘ₒ u, by simp only [Hom.assoc]⟩

theorem iso (h : Attains f g r) {f' : W' ⟶ₒ X'} {g' : Y' ⟶ₒ Z'}
    (w : W ≅ₒ W') (x : X ≅ₒ X') (y : Y ≅ₒ Y') (z : Z ≅ₒ Z')
    (hf : x.hom ∘ₒ f = f' ∘ₒ w.hom) (hg : z.hom ∘ₒ g = g' ∘ₒ y.hom) :
    Attains f' g' r := by
  obtain ⟨t,rfl⟩ := h
  refine ⟨y.hom ∘ₒ t ∘ₒ x.symm.hom, ?_⟩
  rw [← w.rk_pre, ← z.rk_post (g ∘ₒ t ∘ₒ f)]
  simp only [Hom.assoc]
  rw [← hf, ← Hom.assoc g', ← hg, Hom.assoc]
  rw [show x.symm.hom ∘ₒ x.hom ∘ₒ f = f from Hom.ext fun _ => x.symm_apply_apply _]

variable [C.Tensor] {A B D : C.Obj}

theorem assoc
    (h : Attains ((f ⊗ₕ A.id) ⊗ₕ B.id) ((g ⊗ₕ A.id) ⊗ₕ B.id) r) :
    Attains (f ⊗ₕ (A ⊗ₒ B).id) (g ⊗ₕ (A ⊗ₒ B).id) r := by
  rw [← id_tens_id]
  exact h.iso _ _ _ _ (assoc_nat ..) (assoc_nat ..)

theorem braid (h : Attains (A.id ⊗ₕ f) (A.id ⊗ₕ g) r) :
    Attains (f ⊗ₕ A.id) (g ⊗ₕ A.id) r :=
  h.iso _ _ _ _ (braid_nat ..) (braid_nat ..)

private theorem spectator_nat (e : A ≅ₒ B) (f : W ⟶ₒ X) :
    ((Iso.refl X).tens e).hom ∘ₒ f ⊗ₕ A.id =
      f ⊗ₕ B.id ∘ₒ ((Iso.refl W).tens e).hom := by
  change X.id ⊗ₕ e.hom ∘ₒ _ = _ ∘ₒ W.id ⊗ₕ e.hom
  rw [← Hom.tens_comp, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id, Hom.comp_id, Hom.id_comp]

theorem spectator (h : Attains (f ⊗ₕ A.id) (g ⊗ₕ A.id) r) (e : A ≅ₒ B) :
    Attains (f ⊗ₕ B.id) (g ⊗ₕ B.id) r :=
  h.iso _ _ _ _ (spectator_nat e _) (spectator_nat e _)

theorem tensRight [C.TensorVol]
    (h : Attains f g r) (B : C.Obj) :
    Attains (f ⊗ₕ B.id) (g ⊗ₕ B.id) (r * B.vol) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t ⊗ₕ B.id, by rw [← Hom.tens_comp, ← Hom.tens_comp, Hom.id_comp,
    Hom.id_comp, Hom.rk_tens, Hom.rk_id]⟩

end Attains
end OAI.NumberTheory.BSD.MRP.Catalyst
