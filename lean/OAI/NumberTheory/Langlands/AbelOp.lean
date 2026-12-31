module

public import OAI.NumberTheory.Langlands.AcOp
public import OAI.NumberTheory.Langlands.AbelConcrete
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Algebra.Module.CharacterModule

/-!
# Opposite abelian category

To get a faithful exact model on the opposite, dualize into the injective cogenerator ℚ/ℤ.
We leave this choice opaque; the useful duality properties do not depend on it.
WARNING: `C.op.op` is definitionally `C`, but the Abel structure obtained by applying
this instance twice is **not** definitionally the original one.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]

namespace CharOp

variable {X Y Z : C}

abbrev DualEl (X : C) := El X →+ AddCircle (1 : ℚ)

def dual (f : Mor X Y) : DualEl Y →+ DualEl X where
  toFun c := c.comp f.addHom
  map_add' _ _ := rfl
  map_zero' := rfl

@[simp] theorem dual_apply (f : Mor X Y) (c : DualEl Y) (x : El X) :
    dual f c x = c (f x) := rfl

def model : ModelA C.op where
  El U := DualEl U.unop
  act f := dual f.unop
  act_aid {U} c := AddMonoidHom.ext fun x => by simp
  act_seq _ _ _ := AddMonoidHom.ext fun x => by simp
  act_add _ _ _ := AddMonoidHom.ext fun x => by simp

theorem dual_surj (f : Mor X Y) : Function.Surjective (dual f) ↔ f.Monic :=
  CharacterModule.dual_surjective_iff_injective (f := f.addHom.toIntLinearMap)

theorem dual_inj (f : Mor X Y) : Function.Injective (dual f) ↔ f.Epic :=
  CharacterModule.dual_injective_iff_surjective (f := f.addHom.toIntLinearMap)

theorem descend {g : Mor Y Z} (h : g.Epic) (c : DualEl Y)
    (hc : ∀ y, g y = 0 → c y = 0) :
    ∃ b : DualEl Z, ∀ y, b (g y) = c y := by
  have hv : g.addHom.ker ≤ c.ker := fun {y} => hc y
  obtain ⟨s, hs⟩ := (h : Function.Surjective g.addHom).hasRightInverse
  exact ⟨_, g.addHom.liftOfRightInverse_comp_apply s hs ⟨c, hv⟩⟩

theorem dual_exact {f : Mor X Y} {g : Mor Y Z} (h : ExactA f g) (c : DualEl Y) :
    dual f c = 0 ↔ ∃ b : DualEl Z, dual g b = c := by
  constructor
  · intro hc
    have hc' (y) (hy : g.factor y = 0) : c y = 0 := by
      obtain ⟨x, rfl⟩ := (h y).mp (by rw [← g.factor_incl_apply, hy, Mor.map_zero])
      exact DFunLike.congr_fun hc x
    obtain ⟨d, hd⟩ := descend g.factor_epic c hc'
    obtain ⟨b, rfl⟩ := (dual_surj _).mpr g.range.incl_monic d
    exact ⟨b, AddMonoidHom.ext fun y => by simpa using hd y⟩
  · rintro ⟨b, rfl⟩
    exact AddMonoidHom.ext fun x => by simp [h.apply_eq_zero]

theorem faithful {f g : Mor X Y} (h : ∀ c, dual f c = dual g c) : f = g := by
  apply Mor.ext
  intro x
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro c
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun (h c) x

theorem good : (model (C := C)).Good where
  faithful f g := faithful (f := f.unop) (g := g.unop)
  hasKer f := by
    obtain ⟨Q, p, hp, he⟩ := f.unop.exists_coker
    exact ⟨Q.op, p.op, (dual_inj p).mpr hp, dual_exact he⟩
  hasCoker f := by
    obtain ⟨K, i, hi, he⟩ := f.unop.exists_ker
    exact ⟨K.op, i.op, (dual_surj i).mpr hi, dual_exact he⟩
  reflects f hf := by
    have h₁ := (dual_inj f.unop).mp hf.1
    have h₂ := (dual_surj f.unop).mp hf.2
    obtain ⟨g, hg₁, hg₂⟩ := h₂.isIso h₁
    exact ⟨g.op, hg₂, hg₁⟩

end CharOp

public opaque Abel.op : Abel C.op :=
  ⟨CharOp.model, CharOp.good⟩

attribute [instance] Abel.op

end OAI.NumberTheory.Langlands
