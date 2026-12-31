module

public import OAI.NumberTheory.Langlands.DG.Left.Generator
public import OAI.NumberTheory.Langlands.DG.Strict.Ext
public import OAI.NumberTheory.Langlands.DG.Vec.ExtFF
public import OAI.NumberTheory.Langlands.DG.ExtEnh

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Left

open _root_.CategoryTheory Limits Vec Arity

variable {K : Shape}

namespace Represents

open DGCat

variable {i : K.Obj} {Y : Diag K vec} {x : (Y.ob i).H 0}

theorem desc (r : Represents i Y x) {Z : Diag K vec} (z : (Z.ob i).H 0) :
    ∃ f : Y ⟶ Z, H 0 (atV f i) x = z :=
  (r Z).2 z

theorem ext (r : Represents i Y x) {Z : Diag K vec} {f g : Y ⟶ Z}
    (e : H 0 (atV f i) x = H 0 (atV g i) x) : f = g :=
  (r Z).1 e

theorem graded (r : Represents i Y x) (Z : Diag K vec) (m) :
    Function.Bijective (fun f : (K ⤇ vec).Ext Y Z m =>
      appH (f.atE i) (add_zero m) x) := by
  obtain ⟨u,rfl,h⟩ := r.arrow
  have b := (probeExt (add_zero m) (Z.ob i)).comp (h.extMap Z m)
  convert b using 1
  funext f
  exact (appH_pre (f.atE i) u (add_zero m) (unit 0)).symm

theorem iso (r : Represents i Y x) {Z : Diag K vec} (e : Y ≅ Z) :
    Represents i Z (H 0 (atV e.hom i) x) := by
  intro W
  have h := (r W).comp (e.homFromEquiv (Z := W)).symm.bijective
  convert h using 1
  funext f
  change _ = H 0 (atV (e.hom ≫ f) i) x
  rw [atV_comp,H_comp]
  rfl

private theorem iso_of {C : Type*} [Category C] {A B : C} {f : A ⟶ B} {g : B ⟶ A}
    (e : f ≫ g = 𝟙 A) (h : IsIso (g ≫ f)) : IsIso f := by
  refine ⟨g,e,?_⟩
  rw [← cancel_mono (g ≫ f), Category.id_comp, Category.assoc,
    ← Category.assoc f, e, Category.id_comp]

theorem of_weak
    (w : ∀ Z : Diag K vec, ∀ z : (Z.ob i).H 0, ∃ f : Y ⟶ Z, H 0 (atV f i) x = z)
    (r : ∀ f : Y ⟶ Y, H 0 (atV f i) x = x → IsIso f) :
    Represents i Y x := by
  obtain ⟨Z,z,h⟩ := reps i
  obtain ⟨f,hf⟩ := h.desc (Z := Y) x
  obtain ⟨g,hg⟩ := w Z z
  have e : f ≫ g = 𝟙 Z := h.ext (by
    rw [atV_comp,atV_id,H_comp,LinearMap.comp_apply,hf,hg,H_id]; rfl)
  have : IsIso (g ≫ f) := r _ (by rw [atV_comp,H_comp,LinearMap.comp_apply,hg,hf])
  have : IsIso f := iso_of e this
  rw [← hf]
  exact h.iso (asIso f)

end Represents

end Left
end OAI.NumberTheory.Langlands.DG
