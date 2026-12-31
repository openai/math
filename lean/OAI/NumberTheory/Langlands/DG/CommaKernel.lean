module

public import OAI.NumberTheory.Langlands.DG.IsComma.CommaAPI
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.IsLax
import OAI.NumberTheory.Langlands.TriCat.TriBiprod

/-!
# Vanishing criterion for the kernel on H⁰
-/

public section

namespace OAI.NumberTheory.Langlands.DG.IsLax

open CategoryTheory Preadditive Limits

variable {C : TriCat} {D : TriCat} {E : TriCat} {T : TriCat} {F : C ⥤ E} {G : D ⥤ E}
    {p : T ⥤ C} {q : T ⥤ D}
    {arr : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X)}
    (h : IsLax F G p q arr) {X Y : T.Obj}
include h

/-- If the difference map from vertex H⁻¹ to edge H⁻¹ is onto,
the kernel vanishes. -/
lemma kernel_zero (eF : TriCat.Exact F) (eG : TriCat.Exact G)
    (ep : TriCat.Exact p) (eq : TriCat.Exact q) {B : T.Obj} (r : T.susp B Y)
    (surj : ∀ z : F.obj (p.obj X) ⟶ G.obj (q.obj B),
      ∃ a b, F.map a ≫ arr B - arr X ≫ G.map b = z)
    (f : X ⟶ Y) (fp : p.map f = 0) (fq : q.map f = 0) : f = 0 := by
  have := eF.additive
  have := eG.additive
  obtain ⟨W, t, u⟩ := T.fiber f
  obtain ⟨i, v⟩ := u.rot' r
  obtain ⟨a, wa⟩ := (ep u).lift (k := 𝟙 _) (by rw [fp, comp_zero])
  obtain ⟨b, wb⟩ := (eq u).lift (k := 𝟙 _) (by rw [fq, comp_zero])
  obtain ⟨z, wz⟩ := (eG (eq v)).lift (k := F.map a ≫ arr W - arr X ≫ G.map b) (by
    rw [sub_comp, sub_eq_zero, Category.assoc, Category.assoc,
      ← G.map_comp, wb, h.natural, ← Category.assoc, ← F.map_comp, wa]
    erw [F.map_id, G.map_id, Category.id_comp, Category.comp_id])
  obtain ⟨x, y, rfl⟩ := surj z
  rw [sub_comp, Category.assoc, Category.assoc, h.natural,
    ← Category.assoc, ← F.map_comp, ← G.map_comp] at wz
  obtain ⟨l, p₁, p₂⟩ := h.full (a - x ≫ p.map i) (b - y ≫ q.map i) (by
    rw [Functor.map_sub, Functor.map_sub, sub_comp, comp_sub]
    exact (sub_eq_sub_iff_sub_eq_sub.mp wz.symm).symm)
  have := h.iso (l ≫ t)
    (by rw [Functor.map_comp, p₁, sub_comp, Category.assoc, wa, (ep v).comp,
          comp_zero, sub_zero]; infer_instance)
    (by rw [Functor.map_comp, p₂, sub_comp, Category.assoc, wb, (eq v).comp,
          comp_zero, sub_zero]; infer_instance)
  rw [← cancel_epi (l ≫ t), Category.assoc, u.comp, comp_zero, comp_zero]

end OAI.NumberTheory.Langlands.DG.IsLax

namespace OAI.NumberTheory.Langlands.DG.IsComma

open CategoryTheory Preadditive Limits

variable {C : DGCat} {D : DGCat} {E : DGCat} {T : DGCat} {F : Strict C E} {G : Strict D E}
    {p : Strict T C} {q : Strict T D}
    {arr : ∀ X, F.obj (p.obj X) ⟶ G.obj (q.obj X)}
    (h : IsComma F G p q arr) {X Y : T.Obj}
include h

lemma isLax : IsLax F.h G.h p.h q.h arr :=
  ⟨h.natural, h.essSurj, h.full, h.iso⟩

variable [Stable C] [Stable D] [Stable E] [Stable T]

/-- If the difference map from vertex H⁻¹ to edge H⁻¹ is onto,
the kernel vanishes. -/
lemma kernel_zero {B : T.Obj} (r : T.triCat.susp B Y)
    (surj : ∀ z : F.obj (p.obj X) ⟶ G.obj (q.obj B),
      ∃ a b, F.h.map a ≫ arr B - arr X ≫ G.h.map b = z)
    (f : X ⟶ Y) (fp : p.h.map f = 0) (fq : q.h.map f = 0) : f = 0 := by
  exact h.isLax.kernel_zero F.exact G.exact p.exact q.exact r surj f fp fq

end OAI.NumberTheory.Langlands.DG.IsComma
