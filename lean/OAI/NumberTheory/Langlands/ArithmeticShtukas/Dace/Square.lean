module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Patch

/-!
# Aligning row visas
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications.Cache _root_.CategoryTheory


variable {M C D : Type} [SmallCategory C] [SmallCategory D]
variable {r s r' s' : Row M C}

theorem square {x : r.src ⟶ r'.src} {y : s.src ⟶ s'.src} {f : r.src ⟶ s.src}
    {g : r'.src ⟶ s'.src} (h : r.Visa r' x) (k : s.Visa s' y)
    (a : r.Visa s f) (e : f ≫ y = x ≫ g) :
    r'.Visa s' g := by
  have := h.isIso
  have b := (h.inv _ (IsIso.hom_inv_id _)).comp (a.comp k)
  rwa [e, IsIso.inv_hom_id_assoc] at b

theorem outer {x : r.src ⟶ r'.src} {y : s.src ⟶ s'.src} {f : r.src ⟶ s.src}
    {g : r'.src ⟶ s'.src} (h : r.Visa r' x) (k : s.Visa s' y)
    (a : r'.Visa s' g) (e : f ≫ y = x ≫ g) :
    r.Visa s f := by
  have := k.isIso
  have b := (h.comp a).comp (k.inv _ (IsIso.hom_inv_id _))
  rwa [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at b

variable {F G : C ⥤ D}

theorem moveVisa (r : Row M C) (i : F ≅ G) :
    (r.map F).Visa (r.map G) (i.hom.app r.src) :=
  ⟨r.moveIso i, rfl⟩

theorem carryVisa {f : r.src ⟶ s.src}
    (h : (r.map F).Visa (s.map F) (F.map f)) (i : F ≅ G) :
    (r.map G).Visa (s.map G) (G.map f) :=
  square (moveVisa _ i) (moveVisa _ i) h (i.hom.naturality _)

theorem categorize {E : Type} [SmallCategory E] {J : C ⥤ E} {K : E ⥤ D}
    {x : Row M C} {y : Row M E} {m n : Row M D}
    {f : J.obj x.src ⟶ y.src} (i : F ≅ J ⋙ K)
    (u : F.obj x.src ≅ m.src) (v : K.obj y.src ≅ n.src)
    (h : (x.map F).Visa m u.hom) (k : (y.map K).Visa n v.hom)
    (a : m.Visa n (u.inv ≫ i.hom.app _ ≫ K.map f ≫ v.hom)) :
    ((x.map J).map K).Visa (y.map K) (K.map f) := by
  apply outer ((moveVisa x i.symm).comp h) k a
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact (i.app _).inv_hom_id_assoc _ |>.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
