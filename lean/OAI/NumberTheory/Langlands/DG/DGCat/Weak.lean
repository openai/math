module

public import OAI.NumberTheory.Langlands.DG.DGCat.Axioms

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat

open CategoryTheory Limits
open scoped ZeroObject

attribute [local instance] shiftF_equivalence

variable {C : DGCat}
variable [Stable C] {X Y T X' Y' T' : C.Obj}
  {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X}
  {f' : X' ⟶ Y'} {g' : Y' ⟶ T'} {h' : T' ⟶ C.S.obj X'}

theorem Tri.ker (t : C.Tri f g) (x : X' ⟶ Y) (w : x ≫ g = 0) :
    ∃ y, y ≫ f = x := by
  obtain ⟨_,t⟩ := t.full
  obtain ⟨_,_,δ,t'⟩ := exists_fullTri (0 : X' ⟶ 0)
  have := t'.rotate'.tri.iso₂ (isZero_zero _)
  obtain ⟨a,_,p⟩ := t'.complete' t.rotate' x 0 (by simp [w])
  refine ⟨C.S.preimage (- (inv δ ≫ a)), C.S.map_injective ?_⟩
  rw [C.S.map_comp,C.S.map_preimage,← cancel_epi δ,p,
    Preadditive.neg_comp,Preadditive.comp_neg,Category.assoc,IsIso.hom_inv_id_assoc,
    Preadditive.comp_neg]

/--
A comparison to a purported triangle from a triangle sharing its first
map. Three such weak comparisons (on an orbit of rotations) suffice.
-/
def WeakTri (f : X ⟶ Y) (g : Y ⟶ T) (h : T ⟶ C.S.obj X) : Prop :=
  ∃ (U : C.Obj) (i : Y ⟶ U) (δ : U ⟶ C.S.obj X) (u : U ⟶ T),
    C.FullTri f i δ ∧ i ≫ u = g ∧ u ≫ h = δ

namespace WeakTri

theorem comp_zero (w : WeakTri f g h) : f ≫ g = 0 := by
  obtain ⟨_,_,_,_,t,rfl,_⟩ := w
  rw [← Category.assoc,t.tri.comp_zero,zero_comp]

theorem ker (w : WeakTri g h (- C.S.map f))
    (x : X' ⟶ Y) (p : x ≫ g = 0) : ∃ y, y ≫ f = x := by
  obtain ⟨_,_,δ,u,t,_,r⟩ := w
  obtain ⟨a,e⟩ := t.rotate'.rotate'.tri.ker (C.S.map x)
    (by rw [Preadditive.comp_neg, ← C.S.map_comp,p]; simp)
  refine ⟨C.S.preimage (- (a ≫ u)), C.S.map_injective ?_⟩
  rw [C.S.map_comp,C.S.map_preimage,Preadditive.neg_comp,Category.assoc,← e,
    ← r,Preadditive.comp_neg,Preadditive.comp_neg]

theorem full (w : WeakTri f g h)
    (w₁ : WeakTri g h (- C.S.map f))
    (w₂ : WeakTri h (- C.S.map f) (- C.S.map g)) :
    C.FullTri f g h := by
  obtain ⟨U,i,δ,u,t,l,r⟩ := w
  obtain ⟨a,e⟩ := t.rotate'.rotate'.tri.ker h w₂.comp_zero
  obtain ⟨b,p⟩ := w₂.ker (𝟙 T - a ≫ u) (by
    rw [Preadditive.sub_comp,Category.id_comp,Category.assoc,r,e,sub_self])
  let v := a + b ≫ i
  have vu : v ≫ u = 𝟙 T := by
    rw [Preadditive.add_comp,Category.assoc,l,p,add_sub_cancel]
  obtain ⟨c,q⟩ := t.rotate'.tri.ker (𝟙 U - u ≫ v) (by
    rw [← r, Preadditive.sub_comp,Category.id_comp,Category.assoc,
      ← Category.assoc v,vu,Category.id_comp,sub_self])
  obtain ⟨d,q'⟩ := w₁.ker c (by
    rw [← l,← Category.assoc,q,Preadditive.sub_comp,Category.assoc,vu,
      Category.comp_id,Category.id_comp,sub_self])
  have uv : u ≫ v = 𝟙 U := Eq.symm (sub_eq_zero.mp (by
    rw [← q,← q',Category.assoc,t.tri.comp_zero]
    simp))
  let iso : U ≅ T := ⟨u,v,uv,vu⟩
  exact t.of_iso' (.refl _) (.refl _) iso (by simp) (by simpa using l) (by simpa using r.symm)

theorem via_iso (w : WeakTri f g h) {f' : X ⟶ Y'} {h' : T' ⟶ C.S.obj X}
    (b : Y ≅ Y') (c : T ≅ T') (w₁ : f ≫ b.hom = f')
    (w₂ : g ≫ c.hom = b.hom ≫ g') (w₃ : c.hom ≫ h' = h) : WeakTri f' g' h' := by
  obtain ⟨U,i,δ,u,t,rfl,r⟩ := w
  refine ⟨U,b.inv ≫ i,δ,u ≫ c.hom,
    t.of_iso' (.refl _) b (.refl _) (by simpa using w₁) (by simp) (by simp),
    ?_, by rw [Category.assoc,w₃,r]⟩
  rw [Category.assoc,← Category.assoc i,w₂,b.inv_hom_id_assoc]

theorem full_map {D : DGCat} [Stable D] (F : C.Obj ⥤ D.Obj) [F.Additive]
    (cmp : ∀ X, F.obj (C.S.obj X) ≅ D.S.obj (F.obj X))
    (nat : ∀ {X Y} (f : X ⟶ Y),
      F.map (C.S.map f) ≫ (cmp Y).hom = (cmp X).hom ≫ D.S.map (F.map f))
    (w : ∀ {X Y T} {f : X ⟶ Y} {g : Y ⟶ T} {h : T ⟶ C.S.obj X},
      C.FullTri f g h → WeakTri (F.map f) (F.map g) (F.map h ≫ (cmp X).hom))
    (t : C.FullTri f g h) :
    D.FullTri (F.map f) (F.map g) (F.map h ≫ (cmp X).hom) :=
  (w t).full
    ((w t.rotate').via_iso (.refl _) (cmp X) (Category.comp_id _) (by simp) (by simp [nat]))
    ((w t.rotate'.rotate').via_iso (cmp X) (cmp Y) rfl (by simp [nat]) (by simp [nat]))

end WeakTri
end DGCat
end OAI.NumberTheory.Langlands.DG
