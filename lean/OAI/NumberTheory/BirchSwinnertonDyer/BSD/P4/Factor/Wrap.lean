module
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Pullbacks.RKE
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalBase


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P4.Factor
open SharedCat P2
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C E : Type*} [Category* C] [Abelian C] [Category* E] [Abelian E]

def Wrap (A B D K : C) : Prop :=
  ∃ f : A ⟶ B, ∃ g : B ⟶ D, ∃ k : D ⟶ K, IsSES (f ≫ g) k

namespace Wrap
section
variable {A B D K A' B' D' K' : C}

lemma of_ses {f : A ⟶ D} {k : D ⟶ K} (h : IsSES f k) : Wrap A D D K :=
  ⟨f, 𝟙 _, k, by rwa [Category.comp_id]⟩

lemma of_iso (h : Wrap A B D K) (a : A ≅ A') (b : B ≅ B') (d : D ≅ D') (k : K ≅ K') :
    Wrap A' B' D' K' := by
  obtain ⟨f,g,u,w⟩ := h
  exact ⟨a.inv ≫ f ≫ b.hom, b.inv ≫ g ≫ d.hom, d.inv ≫ u ≫ k.hom,
    w.of_iso a d k (by simp) (by simp)⟩

lemma map (h : Wrap A B D K) (F : C ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    Wrap (F.obj A) (F.obj B) (F.obj D) (F.obj K) := by
  obtain ⟨f,g,u,w⟩ := h
  exact ⟨F.map f, F.map g, F.map u, by rw [← F.map_comp]; exact w.map F⟩

end

/-! ## Amplitude transfer -/

section
variable {A B D K A' B' D' : CochainComplex C ℤ}
variable (h : Wrap A B D K) (k : Wrap A' B' D' K)
include h
open _root_.HomologicalComplex HomologicalComplex

lemma left {i j : ℤ} (hij : i + 1 = j) (hk : IsZero (K.homology i))
    (hb : IsZero (B.homology j)) : IsZero (A.homology j) := by
  obtain ⟨f,g,u,w⟩ := h
  refine (w.exact₁' i j hij).isZero_iff.mpr ⟨hk.eq_of_src .., ?_⟩
  rw [homologyMap_comp, hb.eq_of_src (homologyMap g j) 0, comp_zero]

lemma mid {i : ℤ} (hb : IsZero (B.homology i)) (hk : IsZero (K.homology i)) :
    IsZero (D.homology i) := by
  obtain ⟨f,g,u,w⟩ := h
  refine (w.exact₂ i).isZero_iff.mpr ⟨?_,hk.eq_of_tgt ..⟩
  rw [homologyMap_comp, hb.eq_of_src (homologyMap g i) 0, comp_zero]

lemma right {i j : ℤ} (hij : i + 1 = j) (hd : IsZero (D.homology i))
    (ha : IsZero (A.homology j)) : IsZero (K.homology i) := by
  obtain ⟨_,_,_,w⟩ := h
  exact (w.exact₃' i j hij).isZero hd ha

lemma acyclic (hb : B.Acyclic) (hk : K.Acyclic) : A.Acyclic := by
  intro j
  rw [exactAt_iff_isZero_homology]
  apply h.left (sub_add_cancel j 1)
  · rw [← exactAt_iff_isZero_homology]; exact hk _
  · rw [← exactAt_iff_isZero_homology]; exact hb _

include k

lemma ge {n : ℤ} (hb : B.IsGE n) (ha : A'.IsGE n) (hd : D'.IsGE n) : A.IsGE n := by
  rw [CochainComplex.isGE_iff]
  intro j hj
  rw [exactAt_iff_isZero_homology]
  exact h.left (sub_add_cancel j 1)
    (k.right (sub_add_cancel j 1)
      (D'.isZero_of_isGE n _ (by omega)) (A'.isZero_of_isGE n _ hj))
    (B.isZero_of_isGE n _ hj)

lemma le {n : ℤ} (hb : B.IsLE n) (ha : A'.IsLE n) (hd : D'.IsLE n) : D.IsLE n := by
  rw [CochainComplex.isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  exact h.mid (B.isZero_of_isLE n _ hi)
    (k.right rfl (D'.isZero_of_isLE n _ hi) (A'.isZero_of_isLE n _ (by omega)))

end

section
variable {I T : Type*} [Finite I] [LinearOrder I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {A B D K : Sh I T C}

omit [IsOrderedAddMonoid T] [AddCommGroup T] in
lemma rΓ (h : Wrap A B D K) : Wrap (RΓ A) (RΓ B) (RΓ D) (RΓ K) := by
  obtain ⟨f,g,r,h⟩ := h
  refine ⟨RΓmap f,RΓmap g,RΓmap r,?_⟩
  simpa only [RΓmap,Functor.map_comp] using! h.mapRΓ

omit [IsOrderedAddMonoid T] [AddCommGroup T] in
lemma point (h : Wrap A B D K) (t : T) :
    Wrap ((RΓ A).obj t) ((RΓ B).obj t) ((RΓ D).obj t) ((RΓ K).obj t) :=
  h.rΓ.map ((evaluation _ _).obj t)

lemma kslot (h : Wrap A B D K) (ps : List (Cut T)) (t : T) :
    Wrap ((KSlot (RΓ A) ps).obj t) ((KSlot (RΓ B) ps).obj t)
      ((KSlot (RΓ D) ps).obj t) ((KSlot (RΓ K) ps).obj t) :=
  (h.rΓ.map (slot ps)).map ((evaluation _ _).obj t)

end

/-! ## Testing squares -/

section
variable {J : Type*} [Preorder J] {A B D K : J ⥤ C}
local notation "β" => Finset Bool

open CategoryTheory.Functor

private lemma corners (u : β) : u = ∅ ∨ u = {false} ∨ u = {true} ∨ u = Finset.univ := by
  revert u; decide

private lemma cubical (h : Wrap A B D K) (v : β ⥤ J)
    (hb : P2.Square.Pull (v ⋙ B) ∧ P2.Square.Push (v ⋙ B))
    (hk : P2.Square.Pull (v ⋙ K) ∧ P2.Square.Push (v ⋙ K)) :
    P2.Square.Pull (v ⋙ A) ∧ P2.Square.Push (v ⋙ A) :=
  (P2.Square.acyclic_iff _).mp
    (((h.map ((whiskeringLeft _ _ _).obj v)).map (cube Bool).cochainFunctor).acyclic
      ((P2.Square.acyclic_iff _).mpr hb)
      ((P2.Square.acyclic_iff _).mpr hk))

lemma bicartesian (h : Wrap A B D K) {a b c d : J}
    (t : a ⟶ b) (l : a ⟶ c) (r : b ⟶ d) (m : c ⟶ d)
    (hb : IsPullback (B.map t) (B.map l) (B.map r) (B.map m) ∧
      IsPushout (B.map t) (B.map l) (B.map r) (B.map m))
    (hk : IsPullback (K.map t) (K.map l) (K.map r) (K.map m) ∧
      IsPushout (K.map t) (K.map l) (K.map r) (K.map m)) :
    IsPullback (A.map t) (A.map l) (A.map r) (A.map m) ∧
      IsPushout (A.map t) (A.map l) (A.map r) (A.map m) := by
  -- as in the [square criterion](../../P2/Square/Square.lean)
  let v : β ⥤ J := Monotone.functor (f := fun u =>
    if u = ∅ then a else if u = {false} then b else if u = {true} then c else d) (by
      intro i j h
      rcases corners i with rfl|rfl|rfl|rfl <;> rcases corners j with rfl|rfl|rfl|rfl
        <;> first | exact t.le | exact l.le | exact r.le | exact m.le | exact (t ≫ r).le |
          exact le_rfl | contradiction)
  exact h.cubical v hb hk

end

/-! ## High sections -/

variable {I : Type*} {W : Type} {T : Type*} [Finite I]
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {p : T → Prop} {A B D K : Subtype p ⥤ C}

omit [Finite I] [IsOrderedAddMonoid T] in
lemma squares (h : Wrap A B D K) (hb : r.Squares B) (hk : r.Squares K) : r.Squares A := by
  intro i x y a b c d hab hac hbd f g u v
  exact h.bicartesian f g u v
    (hb i x y hab hac hbd f g u v) (hk i x y hab hac hbd f g u v)

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable (hp : ∀ᶠ d in r.high, p d)

include hp

private lemma lift {X Y : Sh I T C} (hx : r.IsSheaf X) (hy : r.IsSheaf Y)
    (f : includePred p ⋙ Γ X ⟶ includePred p ⋙ Γ Y) :
    ∃ F : X ⟶ Y, ∀ d : Subtype p, (Γmap F).app d.val = f.app d := by
  let a := hy.toIsWeak.pullbacks
  exact ⟨hx.lift hy (a.desc hp f), fun d => by
    rw [hx.Γmap_lift, a.desc_app hp f d.property]⟩

variable {X Y Z S : Sh I T C} (hx : r.IsSheaf X) (hy : r.IsSheaf Y)
variable (hz : r.IsSheaf Z) (hs : r.IsSheaf S)
include hx hy hz hs

lemma of_Γ
    (h : Wrap (includePred p ⋙ Γ X) (includePred p ⋙ Γ Y)
      (includePred p ⋙ Γ Z) (includePred p ⋙ Γ S)) :
    Wrap X Y Z S := by
  obtain ⟨f,g,k,w⟩ := h
  obtain ⟨F,e⟩ := lift hp hx hy f
  obtain ⟨G,b⟩ := lift hp hy hz g
  obtain ⟨L,c⟩ := lift hp hz hs k
  refine ⟨F,G,L,hx.ses_of_high hz hs (hp.mono ?_)⟩
  rintro d hd
  rw [Γmap_comp,NatTrans.comp_app]
  -- rewrite at bundled high index
  exact (e ⟨d,hd⟩).symm ▸ (b ⟨d,hd⟩).symm ▸ (c ⟨d,hd⟩).symm ▸ w.app _

lemma outputs [LinearOrder I] (h : Wrap A B D K)
    (ha : Outputs A (RΓ X)) (hb : Outputs B (RΓ Y))
    (hd : Outputs D (RΓ Z)) (hk : Outputs K (RΓ S)) : Wrap X Y Z S :=
  (h.of_iso ha.Γiso.symm hb.Γiso.symm hd.Γiso.symm hk.Γiso.symm).of_Γ hp hx hy hz hs

end Wrap
end BSD.P4.Factor

end OAI.NumberTheory.BirchSwinnertonDyer
