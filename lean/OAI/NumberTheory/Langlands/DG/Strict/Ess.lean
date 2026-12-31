module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import OAI.NumberTheory.Langlands.DG.MoritaTensor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Strict

open CategoryTheory Limits

variable {C D : DGCat} {F : Strict C D}

private theorem isi {A : Type*} [Category A] {a b : A} (f : a ⟶ b) (g : b ⟶ a)
    (e : f ≫ g = 𝟙 _) (h : IsIso g) : IsIso f := by
  have eq : f = inv g := by rw [← cancel_mono g,e,IsIso.inv_hom_id]
  rw [eq]
  infer_instance

theorem equiv_of_coreflect [Stable C] [Stable D] (h : ∀ X, F.HasCoreflection X)
    (unit : ∀ {X Y} {u : F.obj Y ⟶ X}, F.Coreflects u → IsIso u)
    (conserv : ∀ Y, IsZero (F.obj Y) → IsZero Y) : F.QEquiv := by
  have ess : F.h.EssSurj :=
    ⟨fun X => by
      obtain ⟨Y,u,r⟩ := h X
      have := unit r
      exact ⟨Y,⟨asIso u⟩⟩⟩
  have test Y : F.Coreflects (𝟙 (F.obj Y)) := by
    obtain ⟨Z,u,r⟩ := h (F.obj Y)
    obtain ⟨f,e⟩ := r.lift (𝟙 (F.obj Y))
    obtain ⟨W,g,t⟩ := C.triCat.cone f
    have : IsIso f := t.iso₁_iff.mpr (conserv W
      ((F.exact t).iso₁_iff.mp (isi _ u e (unit r))))
    rw [← e]
    exact r.transport (asIso f)
  have b (X Y) : Function.Bijective (fun f : X ⟶ Y => F.h.map f) := by
    have e : (fun f : X ⟶ Y => F.h.map f) = (fun f => F.h.map f ≫ 𝟙 _) :=
      funext fun _ => (Category.comp_id _).symm
    rw [e]
    exact test Y X
  exact qEquiv_iff.mpr {
    full := ⟨fun _ => (b _ _).surjective _⟩
    faithful := ⟨fun e => (b _ _).injective e⟩
    essSurj := ess }

theorem QFF.cancel_inner {E : DGCat} {G : Strict D E} (g : G.QFF) (h : (G.comp F).QFF) :
    F.QFF := by
  intro X Y n
  have b := h X Y n
  change Function.Bijective (((G.map).comp (F.map (X := X) (Y := Y))).homology n) at b
  rw [Chain.comp_homology] at b
  exact ((g (F.obj X) (F.obj Y) n).of_comp_iff' _).mp b

private theorem img_equiv {B E : DGCat}
    {G : Strict B E} (g : G.QEquiv) (Y : E.Obj) :
    ∃ X, Nonempty (G.obj X ≅ Y) := by
  have := g.2
  exact ⟨_, ⟨G.h.objObjPreimageIso Y⟩⟩

private theorem img_qff {B : DGCat} {J : Strict D B} (j : J.QFF) (X : C.Obj) (Y : D.Obj)
    (e : (J.comp F).obj X ≅ J.obj Y) : Nonempty (F.obj X ≅ Y) := by
  have := j.full; have := j.faithful
  exact ⟨J.h.preimageIso e⟩

/-- Descend equivalence to full subcategories. -/
theorem QEquiv.descend {B E : DGCat}
    {I : Strict C B} {J : Strict D E} {G : Strict B E} (g : G.QEquiv)
    (i : I.QFF) (j : J.QFF) (e : J.comp F = G.comp I)
    (land : ∀ X, J.h.essImage (G.obj X) → I.h.essImage X) : F.QEquiv := by
  refine ⟨j.cancel_inner (by rw [e]; exact g.1.comp i), ⟨fun Y => ?_⟩⟩
  obtain ⟨Z,⟨u⟩⟩ := img_equiv g (J.obj Y)
  obtain ⟨X,⟨v⟩⟩ := land Z ⟨Y,⟨u.symm⟩⟩
  refine ⟨X,img_qff j X Y ?_⟩
  rw [e]
  exact G.h.mapIso v ≪≫ u

end Strict
end OAI.NumberTheory.Langlands.DG
