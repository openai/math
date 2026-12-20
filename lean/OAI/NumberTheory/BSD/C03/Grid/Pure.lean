module
public import OAI.NumberTheory.BSD.C03.Tensor
public import OAI.NumberTheory.BSD.Cat.Grid.RectStage

@[expose] public section
noncomputable section

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage Obj Function

variable {A : AC} [A.Tensor] {X X' Y Y' Z : A.C.Obj}

namespace OAI.NumberTheory.BSD.AC

theorem flatCover (A : AC) [A.Tensor] (X : A.C.Obj) : X.FlatCover :=
  let ⟨Y,h,f,hf⟩ := A.exists_cover X
  ⟨Y,f,Tensor.flat h,hf⟩

abbrev Bundle.rect (B D : A.Bundle) : Rect B.Cut D.Cut (B ⊗ᵦ D).Cut :=
  B.fiber.rect D.fiber

end OAI.NumberTheory.BSD.AC

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

theorem Short.tens_id_of_tf {i : X ⟶ₒ X'} {p : X' ⟶ₒ Z}
    (h : i.Short p) (hZ : TF Z) (Y : A.C.Obj) :
    (i ⊗ₕ Y.id).Short (p ⊗ₕ Y.id) :=
  h.tens_id_of_flat (AC.Tensor.flat hZ) (A.flatCover Y)

theorem Short.id_tens_of_tf {i : X ⟶ₒ X'} {p : X' ⟶ₒ Z}
    (h : i.Short p) (hZ : TF Z) (Y : A.C.Obj) :
    (Y.id ⊗ₕ i).Short (Y.id ⊗ₕ p) :=
  h.id_tens_of_flat (AC.Tensor.flat hZ) (A.flatCover Y)

theorem tens_id_injective_of_tf {f : X ⟶ₒ X'} (hi : Injective f)
    (hf : TF f.range.quot) (Y : A.C.Obj) :
    Injective (f ⊗ₕ Y.id) :=
  tens_id_injective_of_flatCover hi (AC.Tensor.flat hf) (A.flatCover Y)

theorem id_tens_injective_of_tf {f : X ⟶ₒ X'} (hi : Injective f)
    (hf : TF f.range.quot) (Y : A.C.Obj) :
    Injective (Y.id ⊗ₕ f) :=
  id_tens_injective_of_flatCover hi (AC.Tensor.flat hf) (A.flatCover Y)

theorem tens_injective_of_tf_quot {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hi : Injective f) (hj : Injective g) (hf : TF f.range.quot) (hg : TF g.range.quot) :
    Injective (f ⊗ₕ g) := by
  rw [tens_fg]
  exact (id_tens_injective_of_tf hj hg X').comp (tens_id_injective_of_tf hi hf Y)

/-- Arbitrary arrows into bundles. -/
theorem ker_tens_of_tf (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') (hX : TF X') (hY : TF Y') :
    (f ⊗ₕ g).ker = f.ker.cross g.ker :=
  ker_tens_of_flat f g (AC.Tensor.flat hX) (AC.Tensor.flat (hY.sub _))

theorem tens_injective_into_tf {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}
    (hi : Injective f) (hj : Injective g) (hX : TF X') (hY : TF Y') :
    Injective (f ⊗ₕ g) := by
  rw [← ker_eq_bot, ker_tens_of_tf _ _ hX hY, ker_eq_bot.mpr hi, ker_eq_bot.mpr hj]
  simp

theorem comap_cross_of_tf (f : X ⟶ₒ X') (g : Y ⟶ₒ Y')
    {U : X'.Cut} {V : Y'.Cut} (hU : TF U.quot) (hV : TF V.quot) :
    (f ⊗ₕ g).comap (U.cross V) = (f.comap U).cross (g.comap V) := by
  rw [← U.ker_proj_tens_proj, ← ker_comp, tens_comp_tens, ker_tens_of_tf _ _ hU hV,
    ker_comp, ker_comp, Cut.ker_proj, Cut.ker_proj]

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut

theorem incl_tens_injective_of_tf (U : X.Cut) (V : Y.Cut) (hX : TF X) (hY : TF Y) :
    Injective (U.incl ⊗ₕ V.incl) :=
  Hom.tens_injective_into_tf U.incl_injective V.incl_injective hX hY

theorem incl_tens_injective_of_tf_quot (U : X.Cut) (V : Y.Cut)
    (hU : TF U.quot) (hV : TF V.quot) :
    Injective (U.incl ⊗ₕ V.incl) := by
  apply Hom.tens_injective_of_tf_quot U.incl_injective V.incl_injective
  · simpa
  · simpa

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Cut
