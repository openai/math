module

public import OAI.NumberTheory.BSD.C03.Interval
public import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# Strict maps under tensor
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} [A.Tensor]

instance (B : A.Bundle) : B.obj.tensRight.Exact := B.flat.rightExact

namespace Hom

variable {B D E K : A.Bundle} {f : B ⟶ᵦ D} {g : E ⟶ᵦ K}

theorem tens_injective (hf : Injective f.obj) (hg : Injective g.obj) :
    Injective (f ⊗ₕᵦ g).obj :=
  Obj.Hom.tens_injective_fg hf hg D.flat E.flat

theorem tens_surjective (hf : Surjective f.obj) (hg : Surjective g.obj) :
    Surjective (f ⊗ₕᵦ g).obj :=
  Obj.Hom.tens_surjective hf hg

theorem IsStrict.tens_id (h : f.IsStrict) (E : A.Bundle) :
    (f ⊗ₕᵦ E.id).IsStrict :=
  (Tensor.tf_tens h E.free).quot_range (f.obj.rexact_range.tens_id E.obj).exact

theorem IsStrict.id_tens (h : g.IsStrict) (B : A.Bundle) :
    (B.id ⊗ₕᵦ g).IsStrict :=
  (Tensor.tf_tens B.free h).quot_range (g.obj.rexact_range.id_tens B.obj).exact

theorem IsStrict.tens (hf : f.IsStrict) (hg : g.IsStrict) :
    (f ⊗ₕᵦ g).IsStrict := by
  have e : f ⊗ₕᵦ g =
      D.id ⊗ₕᵦ g.imageIncl ∘ᵦ (f ⊗ₕᵦ g.image.id ∘ᵦ B.id ⊗ₕᵦ g.toRange) := by simp
  rw [e]
  apply ((g.isStrict_imageIncl.mpr hg).id_tens D).comp_mono _
    (tens_injective injective_id g.imageIncl_injective)
  exact ((B.id ⊗ₕᵦ g.toRange).isStrict_comp_of_surjective
    (tens_surjective surjective_id g.toRange_surjective) _).mpr (hf.tens_id g.image)

end Hom

end Bundle
end OAI.NumberTheory.BSD.AC
