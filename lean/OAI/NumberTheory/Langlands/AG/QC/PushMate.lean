module

public import OAI.NumberTheory.Langlands.AG.QC.Secs

/-!
# Extensionality for maps into a pushforward
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y} [HasPush f]
  {L : QC Y} {M : QC X}

lemma push_ext {g g' : L ⟶ (push f).obj M}
    (h : (pull f).map g ≫ pushCounit f M = (pull f).map g' ≫ pushCounit f M) :
    g = g' := by
  apply (pushHomEquiv f L M).symm.injective
  rw [pushHomEquiv_symm, pushHomEquiv_symm, h]

@[reassoc]
lemma pushHomEquiv_counit (g : (pull f).obj L ⟶ M) :
    (pull f).map (pushHomEquiv f L M g) ≫ pushCounit f M = g := by
  rw [← pushHomEquiv_symm, LinearEquiv.symm_apply_apply]

end QC
end OAI.NumberTheory.Langlands.AG
