module

public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.TensorDense
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Ranked extension along a dense tensor functor
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac


universe u

theorem hasWireExtensions [TensorExtension.{u}] [HasDenseExtensions.{u}] :
    HasWireExtensions.{u} where
  exists_wire_extension {C D E} _ _ _ _ _ _ _ _ _ {F G} h e := by
    obtain ⟨H,hH,i,hi⟩ := h.exists_extension (G := G.toAF) e.toHom
    have hs : H.Scales 1 := by
      have he : (len E).precomp hH = len D := by
        refine h.length_ext fun {X} p => ?_
        rw [Length.precomp_sb, ← (len E).sb_push_monic (i.app X).hom_monic, hi]
        exact e.rk_app p
      exact AF.scales_one_iff.mpr ⟨hH, fun X => congrArg (fun l : Length D ℝ => l X) he⟩
    have hb := TensorExtension.monoidal F G h hH i (by
      intro Y X p; rw [hi, hi]
      exact e.app_cyl Y p)
    obtain ⟨m,hm,hu⟩ := hb
    let j : TI (F.seq m.promote) G :=
      ⟨⟨i, fun X Y => by
          rw [← hm]
          exact Mor.seq_assoc ..⟩, by
        rw [← hu]
        exact Mor.seq_assoc ..⟩
    exact ⟨_, j, hs, hi⟩

end OAI.CategoryTheory.Langlands
