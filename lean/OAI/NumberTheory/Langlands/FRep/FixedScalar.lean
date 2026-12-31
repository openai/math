module

public import OAI.NumberTheory.Langlands.FRep.Fixed
import OAI.NumberTheory.Langlands.FRep.FixedEmbeds
import OAI.NumberTheory.Langlands.FRep.FixedHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.ScalarHom

/-!
# Scalar extension and fixed spaces
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} [Field k] [Field l] {G : Type*} [Group G]
  (X : FRep k G) (S : Subgroup G) (σ : k →+* l)

@[simp] theorem fixedDim_map : (X.map σ).fixedDim S = X.fixedDim S := by
  rw [fixedDim_eq_homDim, fixedDim_eq_homDim, ← map_comp,
    ← (map_one_iso σ).homDim (.refl _), homDim_map]

theorem fixed_map [S.Normal] :
    ((X.map σ).fixed S).Iso ((X.fixed S).map σ) :=
  fixed_iso S ((X.embeds_fixed S).map σ) (by rw [ker_map]; exact X.le_ker_fixed S) (by simp)

end OAI.NumberTheory.Langlands.FRep
