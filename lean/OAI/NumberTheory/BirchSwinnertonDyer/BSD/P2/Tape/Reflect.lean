module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections

/-!
# Turning the profile wall into a tensor kernel
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} {F : Level} {X Y Z : A.C}

/-- Exchange the first two legs of a threefold product. -/
def doubleBack (U V X : A.C) : U ⊗ V ⊗ X ≅ V ⊗ U ⊗ X :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) X ≪≫ α_ _ _ _

variable [Shifts A] [H.Good A] {T : Tape A} [T.Good]
  [Neutral X] {s : Cut X}

lemma Core.Γ_second_swap (hs : T.Core F s) (w) (Y : A.C) [Neutral Y] :
    T.Γ w (H.cylR Y s) =
    pushCut (α_ _ _ _).hom (pushCut ((β_ Y (T.obj w)).hom ▷ X)
      (pushCut (α_ _ _ _).inv (H.cylR Y (T.Γ w s)))) := by
  have z : H.cylR Y s = pullCut (β_ _ _).hom (H.cylL s Y) :=
    (pullCut_braiding ..).symm
  rw [z, (hs.cylL Y).Γ_pull, hs.Γ_cylL]
  have h := pushCut_braiding (⊤ : Cut Y) (T.Γ w s)
  rw [BraidedCategory.braiding_tensor_right_hom] at h
  simp only [pushCut_comp] at h
  unfold H.cylL H.cylR
  rw [← h, ← pushCut_comp, Iso.inv_hom_id, pushCut_id, pullCut_pushCut,
    pullCut_bot_of_mono, bot_sup_eq]

lemma reflect (hs : T.Core F s) {q : Profile} (h : q.Regular F) (w v : ℝ) :
    pushCut (doubleBack _ _ _).hom (T.Γ v (cylL (T.kernel w q) X ⊓ T.Γ w s)) =
      T.Γ w (T.kernel v q.transpose ⊗ₖ s) := by
  have k := T.core_kernel w h.nonneg h.atLevel
  have t := T.core_kernel v h.transpose.nonneg h.transpose.atLevel
  have c := T.core_clear F (hs.clear_Γ w)
  change pushCut ((α_ _ _ _).inv ≫ (β_ _ _).hom ▷ X ≫ (α_ _ _ _).hom) _ = _
  rw [show T.kernel v q.transpose ⊗ₖ s = cylL _ _ ⊓ cylR _ _ from tensorCut_eq_inf ..,
    (k.cylL X).Γ_inf c, (t.cylL X).Γ_inf (hs.cylR _),
    T.Γ_of_clear (hs.clear_Γ w), k.Γ_cylL, t.Γ_cylL, hs.Γ_second_swap,
    pushCut_comp, pushCut_comp,
    pushCut_inf (α_ _ _ _).inv, ← pushCut_comp (α_ _ _ _).hom, Iso.hom_inv_id, pushCut_id,
    pushCut_inf, cylL, pushCut_whiskerRight, pushCut_inf]
  have eq := T.transpose_diag v w h.lsc
  unfold diag at eq
  rw [eq]
  rfl

lemma size_reflect (hs : T.Core F s) {q : Profile} (h : q.Regular F) (w v : ℝ) :
    Hcut (cylL (T.kernel w q) X ⊓ T.Γ w s) v = Hcut (T.kernel v q.transpose ⊗ₖ s) w := by
  have k := T.core_kernel w h.nonneg h.atLevel
  have t := T.core_kernel v h.transpose.nonneg h.transpose.atLevel
  have c := T.core_clear F (hs.clear_Γ w)
  rw [← ((k.cylL X).inf c).size_Γ, ← (t.tensor hs).size_Γ,
    ← reflect hs h, size_pushCut_mono]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
