module

public import OAI.NumberTheory.Langlands.ArrayScore
public import OAI.NumberTheory.Langlands.MatIso.ArrayMat
public import OAI.NumberTheory.Langlands.Normalized

/-!
# Array score action and switch
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {E : C}
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- Distance (probability normalization) between the two placements on
`I × I`, measuring dependence on the displayed copy index. -/
def Score.switch (F : Score (Sb (copies I E))) : ℝ :=
  (F.replicate I).nd2 (F.tile (Equiv.prodComm I I))

namespace MatIso

variable [QLinear C] (g : MatIso I J) (F : Score (Sb (copies I E)))

/-- Rational matrix action. Unfold for the `RankHom.mapScore` API. -/
def act : Score (Sb (copies J E)) := (g.iso E).rankHom.mapScore F

@[simp] theorem ge_act (t : ℝ) : (g.act F).ge t = g.onCut (F.ge t) := rfl

@[simp] theorem gt_act (t : ℝ) : (g.act F).gt t = g.onCut (F.gt t) :=
  (g.iso E).rankHom.gt_mapScore ..

@[simp] theorem refl_act : (refl I).act F = F :=
  Score.ext (funext fun _ => refl_onCut _)

@[simp] theorem one_act : (1 : MatIso I I).act F = F := refl_act ..

theorem trans_act (h : MatIso J K) (F : Score (Sb (copies I E))) :
    (g.trans h).act F = h.act (g.act F) :=
  Score.ext (funext fun _ => trans_onCut ..)

theorem mul_act (g h : MatIso I I) (F : Score (Sb (copies I E))) :
    (g * h).act F = g.act (h.act F) := trans_act ..

@[simp] theorem symm_act_act : g.symm.act (g.act F) = F := by
  rw [← trans_act, trans_symm_cancel, refl_act]

@[simp] theorem act_symm_act (G : Score (Sb (copies J E))) : g.act (g.symm.act G) = G :=
  g.symm.symm_act_act _

@[simp] theorem ofEquiv_act (e : I ≃ J) (F : Score (Sb (copies I E))) :
    (ofEquiv e).act F = F.reindex e := Score.ext (funext fun _ => ofEquiv_onCut ..)

end OAI.NumberTheory.Langlands.MatIso
