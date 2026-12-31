module

public import OAI.NumberTheory.Langlands.StarRAM
public import OAI.NumberTheory.Langlands.FB.FBTensor

/-!
# The prefix arrow
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands


open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {X Y Z : FB C}

def prefArrow (d : ℝ) (f : Mor Z (X ⊗ₒ Y)) : Mor (win d Z) (win d X ⋆ₒ win d Y) :=
  (win d).map f ≫ₐ WindowTensor.winComp d (win d X) (win d Y)

lemma prefArrow_square (d : ℝ) {X' Y' Z' : FB C} (f : Mor Z (X ⊗ₒ Y)) (g : Mor Z' (X' ⊗ₒ Y'))
    {x : Mor X X'} {y : Mor Y Y'} {z : Mor Z Z'} (h : f ≫ₐ x ⊗ₐ y = z ≫ₐ g) :
    prefArrow d f ≫ₐ (win d).map x ⋆ₐ (win d).map y =
      (win d).map z ≫ₐ prefArrow d g := by
  rw [prefArrow, Mor.seq_assoc, WindowTensor.winComp_nat (killed_win ..) (killed_win ..)
    (killed_win ..) (killed_win ..)]
  change _ ≫ₐ (win d).map (x ⊗ₐ y) ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← AF.map_seq, h, AF.map_seq, Mor.seq_assoc]
  rfl

private lemma subdiv_tensor {d e : ℝ} (h : d ≤ e) (X Y : FB C) :
    down X h ⊗ₐ down Y h ≫ₐ winComp d _ _ ≫ₐ up X h ⋆ₐ up Y h =
      tau (e-d) _ ≫ₐ winComp e (win e X) (win e Y) := by
  rw [tau_tensor_right, ← down_up X h]
  have p :
      down X h ⊗ₐ down Y h =
        down X h ▷ₐ win e Y ≫ₐ win d X ◁ₐ down Y h := by
    rw [← tMap_seq, Mor.seq_aid, Mor.aid_seq]
  have q :
      up X h ⋆ₐ up Y h =
        win d X ◁ₛ up Y h ≫ₐ up X h ▷ₛ win e Y := by
    rw [← sMap_seq, Mor.aid_seq, Mor.seq_aid]
  rw [p, q, Mor.seq_assoc,
    ← Mor.seq_assoc (winComp ..), ← Mor.seq_assoc (win d X ◁ₐ down Y h),
    winComp_subdivide h (killed_win ..) (killed_win ..) (killed_win ..)
      (epic_down Y h) (monic_up Y h) (down_up ..),
    winComp_nat ((killed_win ..).mono h) (killed_win ..) (killed_win ..) (killed_win ..),
    ← Mor.seq_assoc, ← tMap_seq, Mor.seq_aid]

lemma prefArrow_up {d e : ℝ} (h : d ≤ e) (f : Mor Z (X ⊗ₒ Y)) :
    prefArrow d f ≫ₐ up X h ⋆ₐ up Y h = up Z h ≫ₐ prefArrow e f := by
  apply (epic_down Z h).cancel.mp
  rw [prefArrow, prefArrow, Mor.seq_assoc, ← Mor.seq_assoc (down Z h), down_nat,
    Mor.seq_assoc, ← Mor.seq_assoc (down Z h), down_up,
    ← Mor.seq_assoc (tau ..), tau_nat, Mor.seq_assoc]
  exact congrArg ((win e).map f ≫ₐ ·) (subdiv_tensor h X Y)

lemma prefArrow_up_rel {d e : ℝ} (h : d ≤ e) (f : Mor Z (X ⊗ₒ Y))
    (x : Sb (win d X)) (y : Sb (win d Y)) (z : Sb (win d Z)) :
    (prefArrow e f).staram.rel ((up X h).push x) ((up Y h).push y) ((up Z h).push z) ↔
      (prefArrow d f).staram.rel x y z := by
  erw [← (prefArrow d f).staram_compat (prefArrow e f) (prefArrow_up h f),
    (monic_up X h).pull_push, (monic_up Y h).pull_push]

end OAI.CategoryTheory.Langlands
