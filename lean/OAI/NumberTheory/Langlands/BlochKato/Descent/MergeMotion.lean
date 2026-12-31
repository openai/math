module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Wedge
public import OAI.NumberTheory.Langlands.BlochKato.Stitch
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Form

/-!
# Formulae under the merging motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Analysis.Langlands

open Age TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G}

variable (x y : Age G) (g : TimeGroup G)

theorem H_mergeAge :
    H (mergeAge x y g) = H x + u g * H y := by
  simp [mergeAge]
  rw [← rt_mul_rt]
  ring

theorem V_mergeAge :
    V (mergeAge x y g) = V x + V y := by
  simp [mergeAge]
  field_simp [(rt_pos g).ne']

theorem form_mergeAge (law : B.score.Sound) :
    B.form (B.rel (mergeAge 0 y g)) = u g * B.form (B.rel y) := by
  rw [B.form_rel,B.form_rel,H_mergeAge,V_mergeAge,mergeAge, zero_add,
    Score.Q_smul,law.Q_left]
  simp
  rw [← rt_mul_rt]
  ring

theorem form_turn (law : B.score.Sound) (i) :
    B.form (B.rel (Stitch.turn i x)) = B.form (B.rel x) := by
  cases i
  · rfl
  · rw [B.form_rel,B.form_rel]
    change H x.check * V x.check - B.score.Q x.check = _
    rw [H_check,V_check, law.Q_check,mul_comm]

theorem turn_injective (i : Bool) : Function.Injective (Stitch.turn (G:=G) i) := by
  cases i
  · exact Function.injective_id
  · intro x y h
    change x.check = y.check at h
    simpa using congrArg Age.check h

@[simp] theorem mergeAge_right_zero : mergeAge x 0 g = x := by simp [mergeAge]

@[simp] theorem mergeAge_one : mergeAge x y 1 = x + y := by simp [mergeAge]

end Descent
end OAI.NumberTheory.Langlands.BlochKato
