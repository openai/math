module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Local

/-!
# Comparing costs with and without rotating components
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Far

variable {z : ∀ [UIdx], d.zone.Loc} {n m : ℕ} {b : Bool} {f g : Jet d.zone E} {r : Hy ℝ}

theorem Cap.Y (hf : ZCap z (n+1) b f r) (σ : Rep E) (a : Axis) :
    ZCap z n b (σ.Y a f) r :=
  (hf.D a).sub ((hf.mono n.le_succ).map (σ.op a))

theorem Cap.Ys (hf : ZCap z n b f r) (σ : Rep E) (w : Word) (h : w.length + m ≤ n) :
    ZCap z m b (σ.Ys w f) r := by
  induction w generalizing m with
  | nil => exact hf.mono ((Nat.le_add_left _ _).trans h)
  | cons a w ih =>
    have h' : w.length + (m + 1) ≤ n := by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h
    exact (ih h').Y σ a

theorem Cap.val_Ys (hf : ZCap z n b f r) (σ : Rep E) (w : Word) (h : w.length ≤ n) :
    ‖σ.Ys w f z‖ ≲{b} r :=
  (hf.Ys σ w (m := 0) h).val

theorem zcap_iff_Ys (σ : Rep E) :
    ZCap z n b f r ↔ ∀ w : Word, w.length ≤ n → ‖σ.Ys w f z‖ ≲{b} r := by
  refine ⟨fun h => h.val_Ys σ, fun h => ?_⟩
  induction n generalizing f with
  | zero => exact cap_zero_iff.mpr (h [] le_rfl)
  | succ n ih =>
    have hf := ih (f := f) fun w hw => h w (hw.trans n.le_succ)
    refine Cap.step hf.val fun a => ?_
    have hY : ZCap z n b (σ.Y a f) r := by
      refine ih fun w hw => ?_
      change ‖σ.Ys w (σ.Ys [a] f) z‖ ≲{b} r
      rw [← Rep.Ys_append]
      exact h _ (by simpa using hw)
    have e : D (d.vec a) f = σ.Y a f + f.map (σ.op a) := (sub_add_cancel ..).symm
    rw [e]
    exact hY.add (hf.map (σ.op a))

theorem Around.Y (h : Around z f g) (σ : Rep E) (a : Axis) :
    Around z (σ.Y a f) (σ.Y a g) :=
  (h.D _).sub (Ev.mono h fun hz => hz.mono fun _ he => congrArg (σ.op a) he)

theorem Around.Ys (h : Around z f g) (σ : Rep E) (w : Word) :
    Around z (σ.Ys w f) (σ.Ys w g) := by
  induction w with
  | nil => exact h
  | cons a _ ih => exact ih.Y σ a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
