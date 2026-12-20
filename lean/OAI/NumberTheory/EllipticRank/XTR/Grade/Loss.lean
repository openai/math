module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Slices

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Slices
variable {n : ℕˢ} [G.Small (HFin n)] (s : Slices V n)
variable (X Y Z W : V.Flag)

/-- Squared distance loss during a grading. -/
def loss := X.d Y^2 - Scale.sum
    (fun i => ((s.slice i).see X).d ((s.slice i).see Y)^2)

@[legal] theorem legal_loss : Legal (@loss G κ C) := by unfold loss; legal

theorem loss_nonneg : 0 ≤ s.loss X Y := sub_nonneg.mpr (s.d_sq X Y)

theorem sum_quadGap :
    Scale.sum (fun i => ((s.slice i).see X).quadGap ((s.slice i).see Y)
      ((s.slice i).see Z) ((s.slice i).see W)) =
    X.quadGap Y Z W + s.loss X Z + s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X := by
  unfold loss Flag.quadGap
  ring_nf
  focus_sum; intro; ring

theorem loss_edge :
    s.loss X Y ≤ X.quadGap Y Z W + s.loss X Z + s.loss Y W := by
  have h : 0 ≤ X.quadGap Y Z W + s.loss X Z + s.loss Y W -
      s.loss X Y - s.loss Y Z - s.loss Z W - s.loss W X := by
    rw [← sum_quadGap]; focus_sum; intro; exact Flag.quadGap_nonneg ..
  linarith only [h,s.loss_nonneg Y Z,s.loss_nonneg Z W,s.loss_nonneg W X]

theorem sum_gain :
    s.loss X Y = 4 * Scale.sum (fun i => (s.slice i).gain X Y) := by
  have d : X.d Y^2 =
      4 * ((X.norm^2 + Y.norm^2)/2 - (X.mid Y).norm^2) := by rw [Flag.mid_norm]; ring
  rw [loss,d,← s.norm_sq,← s.norm_sq Y,← s.norm_sq (X.mid Y)]
  focus_sum; intro; rw [Sector.gain,Flag.mid_norm]; ring

theorem loss_bound (c : ℕˢ → ℝˢ) (m : ∀ j, G.Mod (c j))
    (mc : ∀ j, c j ≤ c (j+1)) {r : G.R} (hr : 0 ≤ r) (lc : Legal c := by legal) :
    s.loss X Y ≤
      16 * r * Scale.sum (fun i => X.fat Y (s.slice i).lo) +
      2 * Scale.sum (fun i => (s.slice i).charge X _ (m (hval i)) r) +
      2 * Scale.sum (fun i => (s.slice i).charge Y _ (m (hval i)) r) := by
  let f j := 8 * (G.res' _ (m j) - r) * X.fat Y (s.U j)
  have lf : Legal f := by legal
  have e : f n - f 0 = 0 := by simp [f,s.start,s.stop]
  rw [← sub_zero (s.loss _ _), ← e, ← lf.sum_step, sum_gain]
  focus_sum; intro i
  have d := (s.slice i).gain_bound X Y _ (m (hval i)) hr
  have g : G.res' _ (m (hval i)) ≤ G.res' _ (m (hval i+1)) :=
    by rtrop only [mc (hval i),m (hval i),m (hval i+1)]
  dsimp only [f,slice,atLevel] at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right g (X.fat_nonneg Y (s.U (hval i+1)))]

private theorem charge_zero (r) :
    Scale.sum (fun i => (s.slice i).charge X 0 G.mod_zero r) ≤ X.excess 0 r := by
  have h := s.excess X 0 r
  simp only [Sector.see_zero] at h
  exact h

theorem loss_bound_zero {r : G.R} (hr : 0 ≤ r) :
    s.loss X Y ≤
      16 * r * Scale.sum (fun i => X.fat Y (s.slice i).lo) +
      2 * X.excess 0 r + 2 * Y.excess 0 r := by
  apply (s.loss_bound X Y (fun _ => 0) (fun _ => G.mod_zero) (fun _ => le_rfl) hr).trans
  exact add_le_add (add_le_add le_rfl (by gcongr; exact s.charge_zero ..))
    (by gcongr; exact s.charge_zero ..)

end Slices
end OAI.NumberTheory.RankCircuits.HX.Obj
