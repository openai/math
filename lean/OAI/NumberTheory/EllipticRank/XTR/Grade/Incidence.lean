module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.Moment

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Sub

variable (A B : V.Sub)

theorem lift_flag (f : V.Sub → G.R) (l : Legal f := by legal) :
    A.flag.lift f = f A - f ⊥ := by
  have h := Piece.integral_pulse 0 1 (by trop) (by trop) (f A - f ⊥)
  simp at h
  rw [← h]; layer t; rw [cut_flag,Flag.cut_zero]
  rcases lt_or_ge 1 t with k|k
  · simp [k, k.not_ge, show ¬t ≤ 0 by trop]
  rcases le_or_gt t 0 with q|q
  · simp [k,k.not_gt,q,q.not_gt]
  · simp [k,k.not_gt,q,q.not_ge]

theorem moment_flag : A.flag.moment B = (B ⊓ A).dim := by
  rw [Flag.moment, lift_flag A (fun x => (B ⊓ x).dim)]
  simp

theorem tr_flag : A.flag.tr = A.dim := by rw [← Flag.moment_top,moment_flag,top_inf_eq]

theorem pair_flag (X : V.Flag) : A.flag.pair X = X.moment A := by
  rw [Flag.pair,lift_flag A X.moment,Flag.moment_bot,sub_zero]

theorem d₁_flag_zero : A.flag.d₁ 0 = A.dim := by
  have e := (Sub.flag_le_flag.mpr (show ⊥ ≤ A from bot_le))
  rw [flag_bot] at e
  rw [Flag.d₁_comm, Flag.d₁_of_le e,tr_flag]
  simp

end Sub

namespace Bins
variable (g : Bins G) (X Y : V.Flag) (A : V.Sub)

theorem incidence :
    |g.ht * ravg (fun p => Scale.sum (fun i => ((g.part p X i).lo ⊓ A).dim)) -
      ((g.trim X).moment A - G.res g.a * A.dim)| ≤ g.err * A.dim := by
  simpa only [Sub.moment_flag, Sub.tr_flag, Sub.pair_flag, Sub.d₁_flag_zero]
    using g.moments A.flag X

theorem lo_volume :
    |g.ht * ravg (fun p => Scale.sum (fun i => (g.part p X i).lo.dim)) -
      ((g.trim X).tr - G.res g.a * V.dim)| ≤ g.err * V.dim := by
  simpa using g.incidence X ⊤

private theorem lower_inf (p i) :
    (g.part p (X ⊓ Y) i).lo = (g.part p X i).lo ⊓ (g.part p Y i).lo := by
  change g.post p _ (hval i+1) = g.post p X _ ⊓ g.post p Y _
  simp only [post_succ]
  split
  · rfl
  · simp

theorem lo_leak :
    g.ht * ravg (fun p => Scale.sum (fun i =>
      (g.part p X i).lo.leak (g.part p Y i).lo)) ≤
      X.over Y + 2 * g.err * V.dim := by
  let q (Z : V.Flag) :=
    g.ht * ravg (fun p => Scale.sum (fun i => (g.part p Z i).lo.dim))
  apply le_trans (b:=q X - q (X ⊓ Y))
  · unfold q; focus_sum; intro; focus_sum; intro
    rw [lower_inf,← mul_sub]
    exact le_rfl
  have h : (g.trim X).tr - (g.trim (X ⊓ Y)).tr ≤ X.over Y := by
    unfold trim; stage X Y; intros; trop
  unfold q
  linarith only [h,(abs_le.mp (g.lo_volume X)).2,(abs_le.mp (g.lo_volume (X ⊓ Y))).1]

theorem hi_leak :
    g.ht * ravg (fun p => Scale.sum (fun i =>
      (g.part p X i).hi.leak (g.part p Y i).hi)) ≤
      X.over Y + 2 * g.err * V.dim := by
  apply le_trans _ (g.lo_leak X Y)
  focus_sum; intro p
  apply mul_le_mul_of_nonneg_left _ g.ht_nn
  let f j := ((g.slices p X).U j).leak ((g.slices p Y).U j)
  have h : f (g.n+1) - f 0 = 0 := by simp [f,Slices.stop,Slices.start]
  rw [← sub_nonneg, ← h,← (show Legal f by legal).sum_step]
  focus_sum; intro; exact le_rfl

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
