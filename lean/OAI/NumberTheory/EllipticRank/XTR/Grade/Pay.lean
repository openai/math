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

namespace Flag
variable (X Y Z W : V.Flag)

def bend := (X.mid Y).pair Z - (X.pair Z + Y.pair Z) / 2
@[legal] theorem legal_bend : Legal (@bend G κ C) := by unfold bend; legal

theorem bend_nonneg : 0 ≤ X.bend Y Z := sub_nonneg.mpr (mid_pair ..)

theorem cat_mid :
    (X.mid Y).d Z ^ 2 + 2 * X.bend Y Z =
      (X.d Z ^ 2 + Y.d Z ^ 2) / 2 - X.d Y ^ 2 / 4 := by
  have n (X : V.Flag) : X.pair X = X.norm^2 := by stage X X; intros; ring
  unfold bend
  rw [d_sq_pair,d_sq_pair,d_sq_pair,n (X.mid Y),mid_norm,n X,n Y]
  ring

theorem bend_le : 4 * X.bend Y Z ≤ X.quadGap Z Y W := by
  have a := Z.d_mid_sq W (X.mid Y)
  rw [d_comm Z (X.mid Y),d_comm W (X.mid Y)] at a
  unfold quadGap; rw [d_comm Z Y,d_comm W X]
  linarith only [a,sq_nonneg ((Z.mid W).d (X.mid Y)),X.cat_mid Y Z,X.d_mid_sq Y W]

theorem bend_trim (g : Bins G) : X.bend Y (g.trim Z) ≤ X.bend Y Z := by
  simp only [bend]
  simp_rw [pair_comm _ (g.trim Z),pair_comm _ Z]
  unfold pair
  layer t
  have h : X.fat Y ((g.trim Z).cut t) ≤ X.fat Y (Z.cut t) := by
    rw [Bins.trim,cut_clamp]
    split_ifs
    · rw [fat_bot]; exact fat_nonneg ..
    · rw [fat_top]; exact fat_nonneg ..
    · exact le_rfl
  unfold fat at h; linarith only [h]

theorem d₁_mid_le : (X.mid Y).d₁ 0 ≤ (X.d₁ 0 + Y.d₁ 0) / 2 := by
  unfold mid; stage X Y; intro x y _ _
  simp only [sub_zero, max_eq_left (show (0:ℝˢ) ≤ 1/2 by norm_num)]
  rw [one_div, inv_mul_eq_div, abs_div,abs_of_nonneg (show (0:ℝˢ) ≤ 2 by norm_num)]
  exact div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)

end Flag

namespace Bins
variable (g : Bins G) (X Y Z W : V.Flag)

def bill :=
  X.quadGap Z Y W / 4 + g.err * (X.d₁ 0 + Y.d₁ 0)

theorem sum_fat :
    g.ht * ravg (fun p => Scale.sum (fun i => X.fat Y (g.part p Z i).lo)) ≤ g.bill X Y Z W := by
  have a := (abs_le.mp (g.moments (X.mid Y) Z)).2
  have b := (abs_le.mp (g.moments X Z)).1
  have c := (abs_le.mp (g.moments Y Z)).1
  let Q (T : V.Flag) :=
    g.ht * ravg (fun p => Scale.sum (fun i => T.moment (g.part p Z i).lo))
  apply le_trans (b:=Q (X.mid Y) - (Q X + Q Y)/2)
  · unfold Q; focus_sum; intro; focus_sum; intro; unfold Flag.fat; apply le_of_eq; ring
  rw [Flag.tr_mid] at a
  have h := X.bend_trim Y Z g
  have l := X.bend_le Y Z W
  unfold Flag.bend at h l
  unfold bill Q
  linarith only [a,b,c,h,l,mul_le_mul_of_nonneg_left (X.d₁_mid_le Y) g.err_nn]

private theorem charge_close (U T : V.Flag) (c : ℝˢ) (m : G.Mod c)
    (h : T.Within (c-g.h) (c+g.h)) (r : G.R) :
    U.excess (V.const c m) (r + g.ht) ≤ U.excess T r := by
  unfold Flag.excess ht
  stage U T [h]
  intro x y _ _ hy
  apply add_le_add
  all_goals apply pow_le_pow_left₀ (le_max_right ..) (max_le_max (by linarith only [hy.1,hy.2]) le_rfl)

/-- Recentered excess sum bound. -/
theorem excess_center (p) (r : G.R) :
    Scale.sum (fun i => (g.part p Z i).charge X _ (g.center_mod (hval i)) (r + g.ht)) ≤
      X.excess (g.trim Z) r := by
  apply le_trans _ ((g.slices p Z).excess X (g.trim Z) r)
  focus_sum; intro i
  apply g.charge_close
  rw [trim,Sector.see, CutMap.map_clamp]
  exact g.within p Z i

/-- Expected distance loss. -/
def loss := ravg (fun p => (g.slices p Z).loss X Y)
@[legal] theorem legal_loss :
    Legal (fun V : C.Obj => g.loss (V:=V)) := by unfold loss; legal

theorem loss_nonneg : 0 ≤ g.loss X Y Z := by
  unfold loss; focus_sum; intro; exact Slices.loss_nonneg ..

private theorem amortize (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) (x y : G.R)
    (h : ∀ p, (g.slices p Z).loss X Y ≤ 16 * r *
      Scale.sum (fun i => X.fat Y (g.part p Z i).lo) + 2*x + 2*y) :
    g.loss X Y Z ≤ 16*r*(g.bill X Y Z W / g.ht) + 2*x + 2*y := by
  apply le_trans _ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hh).mpr (g.sum_fat X Y Z W)) (by positivity)) le_rfl) le_rfl)
  unfold loss; focus_sum; exact h

theorem loss_zero_bound (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * r * (g.bill X Y Z W / g.ht) +
      2 * X.excess 0 r + 2 * Y.excess 0 r :=
  g.amortize _ _ _ _ hh hr _ _ (fun _ => Slices.loss_bound_zero _ _ _ hr)

theorem loss_center_bound (hh : 0 < g.ht) {r : G.R} (hr : 0 ≤ r) :
    g.loss X Y Z ≤
      16 * (r + g.ht) * (g.bill X Y Z W / g.ht) +
      2 * X.excess (g.trim Z) r + 2 * Y.excess (g.trim Z) r := by
  apply g.amortize _ _ _ _ hh (by positivity)
  intro p
  apply ((g.slices p Z).loss_bound X Y _ g.center_mod g.center_step
    (add_nonneg hr hh.le)).trans
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (g.excess_center X Z ..) (by norm_num)))
    (mul_le_mul_of_nonneg_left (g.excess_center Y Z ..) (by norm_num))

theorem loss_edge (T : V.Flag) :
    g.loss X Y T ≤ X.quadGap Y Z W + g.loss X Z T + g.loss Y W T := by
  unfold loss; focus_sum; intro; exact Slices.loss_edge ..

end Bins
end OAI.NumberTheory.RankCircuits.HX.Obj
