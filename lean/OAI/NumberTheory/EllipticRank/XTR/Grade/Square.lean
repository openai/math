module
public import OAI.NumberTheory.EllipticRank.XTR.Grade.See
public import OAI.NumberTheory.EllipticRank.XTR.Cube
public import OAI.NumberTheory.EllipticRank.XTR.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

variable (X Y : V.Flag)

theorem excess_nonneg (r : G.R) : 0 ≤ X.excess Y r := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem mid_norm :
    (X.mid Y).norm^2 = (X.norm^2 + Y.norm^2) / 2 - X.d Y^2 / 4 := by
  unfold mid; stage X Y
  intros
  norm_num; ring

theorem sq_huber (c : ℝˢ) (m : G.Mod c) (r : G.R) :
    X.norm^2 - Y.norm^2 ≤
      2*G.res' c m*(X.tr-Y.tr) + 2*r*X.d₁ Y + X.excess (V.const c m) r := by
  unfold excess; stage X Y
  intro x y _ _

  let p := max (x + -r.val - c) 0
  let q := max (c + -r.val - x) 0
  rcases le_total y x with g|g
  · rw [abs_of_nonneg (sub_nonneg.mpr g)]
    linarith only [sq_nonneg (x - y - p),
      mul_le_mul_of_nonneg_right (show x + -r.val - c ≤ p from le_max_left ..)
        (sub_nonneg.mpr g), sq_nonneg q]
  · rw [abs_of_nonpos (sub_nonpos.mpr g)]
    linarith only [sq_nonneg (y - x - q),
      mul_le_mul_of_nonneg_right (show c + -r.val - x ≤ q from le_max_left ..)
        (sub_nonneg.mpr g), sq_nonneg p]

private theorem jens (a b c : ℝˢ) (e : c=(a+b)/2) :
    max c 0^2 ≤ (max a 0^2 + max b 0^2)/2 := by
  have h : max c 0 ≤ (max a 0 + max b 0)/2 := by trop
  linarith only [sq_nonneg (max a 0 - max b 0),pow_le_pow_left₀ (le_max_right ..) h 2]

theorem excess_mid (c : ℝˢ) (m : G.Mod c) (r : G.R) :
    (X.mid Y).excess (V.const c m) r ≤
      (X.excess (V.const c m) r + Y.excess (V.const c m) r) / 2 := by
  unfold mid excess; stage X Y
  intro x y _ _
  rw [add_add_add_comm, add_div]
  apply add_le_add <;> apply jens <;> norm_num <;> ring

end Flag

namespace Sector
variable (s : V.Sector) (X Y : V.Flag)

def gain := ((s.see X).mid (s.see Y)).norm^2 - (s.see (X.mid Y)).norm^2
@[legal] theorem legal_gain : Legal (@gain G κ C) := by unfold gain; legal

def charge (c : ℝˢ) (m : G.Mod c) (r : G.R) := (s.see X).excess (s.obj.const c m) r
@[legal] theorem legal_charge : Legal (@charge G κ C) := by unfold charge; legal

theorem gain_bound (c : ℝˢ) (m : G.Mod c) {r : G.R} (h : 0 ≤ r) :
    s.gain X Y ≤
      2 * G.res' c m * (X.fat Y s.lo - X.fat Y s.hi) +
      2 * r * (X.fat Y s.hi + X.fat Y s.lo) +
      (s.charge X c m r + s.charge Y c m r) / 2 := by
  refine (Flag.sq_huber _ _ c m r).trans ?_
  rw [← neg_sub _ ((s.see X).mid _).tr, tr_mid_see, neg_sub]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (d₁_see_mid ..) (by positivity))) (Flag.excess_mid ..)

end Sector
end OAI.NumberTheory.RankCircuits.HX.Obj
