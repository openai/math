module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Surf

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

@[legal] theorem legal_ex : Legal (fun V : C.Obj => @ex G κ C V I _ _) := by unfold ex; legal

theorem excess_zero (X Y : V.Flag) : X.excess Y 0 = e X Y := by
  unfold Flag.excess e; stage X Y; intro; intros; rw [neg_zero]; cash



variable {X Y Z : I → V.Flag}

@[simp] theorem ex_zero : ex X Y 0 = d2 X Y := by simp [ex,d2,excess_zero]

theorem ex_nn (r : G.R) (lx : Legal X := by legal) (ly : Legal Y := by legal) :
    0 ≤ ex X Y r := by unfold ex; focus_sum; intro; exact Flag.excess_nonneg ..

theorem excess_down {r s : G.R} (h : s ≤ r) (X Y : V.Flag) :
    X.excess Y r ≤ X.excess Y s := by
  unfold Flag.excess; stage X Y; intro x y _ _
  apply add_le_add
  all_goals apply pow_le_pow_left₀ (le_max_right ..) (max_le_max (by rtrop only [h]) le_rfl)

theorem ex_down {r s : G.R} (h : s ≤ r)
    (lx : Legal X := by legal) (ly : Legal Y := by legal) :
    ex X Y r ≤ ex X Y s := by unfold ex; focus_sum; intro; exact excess_down h ..

theorem ex_tri (X Y Z : I → V.Flag) (a b : G.R)
    (lx : Legal X := by legal) (ly : Legal Y := by legal) (lz : Legal Z := by legal) :
    ex X Z (a+b) ≤ 2*ex X Y a + 2*ex Y Z b := by
  unfold ex; focus_sum; intro i
  unfold Flag.excess
  rw [mul_add,mul_add,add_add_add_comm,neg_add_rev]
  have sq {x y z : G.R} (n : 0 ≤ x) (h : x ≤ y+z) : x^2 ≤ 2*y^2+2*z^2 := by
    linarith only [pow_le_pow_left₀ n h 2,sq_nonneg (y-z)]
  apply add_le_add
  · rw [add_comm (-b)]
    exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)
  · rw [add_comm (2*_)]
    exact sq (Arena.Pt.tail_nonneg ..) (Arena.Pt.tail_triangle ..)

theorem ex_fee (X Y : I → V.Flag) (r : G.R)
    (lx : Legal X := by legal) (ly : Legal Y := by legal) :
    d2 X Y ≤ 2 * ex X Y r + 2*r^2*V.dim := by
  unfold d2 ex; focus_sum; intro i
  unfold e Flag.excess; stage (X i) (Y i)
  intros x y _ _
  have f (x y : ℝˢ) (l : y ≤ x) :
      (x-y)^2 ≤ 2*(max (x + -r.val - y) 0)^2 + 2*r.val^2 := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr l)
      (show x-y ≤ max (x + -r.val - y) 0 + r.val by cash) 2,
      sq_nonneg (max (x + -r.val - y) 0 - r.val)]
  rcases le_total x y with l|l
  · linarith only [f y x l,sq_nonneg (max (x + -r.val - y) 0)]
  · linarith only [f x y l,sq_nonneg (max (y + -r.val - x) 0)]
