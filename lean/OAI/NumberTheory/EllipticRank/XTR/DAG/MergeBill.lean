module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {v} {N m n : ℤˢ} (cap : FitsZ G N) (mx : FitsZ G m)
variable {x y : ℤˢ → V.Sector}
variable (hx : v.Ready m x) (hy : v.Ready n y)
variable (pn : 0 ≤ n) (size : m+n ≤ N)
include hx hy pn size

private theorem bill_weave {j} (l : 0 ≤ j) (jm : j < m) :
    v.bill cap (v.weave mx x y (j+1)) (j+1+n) ≤ₐ[H.res G.v]
      v.bill cap (v.weave mx x y j) (j+n) + v.toll (x (j+1)) := by
  have lx : Legal x := hx.leg; have ly : Legal y := hy.leg
  let a := v.weave mx x y j
  let b := v.weave mx x y (j+1)
  have la : Legal a := by legal
  have lb : Legal b := by legal
  let c k := x (j+1) ⊓ y (k-(j+1))
  have lc : Legal c := by legal
  let k := j+1+n
  have succ : j+1 ≤ m := by standardize with jm; omega
  have sk : k ≤ N := by unfold k; linarith
  have mk := cap.subsize (show 0 ≤ k by unfold k; linarith) sk
  have e := descendZ v.fine mk
    (fun t => v.bill cap b t - v.bill cap a t + v.toll (c (t+1))) (by
      intro t p g
      rw [v.bill_step cap lb p (g.trans_le sk),v.bill_step cap la p (g.trans_le sk)]
      obtain ⟨u,r⟩ := weave_step mx hx hy l succ (t+1)
      change a (t+1) ⊔ c (t+1) = b (t+1) at u
      change a (t+1) ⊓ c (t+1) = c (t+1+1) at r
      rw [←u,←r]
      trop only [v.toll_comp (a (t+1)) (c (t+1))])
  have c0 : c (0+1) = x (j+1) := by
    unfold c; rw [hy.below (by linarith),inf_eq_left.mpr (hx.upper _)]
  rw [c0,v.bill_zero cap lb,v.bill_zero cap la] at e
  have tail : v.bill cap a k = v.bill cap a (j+n) + v.toll v.south := by
    have s : j+n < N := by linarith
    have ra : v.Ready (j+n) a := ready_weave mx hx hy l jm.le
    rw [show k = j+n+1 by unfold k; ring,v.bill_step cap la (add_nonneg l pn) s,
      ra.above (by linarith)]
  rw [tail] at e
  change v.bill cap b k ≤ₐ[_] v.bill cap a _ + _
  trop only [e,v.toll_nonneg (c (k+1)),v.toll_tight v.tight_south]

theorem bill_merge :
    v.bill cap (v.merge mx x y) (m+n) ≤ₐ[H.res G.v] v.bill cap x m + v.bill cap y n := by
  have lx : Legal x := hx.leg; have ly : Legal y := hy.leg
  have e := descendZ v.fine mx
    (fun j => v.bill cap (v.weave mx x y j) (j+n) - v.bill cap x j) (by
      intro j lo hi
      rw [v.bill_step cap lx lo (by linarith)]
      trop only [bill_weave cap mx hx hy pn size lo hi])
  rw [weave_zero mx hx hy, zero_add, v.bill_zero cap lx] at e
  unfold merge; trop only [e]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
