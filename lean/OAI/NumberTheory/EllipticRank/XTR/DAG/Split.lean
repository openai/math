module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.MergeBill
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Decode
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {m : ℤˢ} (mx : FitsZ G m)

def roundMerge (x y : ℤˢ → V.Sector) (b k : ℤˢ) := v.merge mx x y (k+k-b)
@[legal] theorem legal_roundMerge : Legal (@roundMerge G H D κ C κ₂ E V O v) := by
  unfold roundMerge; legal

variable {v} {x y : ℤˢ → V.Sector} {b : ℤˢ}

theorem ready_round (rx : v.Ready m x) (ry : v.Ready m y)
    (h : b = 0 ∨ b = 1) : v.Ready m (v.roundMerge mx x y b) where
  leg := by have lx : Legal x := rx.leg; have ly : Legal y := ry.leg; legal
  anti _ _ e := (ready_merge mx rx ry).anti (by linarith)
  below e := (ready_merge mx rx ry).below (by standardize with h e; omega)
  above e := (ready_merge mx rx ry).above (by standardize with h e; omega)

theorem bill_round (rx : v.Ready m x) (ry : v.Ready m y) (h : b = 0 ∨ b = 1) :
    let cap := mx.add mx
    v.bill cap (v.roundMerge mx x y b) m + v.bill cap (v.roundMerge mx x y (1-b)) m ≤ₐ[H.res G.v]
      v.bill cap x m + v.bill cap y m := by
  have lx : Legal x := rx.leg; have ly : Legal y := ry.leg
  let cap := mx.add mx
  let z := v.merge mx x y
  let r i := v.roundMerge mx x y i
  have lz : Legal z := by legal
  have lr : Legal r := by legal
  have e := descendZ v.fine mx
    (fun j => v.bill cap (r b) j + v.bill cap (r (1-b)) j - v.bill cap z (j+j)) (by
      intro j l u
      have lo : 0 ≤ j+j := add_nonneg l l
      have ju : j < m+m := by linarith
      have hi : j+j+1 < m+m := by standardize with u; omega
      rw [v.bill_step cap (by legal) l ju, v.bill_step cap (by legal) l ju,
          show j+1+(j+1) = j+j+1+1 by ring,
          v.bill_step cap lz (by linarith) hi, v.bill_step cap lz lo (by linarith)]
      have rr i : r i (j+1) = z (j+j+1+1-i) := by
        rw [show j+j+1+1 = j+1+(j+1) by ring]; rfl
      rw [rr,rr]
      rcases h with rfl|rfl <;> simp only [sub_zero,sub_self,add_sub_cancel_right] <;> trop)
  rw [v.bill_zero cap (by legal),v.bill_zero cap (by legal),add_zero,add_zero,v.bill_zero cap lz] at e
  change v.bill cap (r b) m + v.bill cap (r (1-b)) m ≤ₐ[_] _
  have u : v.bill cap z (m+m) ≤ₐ[H.res G.v] _ := bill_merge cap mx rx ry mx.nn le_rfl
  trop only [u,e]

theorem near_round {a} {X Y Z : O.Flag}
    (rx : v.Reads x m a X) (ry : v.Reads y m a Y) (h : b = 0 ∨ b = 1)
    (rz : v.Reads (v.roundMerge mx x y b) m a Z) :
    Z.d (X.mid Y) ≤ O.dim.sqrt := by
  let c : ℝˢ := b/2
  have p : 0 ≤ c ∧ c ≤ 1 := by unfold c; rcases h with rfl|rfl <;> norm_num
  have mc : G.Mod c := by trop
  let M := X.mid Y
  have eq : Z = (M.shift c mc).zfloor := by
    refine rz.box.integral.ext (Flag.integral_zfloor _) (fun t => ?_)
    obtain ⟨i,rfl⟩ : ∃ i, t = a+i := ⟨t-a,by ring⟩
    rw [←rz.cut, roundMerge,(rx.merge ry mx).cut,Flag.cut_zfloor,hceil_coe,Flag.cut_shift]
    unfold M Flag.mid c; rw [Flag.cut_scale (by norm_num)]
    push_cast
    congr 1; ring
  rw [eq]
  obtain ⟨F,x,_⟩ := M.ordered_frame
  have bd i : |(x.shift c mc).zfloor.val i - x.val i| ≤ 1 := by
    simp
    generalize x.val i = t; generalize c = u at *
    standardize with p; rw [abs_le]
    constructor <;> linarith only [p,Int.floor_le (t+u),Int.lt_floor_add_one (t+u)]
  have e := (x.shift c mc).zfloor.d_sq_bound x 1 G.mod_one bd
  change _ ≤ O.dim.sqrt
  apply le_of_sq_le_sq _ (O.dim.sqrt_props.1)
  rw [O.dim.sqrt_props.2]
  exact le_trans (by simpa using e) (le_max_left ..)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
