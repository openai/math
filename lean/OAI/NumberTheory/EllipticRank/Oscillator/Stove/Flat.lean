module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Pan
public import OAI.NumberTheory.RankCircuits.Ramp.Echo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt
variable {A : Arena topS} {V : A.Obj}

theorem dip_tail (a b c d : V.Pt) (t) :
    (a.tail c t - b.tail d t)^2 ≤ 4*dip a b c d := by
  have n (x y : V.Pt) := tail_sum x y t
  simp_rw [d_shift_sq] at n
  have s := n (mid a b) (mid c d)
  rw [tr_seg _ _ (by cash) (by cash),tr_seg _ _ (by cash) (by cash)] at s
  have e (x y z w : V.Pt) (u) := pow_le_pow_left₀ (tail_nonneg (mid x y) (mid z w) _)
    (tail_seg x z y w u (by cash) (by cash)) 2
  unfold dip
  linarith only [s,n a c,n b d,e a b c d t,e c d a b (-t),
    sq_nonneg (c.tail a (-t) - d.tail b (-t))]

variable {a b c d : V.Pt}

@[trop_unfold] abbrev stoveS := QS 940

theorem warp_dip (w : stoveS.Tiny (warp a b c d).val)
    (m : stoveS.Mod (a.d c).val) :
    stoveS.Tiny (dip a b c d).val := by
  have h := warp_mid a b c d
  let s := (mid a b).d (mid c d)
  have h' : stoveS.Tiny (s - a.d c).val ∧ stoveS.Tiny (s - b.d d).val := by unfold s; rtrop
  unfold dip; change stoveS.Tiny (_ - s^2).val
  rtrop +ring [(s - a.d c)*(s + a.d c), (s - b.d d)*(s + b.d d)]

theorem warp_echo (w : stoveS.Tiny (warp a b c d).val)
    (m : stoveS.Mod (a.d c).val) :
    Echo stoveS a c b d := by
  have h := warp_dip w m
  refine ⟨?_,fun t => ?_,fun t => ?_⟩
  · unfold AlmostEq; rw [sq_sub_sq]
    rtrop [warp_col a b c d]
  · rtrop [dip_tail a b c d t]
  · have e := dip_tail c d a b t
    rw [show dip c d a b = dip a b c d by simp [dip,d_comm]] at e
    rtrop

/-- Four echoing points, with approximate diagonal variance identity. -/
structure Plotter (g : Scale) (a b c d : V.Pt) : Prop where
  col : Echo g a c b d
  row : Echo g a b c d
  gap : g.Tiny (warp a b c d).val

theorem plotter (h : stoveS.Tiny (dip a b c d).val)
    (x : stoveS.Mod (a.d c).val) (y : stoveS.Mod (a.d b).val) :
    Plotter stoveS a b c d := by
  have g : stoveS.Tiny (warp a b c d).val := by
    rtrop [warp_le a b c d,warp_nonneg a b c d]
  exact ⟨warp_echo g x,warp_echo (by rwa [warp_swap]) y,g⟩

variable {g : Scale}

theorem Plotter.diagonal (p : Plotter g a b c d) :
    (a.d d).val^2 + (b.d c).val^2 =ₐ[g.v] 2*((a.d b).val^2 + (a.d c).val^2) := by
  have h := p.gap; unfold warp at h
  rtrop [p.row.dsq,p.col.dsq]

theorem Plotter.weaken (p : Plotter g a b c d) {h : Scale} (e : h ≤ g) :
    Plotter h a b c d :=
  ⟨p.col.weaken e,p.row.weaken e,by trop [p.gap]⟩

theorem Plotter.near {a' b' c' d' : V.Pt}
    (p : Plotter g a b c d)
    (aa : a.Near g a') (bb : b.Near g b') (cc : c.Near g c') (dd : d.Near g d')
    (ab : g.Mod (a.d b).val) (ac : g.Mod (a.d c).val) :
    Plotter g a' b' c' d' := by
  have bd : g.Mod (b.d d).val := by trop [p.col.dsq]
  have cd : g.Mod (c.d d).val := by trop [p.row.dsq]
  refine ⟨(Echo.near aa cc ac).symm.trans (p.col.trans (Echo.near bb dd bd)),
    (Echo.near aa bb ab).symm.trans (p.row.trans (Echo.near cc dd cd)),?_⟩

  have ad : g.Mod (a.d d).val := by trop [p.diagonal]
  have bc : g.Mod (b.d c).val := by trop [p.diagonal]
  have h := p.gap; unfold warp at h ⊢
  rtrop only [h,aa.d_sq bb ab,aa.d_sq cc ac,aa.d_sq dd ad,bb.d_sq cc bc,
    bb.d_sq dd bd,cc.d_sq dd cd]
