module
public import OAI.NumberTheory.RankCircuits.Ramp.Parallel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth Arena.Pt

set_option synthInstance.maxSize 4096

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {u v x y : V.Pt}

def Poles (u v : V.Pt) : Prop := u + v = 0

/-- Splitting along an opposite pair: `x` sees `u,v`
linearly (pairings sum to zero). Can add `u` to it then undo with `v`. -/
structure Split (u v x : V.Pt) : Prop where
  poles : Poles u v
  score : x.pair u + x.pair v = 0

@[symm] theorem Poles.symm (h : Poles u v) : Poles v u := (add_comm_pt ..).trans h

theorem Poles.nonpos (h : Poles u v) (x : V.Pt) : x.pair u + x.pair v ≤ 0 :=
  (pair_superadd_right ..).trans (by rw [h]; simp)

theorem Poles.split (h : Poles u v) (b : 0 ≤ x.pair u + x.pair v) : Split u v x :=
  ⟨h,le_antisymm (h.nonpos x) b⟩

theorem Poles.left (h : Poles u v) : Split u v u := by
  have a := norm_add_sq u v
  rw [h] at a
  apply h.split
  cash [h.nonpos v, pair_comm v u,pair_self u,pair_self v]

theorem Split.flip (h : Split u v x) : Split v u x :=
  ⟨h.poles.symm, (add_comm ..).trans h.score⟩

theorem Poles.right (h : Poles u v) : Split u v v := h.symm.left.flip

theorem Split.smul (h : Split u v x) (a : g.R) : Split u v (a • x) :=
  ⟨h.poles, by rw [smul_pair, smul_pair,← mul_add,h.score,mul_zero]⟩

theorem Split.add (h : Split u v x) (k : Split u v y) : Split u v (x+y) :=
  h.poles.split (by cash [pair_superadd x y u,pair_superadd x y v,h.score,k.score])

theorem Split.add_pair (h : Split u v x) (k : Split u v y) :
    (x+y).pair u = x.pair u + y.pair u := by
  cash [pair_superadd x y u,pair_superadd x y v,h.score,k.score,(h.add k).score]

theorem Split.undo (h : Split u v x) : x + u + v = x := by
  have a := norm_add_sq u v
  rw [h.poles] at a
  rw [← d_eq_zero,← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [d_sq,norm_add_sq,norm_add_sq,
    h.flip.add_pair h.poles.left.flip]
  simp at a
  cash [pair_superadd (x+u) v x,pair_superadd x u x,pair_comm v x,pair_comm u x,pair_self x,h.score]

theorem Split.tr_pair (h : Split u v x) (k : Split u v y) :
    (x+u).pair y = x.pair y + u.pair y := by
  have r := pair_superadd (x+u) v y
  rw [h.undo] at r
  cash [pair_superadd x u y,pair_comm v y,pair_comm u y,k.score]

theorem Split.assoc (h : Split u v x) (k : Split u v y) : x + (y + u) = x + y + u := by
  rw [← d_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [d_sq,norm_add_sq,norm_add_sq,pair_comm x,k.tr_pair h,norm_add_sq,
    norm_add_sq,h.add_pair k,pair_comm (x+(y+u)),(h.add k).tr_pair (h.add (k.add h.poles.left))]
  rw [pair_comm u (x+(y+u)),h.add_pair (k.add h.poles.left),k.add_pair h.poles.left]
  have a := pair_superadd x (y+u) (x+y)
  rw [k.tr_pair (h.add k),pair_comm u (x+y),pair_comm _ (x+y)] at a
  rw [pair_comm (x+(y+u)) (x+y),pair_comm (x+y) x] at a
  cash [pair_superadd_right x x y,pair_superadd_right y x y,pair_self x,pair_self y,
    pair_self u,pair_comm x y,pair_comm x u,pair_comm y u,h.add_pair k]

theorem Split.scale (h : Split u v x) (a : g.R) : Split (a•u) (a•v) x := by
  constructor
  · rw [Poles,← smul_add_pt,h.poles]; simp
  · rw [pair_smul,pair_smul,← mul_add,h.score,mul_zero]

theorem Split.d_tr (h : Split u v x) (k : Split u v y) :
    (x+u).d (y+u) = x.d y :=
  le_antisymm (d_add_right ..) (by
    simpa only [h.undo,k.undo] using d_add_right (x+u) (y+u) v)

/-- Translation and addition commute across segments when the
translations are compatible signed directions. -/
theorem Split.grid {r s : V.Pt}
    (hx : Split u v x) (hy : Split u v y)
    (kx : Split r s x) (ky : Split r s y)
    (ku : Split r s u) :
    (x+u) + (y+r) = x+y + (u+r) := by
  rw [kx.add ku |>.assoc ky, add_comm_pt (x+u), hy.assoc hx,
    (kx.add ky).assoc ku, add_comm_pt x y]

theorem Split.seg_grid {r s : V.Pt}
    (hx : Split u v x) (hy : Split u v y)
    (kx : Split r s x) (ky : Split r s y)
    (ku : Split r s u) {a : g.R} (p : 0 ≤ a) (q : a ≤ 1) :
    (x+u).seg (y+r) a = x.seg y a + u.seg r a := by
  rw [seg_eq _ _ p q,seg_eq _ _ p q,seg_eq _ _ p q,smul_add_pt,smul_add_pt]
  exact Split.grid ((hx.scale _).smul _) ((hy.scale _).smul _)
    ((kx.scale _).smul _) ((ky.scale _).smul _) ((ku.scale _).smul _)

theorem Split.d_offset {r s : V.Pt}
    (hx : Split u v x) (kx : Split r s x) (hr : Split u v r) :
    (x+u).d (x+r) = u.d r := by
  have h : (x+u).d (x+r)^2 = u.d r^2 := by
    rw [d_sq,norm_add_sq,norm_add_sq,hx.tr_pair (hx.add hr),pair_comm x (x+r),kx.tr_pair kx,
      pair_comm u (x+r),hx.add_pair hr,d_sq,pair_self,pair_comm r x,pair_comm r u]
    ring
  cash [d_nonneg (x+u) (x+r),d_nonneg u r]

theorem Split.tail_offset {r s : V.Pt}
    (hx : Split u v x) (kx : Split r s x) (hr : Split u v r) (a) :
    (x+u).tail (x+r) a = u.tail r a := by
  have h := tail_translation u r x a
  rw [add_comm_pt u,add_comm_pt r,hx.d_offset kx hr] at h
  cash
