module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Tree

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt
variable {A : Arena topS} {V : A.Obj}

abbrev mid (x y : V.Pt) := x.seg y (1/2)

theorem mid_comm (x y : V.Pt) : mid x y = mid y x := by
  rw [mid,mid,seg_comm]; congr 1; ring

theorem mid_sq (x y z : V.Pt) :
    (mid x y).d z ^ 2 ≤ (x.d z^2 + y.d z^2)/2 - x.d y^2/4 := by
  exact (d_seg_sq _ _ _ (by cash) (by cash)).trans (by cash)

theorem mid_start (x y : V.Pt) : x.d (mid x y) = x.d y / 2 := by
  rw [d_comm,d_seg_start _ _ (by cash) (by cash)]; ring

theorem mid_end (x y : V.Pt) : (mid x y).d y = x.d y / 2 := by
  rw [d_seg_end _ _ (by cash) (by cash)]; ring

theorem mid_share (x y z : V.Pt) : (mid x y).d (mid x z) ≤ y.d z / 2 :=
  (d_seg_diag _ _ _ _ (by cash) (by cash)).trans (by rw [d_self]; cash)

variable (a b c d : V.Pt)

/-- Quadrilateral CAT(0) gap, with diagonals a-d and b-c. -/
def warp := a.d b^2 + a.d c^2 + b.d d^2 + c.d d^2 - a.d d^2 - b.d c^2

theorem warp_swap : warp a b c d = warp a c b d := by
  unfold warp; rw [d_comm b c]; ring

theorem warp_row : (a.d b - c.d d)^2 ≤ warp a b c d := by
  unfold warp
  linarith only [d_quad a b c d]

theorem warp_col : (a.d c - b.d d)^2 ≤ warp a b c d := by
  rw [warp_swap]
  exact warp_row ..

theorem warp_nonneg : 0 ≤ warp a b c d :=
  le_trans (sq_nonneg _) (warp_row ..)

/-- Split both rows. -/
theorem warp_mid :
    ((mid a b).d (mid c d) - a.d c)^2 +
      ((mid a b).d (mid c d) - b.d d)^2 ≤ warp a b c d := by
  have e :
      warp a (mid a b) c (mid c d) +
      warp a (mid a b) (mid c d) d +
      warp (mid a b) b c (mid c d) +
      warp (mid a b) b (mid c d) d = warp a b c d := by
    unfold warp
    simp only [mid_start,mid_end]
    ring
  rw [← e]
  linarith only [warp_col a (mid a b) c (mid c d),
    warp_nonneg a (mid a b) (mid c d) d,warp_nonneg (mid a b) b c (mid c d),
    warp_col (mid a b) b (mid c d) d]

/-- Contraction of mean squared distance between rows. -/
def dip := (a.d c^2 + b.d d^2)/2 - (mid a b).d (mid c d)^2

theorem warp_le : warp a b c d ≤ 4*dip a b c d := by
  unfold warp dip
  have x := mid_sq a b (mid c d)
  have y := mid_sq c d a
  have z := mid_sq c d b
  simp only [d_comm] at x y z ⊢
  linarith only [x,y,z]

theorem dip_nonneg : 0 ≤ dip a b c d := by cash [warp_le a b c d,warp_nonneg a b c d]

theorem dip_center :
    (mid (mid a b) (mid c d)).d (mid a d)^2 ≤ dip a b c d / 4 := by
  have h : (mid a b).d (mid a d) ≤ b.d d / 2 := mid_share ..
  have k : (mid c d).d (mid a d) ≤ a.d c / 2 := by
    rw [mid_comm c,mid_comm a,d_comm a c]; apply mid_share
  unfold dip
  linarith only [mid_sq (mid a b) (mid c d) (mid a d),
    pow_le_pow_left₀ (d_nonneg ..) h 2,pow_le_pow_left₀ (d_nonneg ..) k 2]
