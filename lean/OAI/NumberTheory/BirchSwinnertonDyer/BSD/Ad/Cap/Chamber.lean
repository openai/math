module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cap.Controls

/-! CAT preliminaries and two-label rigidity on the interval chamber. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Flat H H.Row _root_.Filter Filter Topology
open scoped Classical


open scoped _root_.Matrix
open Long
namespace Cap

open Fan Mat CAT
variable {a : Ambient} {e : Env}
variable {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]

def D2 {X : Type*} [MetricSpace X] (x y : X) := dist x y ^ 2

section
variable {X : Type*} [MetricSpace X] {x y z w : X}

theorem dflip (x y : X) : D2 x y = D2 y x := by rw [D2,dist_comm]; rfl

@[simp] theorem dself (x : X) : D2 x x = 0 := by simp [D2]

def Half (x y z : X) := IsMix (1/2) x y z

theorem half (h : 4 * D2 x z ≤ D2 x y) (k : 4 * D2 z y ≤ D2 x y) :
    Half x y z := by
  unfold D2 at *
  exact ⟨(sq_le_sq₀ dist_nonneg (by positivity)).mp (by linarith),
    (sq_le_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).mp (by linarith)⟩

theorem Half.map {Y : Type*} [MetricSpace Y] (h : Half x y z)
    (f : X → Y) (g : ∀ x y, D2 (f x) (f y) = D2 x y) :
    Half (f x) (f y) (f z) := by
  have hd x y := (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (g x y)
  simpa [Half,IsMix,hd] using h

variable [CAT0 X]

theorem Half.eq_mid (h : Half x y z) : z = mid x y :=
  IsMix.eq_mix h in_half

theorem quad_d2 (x y z w : X) :
    D2 x z + D2 y w ≤ D2 x y + D2 y z + D2 z w + D2 w x := by
  unfold D2
  linarith [quad_strong x y z w,sq_nonneg (dist (mid x z) (mid y w))]

theorem rigid_d2 (h : D2 x y + D2 y z + D2 z w + D2 w x ≤ D2 x z + D2 y w) :
    D2 x y = D2 z w := by
  unfold D2 at *
  have e : mid x z = mid y w := by
    rw [← dist_eq_zero,← sq_eq_zero_iff]
    linarith [quad_strong x y z w,sq_nonneg (dist (mid x z) (mid y w))]
  have a := dist_mid_sq_le x y w
  have b := dist_mid_sq_le y x z
  have c := dist_mid_sq_le z y w
  have d := dist_mid_sq_le w x z
  rw [← e,dist_mid_left,dist_comm x w] at a
  rw [e,dist_mid_left,dist_comm y x] at b
  rw [← e,dist_comm z,dist_mid_right,dist_comm z y] at c
  rw [e,dist_comm w,dist_mid_right,dist_comm w z] at d
  linarith
end

section
variable {x y z w : Axon e A} (b : Axon e B)

@[simp] theorem dAct (x y : Axon e A) (g : Gate e A B) :
    D2 (x.act g) (y.act g) = D2 x y := by simp [D2]

@[simp] theorem dPerm (x y : Axon e A) (σ : Reindex A B) :
    D2 (σ ◂ₛ x) (σ ◂ₛ y) = D2 x y := dAct ..

@[simp] theorem dLeft (x y : Axon e A) :
    D2 (b ⊗ₛ x) (b ⊗ₛ y) = D2 x y := by simp [D2]

@[simp] theorem dRight (x y : Axon e A) :
    D2 (x ⊗ₛ b) (y ⊗ₛ b) = D2 x y := by simp [D2]

theorem Half.act (h : Half x y z) (g : Gate e A B) :
    Half (x.act g) (y.act g) (z.act g) := h.map (fun t => t.act g) (by simp)

theorem Half.left (h : Half x y z) :
    Half (b ⊗ₛ x) (b ⊗ₛ y) (b ⊗ₛ z) := h.map _ (by simp)

theorem Half.right (h : Half x y z) :
    Half (x ⊗ₛ b) (y ⊗ₛ b) (z ⊗ₛ b) := h.map (fun t => t ⊗ₛ b) (by simp)

theorem Half.val (h : Half x y z) : Half x.val y.val z.val := h

theorem Half.cn (h : Half x y z) (w : Axon e A) :
    D2 w z ≤ (D2 w x + D2 w y) / 2 - D2 x y / 4 := by
  have t := dist_mid_sq_le w.val x.val y.val
  rw [← h.val.eq_mid] at t
  exact t

theorem quad (x y z w : Axon e A) :
    D2 x z + D2 y w ≤ D2 x y + D2 y z + D2 z w + D2 w x :=
  quad_d2 x.val y.val z.val w.val

theorem rigid (h : D2 x y + D2 y z + D2 z w + D2 w x ≤ D2 x z + D2 y w) :
    D2 x y = D2 z w :=
  rigid_d2 (x:=x.val) (y:=y.val) (z:=z.val) (w:=w.val) h

end

def duo {l u : ℝ} (_h : l ≤ u) := Fan.pair l u

@[simp] theorem duo_lo {l u} (h : l ≤ u) : (duo h).lo = l := min_eq_left h
@[simp] theorem duo_hi {l u} (h : l ≤ u) : (duo h).hi = u := max_eq_right h

structure Center (P Q R : Fan) : Prop where
  lo : R.lo = (P.lo+Q.lo)/2
  hi : R.hi = (P.hi+Q.hi)/2

theorem center (P Q : Fan) : ∃ R, Center P Q R :=
  ⟨duo (by linarith [P.le,Q.le] : (P.lo+Q.lo)/2 ≤ (P.hi+Q.hi)/2),
    duo_lo _,duo_hi _⟩

variable (ha : a.Rated A) {P Q M : Fan}

theorem dcap (P Q) : D2 (cap ha P) (cap ha Q) = P.sep Q (a.rate A) :=
  dist_cap ha P Q

theorem Center.half (h : Center P Q M) : Half (cap ha P) (cap ha Q) (cap ha M) := by
  apply Cap.half <;> rw [dcap,dcap,sep,sep,h.lo,h.hi] <;> exact le_of_eq (by ring)

theorem Center.sep (h : Center P Q M) (R : Fan) (r : ℝ) :
    R.sep M r = (R.sep P r + R.sep Q r)/2 - P.sep Q r/4 := by
  simp only [Fan.sep,h.lo,h.hi]
  ring

/-- Pythagorean defect of the pair of pairs (P,Q) and (R,S). -/
def err (ha : a.Rated A) (P Q R S : Fan) :=
  D2 (cap ha P ⊗ₛ cap ha Q) (cap ha R ⊗ₛ cap ha S) -
    D2 (cap ha P) (cap ha R) - D2 (cap ha Q) (cap ha S)

theorem err_flip (P Q R S) :
    err ha P Q R S = err ha R S P Q := by simp [err,dflip]

theorem err_swap (P Q R S) :
    err ha P Q R S = err ha Q P S R := by
  rw [err,err,← dPerm _ _ (.swap _ _),Axon.swap,Axon.swap]; ring

theorem err_diag (P Q) : err ha P P Q Q = 0 := by
  rw [err,ten_cap,ten_cap,dcap,dcap,Place.rate_mul ha ha,sep,sep]; ring

theorem err_self (P Q R) : err ha P Q R Q = 0 := by simp [err]

theorem Center.err_le (h : Center P Q M) (R S T) :
    Cap.err ha R S T M ≤ (Cap.err ha R S T P + Cap.err ha R S T Q)/2 := by
  have k := ((h.half ha).left (cap ha T)).cn (cap ha R ⊗ₛ cap ha S)
  rw [dLeft,dcap] at k
  simp only [err,dcap,h.sep]
  linarith

theorem err_skew (P Q R S) : err ha P Q R S = - err ha P S R Q := by
  apply le_antisymm
  · have k := quad (cap ha P ⊗ₛ cap ha Q) (cap ha P ⊗ₛ cap ha S)
      (cap ha R ⊗ₛ cap ha S) (cap ha R ⊗ₛ cap ha Q)
    simp only [dLeft,dRight,dflip] at k
    simp only [err,dflip]
    linarith
  obtain ⟨T,h⟩ := center Q S
  have k := h.err_le ha R T P
  rw [err_self,err_flip ha R T P Q,err_flip ha R T P S] at k
  have d := h.err_le ha P Q R
  have e := h.err_le ha P S R
  rw [err_self] at d e
  linarith

theorem err_skew' (P Q R S) : err ha P Q R S = - err ha R Q P S := by
  rw [err_skew,err_flip]

theorem Center.err_last (h : Center P Q M) (R S T) :
    err ha R S T M = (err ha R S T P + err ha R S T Q)/2 := by
  refine (h.err_le ha ..).antisymm ?_
  linarith [err_skew' ha R S T M,err_skew' ha R S T P,err_skew' ha R S T Q,
    h.err_le ha T S R]

theorem Center.err_first (h : Center P Q M) (R S T) :
    err ha R S M T = (err ha R S P T + err ha R S Q T)/2 := by
  rw [err_swap,h.err_last,err_swap ha S R T P,err_swap ha S R T Q]

theorem err_polar (P Q R) : err ha P Q R R = 0 := by
  rw [err_flip]
  obtain ⟨M,h⟩ := center P Q
  have k := err_diag ha R M
  rw [h.err_first,h.err_last,h.err_last,err_diag,err_diag,err_swap] at k
  linarith [err_swap ha R R P Q]

theorem err_center {R X Y} (h : Center P R X) (k : Center Q R Y) :
    err ha P Q X Y = 0 := by
  rw [h.err_first,err_swap,err_self,k.err_last,err_self,err_polar]; norm_num

theorem err_cross (P Q) : err ha P Q Q P = 0 := by
  rw [err_skew,err_diag,neg_zero]

theorem dist_of_err {R S} (h : err ha P Q R S = 0) :
    D2 (cap ha P ⊗ₛ cap ha Q) (cap ha R ⊗ₛ cap ha S) =
      P.sep R (a.rate A) + Q.sep S (a.rate A) := by
  rw [err,dcap,dcap] at h; linarith

end Cap
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
