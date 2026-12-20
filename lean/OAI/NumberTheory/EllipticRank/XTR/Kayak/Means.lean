module
public import OAI.NumberTheory.EllipticRank.XTR.Current.Charge

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {x y z w : I → V.Flag}

def d2 (x y : I → V.Flag) := ravg fun i => e (x i) (y i)
@[legal] theorem legal_d2 : Legal (@d2 G κ C) := by unfold d2; legal

@[simp] theorem d2_self : d2 x x = 0 := by simp [d2]
theorem d2_sym (x y : I → V.Flag) : d2 x y = d2 y x := by
  unfold d2; congr 1; funext; rw [e_comm]

theorem d2_nn (lx : Legal x := by legal) (ly : Legal y := by legal) : 0 ≤ d2 x y := by
  unfold d2; focus_sum; intro; exact e_nonneg ..

theorem via (x y z : I → V.Flag)
    (lx : Legal x := by legal) (ly : Legal y := by legal) (lz : Legal z := by legal) :
    d2 x z ≤ 2*d2 x y + 2*d2 y z := by unfold d2; focus_sum; intro; exact e_via ..

theorem compose (x y : I → V.Flag) (p : HPerm I)
    (lx : Legal x := by legal) (ly : Legal y := by legal) :
    d2 (fun i => x (p i)) (fun i => y (p i)) = d2 x y :=
  ravg_equiv p (fun i => e (x i) (y i))

theorem cost_via (x y : I → V.Flag) (p : HPerm I)
    (lx : Legal x := by legal) (ly : Legal y := by legal) :
    cost x p ≤ 4*cost y p + 6*d2 x y := by
  change d2 x (fun i => x (p i)) ≤ 4*d2 y (fun i => y (p i)) + _
  have e := via y (fun i => y (p i)) (fun i => x (p i))
  rw [compose y x p,d2_sym y x] at e
  linarith only [via x y (fun i => x (p i)),e]

private theorem young {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {t a b p q : K} (ht : 0 < t) (l : a-b ≤ p+q) (r : b-a ≤ p+q) :
    |a^2-b^2| ≤ (a^2+b^2)/t + t * (p^2+q^2) := by
  have h := sq_le_sq' (show -(p+q) ≤ a-b by linarith) l
  rw [abs_le]
  constructor <;> field_simp
  · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      sq_nonneg (t*(a-b)+(a+b)), sq_nonneg (a-b),sq_nonneg (t*(p-q))]
  · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg t),
      sq_nonneg (t*(a-b)-(a+b)), sq_nonneg (a-b),sq_nonneg (t*(p-q))]

theorem via_soft {t : G.R} (ht : 0 < t) (x y z w : I → V.Flag)
    (lx : Legal x := by legal) (ly : Legal y := by legal)
    (lz : Legal z := by legal) (lw : Legal w := by legal) :
    |d2 x y - d2 z w| ≤ (d2 x y + d2 z w)/t + t * (d2 x z + d2 y w) := by
  have h i : |e (x i) (y i) - e (z i) (w i)| ≤ (e (x i) (y i) + e (z i) (w i))/t
      + t * (e (x i) (z i) + e (y i) (w i)) := by
    apply young ht
    · linarith only [(x i).d_triangle (z i) (y i),(z i).d_triangle (w i) (y i),(w i).d_comm (y i)]
    · linarith only [(z i).d_triangle (x i) (w i),(x i).d_triangle (y i) (w i),(z i).d_comm (x i)]
  unfold d2; rw [abs_le]; constructor
  · focus_sum; intro i; exact (abs_le.mp (h i)).1
  · focus_sum; intro i; exact (abs_le.mp (h i)).2

def gap (x y z w : I → V.Flag) :=
  d2 x y + d2 y z + d2 z w + d2 w x - d2 x z - d2 y w

@[legal] theorem legal_gap : Legal (@gap G κ C) := by unfold gap; legal

theorem gap_nn (lx : Legal x := by legal) (ly : Legal y := by legal)
    (lz : Legal z := by legal) (lw : Legal w := by legal) : 0 ≤ gap x y z w := by
  unfold gap d2; focus_sum; intro; exact Flag.quadGap_nonneg ..

theorem gap_step (dim : V.dim = 1) {ε : G.R} {a b : I → V.Flag}
    (ha : ∀ i, (a i).Within 0 1) (hb : ∀ i, (b i).Within 0 1)
    (ma : ∀ i, (a i).d ((x i).mid (w i)) ≤ ε)
    (mb : ∀ i, (b i).d ((y i).mid (z i)) ≤ ε)
    (la : Legal a := by legal) (lb : Legal b := by legal)
    (lx : Legal x := by legal) (ly : Legal y := by legal)
    (lz : Legal z := by legal) (lw : Legal w := by legal) :
    d2 a b ≤ (d2 x y + d2 w z)/2 - gap x y z w/4 + 4*ε := by
  unfold gap d2
  focus_sum; intro i
  have k := perturb dim (ha i) (hb i) (add_le_add (ma i) (mb i))
  have m := (x i).d_mid_quad (y i) (w i) (z i)
  unfold Flag.quadGap at m
  rw [(z i).d_comm (x i)] at m
  unfold e at *
  rw [(z i).d_comm (w i),(w i).d_comm (x i)]
  linarith only [k,m]
