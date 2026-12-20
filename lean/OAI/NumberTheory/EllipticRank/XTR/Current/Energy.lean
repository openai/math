module
public import OAI.NumberTheory.EllipticRank.XTR.Metric
public import OAI.NumberTheory.EllipticRank.XTR.Current.Room
public import OAI.NumberTheory.EllipticRank.XTR.Stage

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Current
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM

def e (x y : V.Flag) := x.d y ^ 2
@[legal] theorem legal_e : Legal (@e G κ C) := by unfold e; legal
@[simp] theorem e_self (x : V.Flag) : e x x = 0 := by simp [e]
theorem e_comm (x y : V.Flag) : e x y = e y x := by unfold e; rw [Flag.d_comm]
theorem e_nonneg (x y : V.Flag) : 0 ≤ e x y := sq_nonneg _

theorem e_via (x y z : V.Flag) : e x z ≤ 2 * e x y + 2 * e y z := by
  unfold e
  refine (pow_le_pow_left₀ (x.d_nonneg z) (x.d_triangle y z) 2).trans ?_
  linarith only [sq_nonneg (x.d y - y.d z)]

variable (dim : V.dim = 1) {x y z w : V.Flag}
include dim

theorem e_unit (hx : x.Within 0 1) (hy : y.Within 0 1) : e x y ≤ 1 := by
  rw [← dim]; unfold e
  stage x y [hx,hy]
  intros
  simp
  trop

theorem perturb (hx : x.Within 0 1) (hy : y.Within 0 1) {ε : G.R}
    (h : x.d z + y.d w ≤ ε) :
    e x y ≤ e z w + 2*ε := by
  have a : x.d y ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    simpa [e] using e_unit dim hx hy
  unfold e
  have b : x.d y - z.d w ≤ ε := by
    linarith only [x.d_triangle z y, z.d_triangle w y, w.d_comm y, h]
  linarith only [mul_le_mul_of_nonneg_left b (x.d_nonneg y),
    mul_le_mul_of_nonneg_right a ((add_nonneg (x.d_nonneg z) (y.d_nonneg w)).trans h),
    sq_nonneg (x.d y - z.d w)]

theorem step_one (hx : x.Within 0 1) (hw : w.Within 0 1) {ε : G.R}
    (h : x.d (y.mid z) ≤ ε) :
    e x w ≤ (e y w + e z w)/2 - e y z/4 + 2*ε :=
  (perturb dim hx hw (by simpa using h)).trans
    (add_le_add_left (y.d_mid_sq z w) _)

omit dim
variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I]

/-- Mean square along a generator. -/
def cost (X : I → V.Flag) (g : HPerm I) := ravg fun i => e (X i) (X (g i))
@[legal] theorem legal_cost : Legal (@cost G κ C) := by unfold cost; legal

theorem variance_via {X Y : I → V.Flag} (lx : Legal X) (ly : Legal Y) :
    variance X ≤ 4 * variance Y + 6 * ravg (fun i => e (Y i) (X i)) := by
  let f i := e (Y i) (X i)
  have lf : Legal f := by legal
  change _ ≤ 4 * variance Y + 6 * ravg f
  rw [show 6 * ravg f = 2 * ravg f + 4 * ravg f by ring]
  conv_rhs =>
    rhs; rhs; rw [← ravg_const (I:=I) (4 * ravg f)]
  unfold variance
  focus_sum; intro i
  focus_sum; intro j
  change e (X i) (X j) ≤ 4 * e (Y i) (Y j) + _
  unfold f
  rw [e_comm (Y i) (X i)]
  trop only [e_via (X i) (Y i) (X j), e_via (Y i) (Y j) (X j)]

include dim
theorem variance_step {X Y : I → V.Flag} (lx : Legal X) (ly : Legal Y)
    (wx : ∀ i, (X i).Within 0 1) (wy : ∀ i, (Y i).Within 0 1)
    {ε : G.R} {g : HPerm I} (h : ∀ i, (Y i).d ((X i).mid (X (g i))) ≤ ε) :
    variance Y ≤ variance X - cost X g/2 + 4*ε := by
  let c := cost X g/4 - 2*ε
  have one (w : V.Flag) (m : w.Within 0 1) :
      ravg (fun i => e w (Y i)) ≤ ravg (fun i => e (X i) w) - c := by
    rw [show ravg (fun i => e (X i) w) = (ravg (fun i => e (X i) w) +
        ravg (fun i => e (X (g i)) w))/2 from by
      rw [ravg_equiv g (fun i => e (X i) w)]; ring]
    unfold c cost
    focus_sum; intro i
    rw [e_comm w, ← sub_add]
    exact step_one dim (wy i) m (h i)
  have A : variance Y ≤ ravg (fun i => ravg (fun j => e (X j) (Y i))) - c := by
    unfold variance; focus_sum; intro i; exact one _ (wy i)
  rw [ravg_swap _] at A
  have B : ravg (fun j => ravg (fun i => e (X j) (Y i))) ≤ variance X - c := by
    unfold variance
    rw [ravg_swap (fun i j => (X i).d (X j)^2)]
    focus_sum; intro j; exact one _ (wx j)
  unfold c at *
  linarith only [A,B]
