module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Roller
public import OAI.NumberTheory.Langlands.BlochKato.SR.Barrier
import OAI.NumberTheory.Langlands.BlochKato.SR.Grows.Growth
import OAI.NumberTheory.Langlands.Concave.MoreauEnvelope

/-! # Crude station bounds and ceilings for recurrence -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Real Filter
namespace Strip

def noon (n : ℝ) := Real.exp ((1/10)*n)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Ground}
  {p : Ports ι G} {T : Strip} {n : ℝ}

namespace Train

def stop (t : T.Train p n) (hn : 0 < n) (j l : ℕ) (r : ℝ) : Station T.D where
  a := Real.exp (-(l:ℝ)*n)
  b := 1/n^2
  x := t.a j r
  ha := Real.exp_pos _
  hb := by positivity

def debt (t : T.Train p n) (j l : ℕ) (r : ℝ) :=
  noon n - p.H (t.y j) (Real.exp (-(l:ℝ)*n)) (-2*r)

structure Roof (t : T.Train p n) (hn : 0 < n) (k : ℕ) : Prop where
  crude (j : ℕ) (l r) : (j:ℝ) ≤ n^3 → Barrier.Lane k n l r →
    t.debt j l r ≤ Real.exp (2*k*n)
  ceiling (j : ℕ) (l r) : (j:ℝ) ≤ n^3 → Barrier.Lane k n l r →
    (t.stop hn j l r).Ceiling (noon n)

lemma debt_eq (t : T.Train p n) (hn : 0 < n) (j l : ℕ) (r) :
    t.debt j l r = (t.stop hn j l r).debt (noon n) := by
  rw [debt, t.link j r (Real.exp_pos _)]
  rfl

lemma q_eq (t : T.Train p n) (hn : 0 < n) (j l : ℕ) (r) :
    (t.stop hn j l r).q = t.a (j+1) r :=
  t.step j r

lemma next_eq (t : T.Train p n) (hn : 0 < n) (j l : ℕ) (r) :
    t.debt (j+1) l r = (t.stop hn j l r).new (noon n) := by
  rw [Station.new, q_eq, t.debt_eq hn]
  rfl

lemma ice (t : T.Train p n) (hn : 10 ≤ n) (j l : ℕ) {r}
    (hr : 16*n ≤ r) (cold : (l:ℝ)*n ≤ r) :
    t.debt j l r ≤ Real.exp (n/5) := by
  rw [debt, t.link _ _ (Real.exp_pos _)]
  have lb := t.cold j hr
  rw [t.link _ _ (Real.exp_pos _)] at lb
  have a := T.D.d.h.M_mono (Real.exp_pos (-r))
    (Real.exp_le_exp.mpr (show -r ≤ -(l:ℝ)*n by linarith)) (t.a j r)
  rw [show n/5 = (1/10)*n+(1/10)*n by ring, Real.exp_add]
  have h : 2 ≤ noon n := by unfold noon; linarith [Real.add_one_le_exp ((1/10)*n)]
  change _ ≤ noon n * noon n
  nlinarith

end Train

section
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X]

private lemma cold_prox (f : Concave X) (o : X) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (x : X) :
    dist o (f.prox s x) ≤ dist o x + dist o (f.prox 1 o) := by
  rw [add_comm]
  refine (dist_triangle _ (f.prox s o) _).trans (add_le_add ?_ (f.dist_prox hs o x))
  rcases hs'.eq_or_lt with rfl|lt
  · exact le_rfl
  suffices halfDist o (f.prox s o) ≤ halfDist o (f.prox 1 o) by
    unfold halfDist at this
    exact le_of_sq_le_sq (by linarith) dist_nonneg
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linear_combination half_test f hs o (f.prox_mem one_pos o) + half_prox_eq f hs o +
    s * half_test f one_pos o (f.prox_mem hs o) + s * half_prox_eq f one_pos o

end

variable (T) (p)

theorem roof {k : ℕ} (hk : 8 ≤ (k : ℝ)) :
    ∀ᶠ n in atTop, ∀ (t : T.Train p n) (hn : 0 < n), t.Roof hn k := by
  let y := T.D.d.h.prox 1 T.o
  let dy := dist T.o y
  let dq := dist T.o (T.D.d.v.prox 1 T.o)
  let W n := T.C*n + n^3*dq + √T.M * (2*k*n)
  obtain ⟨L,hL,bh⟩ := T.D.d.h.growth T.o
  have gw : Grows W 0 := by
    have cube : Grows (fun n => n^3) 0 := by
      simpa only [pow_succ (n := 2), add_zero] using Grows.arg.sq.mul Grows.arg
    exact (((Grows.arg.scale_left T.C).add (cube.scale dq)).add
      ((Grows.arg.scale_left (2*k)).scale_left (√T.M))).mono (by simp)
  have b₁ := ((Grows.c 1).add
      (((gw.scale_left 9).add (.c (2*dy))).add (.c (2*dq)))).scale_left L
  have b₂ := ((Grows.e (1/10)).add (.c (-T.D.d.h y))).add
    ((Grows.e k).mul ((gw.add (.c dy)).sq.div_const 2))
  filter_upwards [eventually_ge_atTop 1, b₁.bound (b := 1/10) (by norm_num),
    b₂.bound (b := 2*k) (by simp only [max_lt_iff, max_self]; constructor; constructor <;> linarith; linarith)]
    with n n1 h₁ h₂ t hn
  have bpos : 0 < 1/n^2 := by positivity
  have ble : 1/n^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ n1)
  have start (j : ℕ) : dist T.o (t.a j 0) ≤ T.C*n + j*dq := by
    induction j with
    | zero => simpa [dist_comm] using t.start
    | succ j ih =>
      rw [← t.step]
      apply (cold_prox _ _ bpos ble _).trans
      change _ + dq ≤ _
      rw [Nat.cast_succ]
      linarith
  have here {j : ℕ} (hj : (j:ℝ) ≤ n^3) {l r} (lane : Barrier.Lane k n l r) :
      dist T.o (t.stop hn j l r).x ≤ W n := by
    change dist T.o (t.a j r) ≤ _
    refine (dist_triangle _ (t.a j 0) _).trans (add_le_add ((start j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hj dist_nonneg))) ?_)
    apply le_of_sq_le_sq _ (by positivity)
    rw [t.speed, mul_pow, Real.sq_sqrt T.M_pos.le, zero_sub, neg_sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [lane.2.1]) lane.2.2 _) T.M_pos.le
  constructor
  · intro j l r hj lane
    let x := t.stop hn j l r
    rw [t.debt_eq hn]
    refine le_trans ?_ h₂
    change noon n - T.D.d.h.M x.a x.x ≤
      noon n + _ + _
    have d : dist x.x y ≤ W n + dy :=
      (dist_triangle ..).trans (add_le_add
        ((dist_comm ..).le.trans (here hj lane)) le_rfl)
    have inv : x.a⁻¹ ≤ Real.exp (k*n) := by
      change (Real.exp (-(l:ℝ)*n))⁻¹ ≤ _
      rw [neg_mul, ← Real.exp_neg, neg_neg, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast lane.1.2) hn.le
    have bound : x.a⁻¹ * halfDist x.x y ≤ Real.exp (k*n) * ((W n + dy)^2 / 2) :=
      mul_le_mul inv (div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg d _) (by norm_num))
        (halfDist_nonneg ..) (Real.exp_pos _).le
    have e : T.D.d.h y - T.D.d.h.M x.a x.x ≤ x.a⁻¹ * halfDist x.x y := by
      rw [le_inv_mul_iff₀ x.ha]
      linear_combination half_test _ x.ha x.x (show y ∈ _ from T.D.d.h.prox_mem one_pos _)
    linarith only [bound,e]
  · intro j l r hj lane
    let x := t.stop hn j l r
    have here' : dist T.o x.x ≤ W n := here hj lane
    have wp := dist_nonneg.trans here'
    have a : x.a ≤ 1 := Real.exp_le_one_iff.mpr
      (show -(l:ℝ)*n ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    have bp : dist T.o x.p ≤ W n + dy :=
      (cold_prox _ _ x.ha a x.x).trans (add_le_add here' le_rfl)
    have bq : dist T.o x.q ≤ W n + dq :=
      (cold_prox _ _ x.hb ble x.x).trans (add_le_add here' le_rfl)
    change x.Ceiling (noon n)
    constructor
    · exact (bh _ x.p_mem).trans (le_trans (mul_le_mul_of_nonneg_left (by
        linarith [show 0 ≤ dy from dist_nonneg, show 0 ≤ dq from dist_nonneg]) hL) h₁)
    · refine (bh _ x.z_mem.1).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hL) h₁)
      linarith [dist_comm T.o x.x, x.dist_z, dist_triangle T.o x.x x.z,
        dist_triangle x.x T.o x.p, dist_triangle x.x T.o x.q]

end Strip
end OAI.NumberTheory.Langlands.BlochKato.SR
