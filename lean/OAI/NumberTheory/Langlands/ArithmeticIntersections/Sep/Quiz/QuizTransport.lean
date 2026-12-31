module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
import OAI.NumberTheory.Langlands.BTBasic

/-! # Wins survive passage and rescaling -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz

open Filter
open scoped Topology

variable {J : Type} {C : J → Ac.{0}} [∀ j, Tensor (C j)] [∀ j, Rows (C j)] [∀ j, QLinear (C j)]
  {S : ∀ j, LMS (C j)} {A : ∀ j, Row (C j)}
  {C' : Ac.{0}} [Tensor C'] [Rows C'] [QLinear C'] {S' : LMS C'} {A' : Row C'}
  {I T : Type} [Finite I] [Nonempty I]

structure Transport (L : Filter J) (c : ℝ)
    (R : (∀ j, S j ((A j).reps I)) → S' (A'.reps I) → Prop) : Prop where
  pos : 0 < c
  zero : R (fun _ => 0) 0
  shifts {x y} (h : R x y) (t : ℝ) : R (fun j => shift (x j) t) (shift y (c*t))
  joins {x x' y y'} (h : R x y) (h' : R x' y') : R (fun j => x j ⊔ x' j) (y ⊔ y')
  gates {x y} (h : R x y) (g : MatIso I I) : R (fun j => (S j).gate g (x j)) (S'.gate g y)
  ranks {x y} (h : R x y) : Tendsto (fun j => c * rk (x j)) L (𝓝 (rk y))
  dists {x x' y y'} (h : R x y) (h' : R x' y') :
    Tendsto (fun j => c * dist (x j) (x' j)) L (𝓝 (dist y y'))
  double {x y} (h : R x y) :
    Tendsto (fun j => c * dist ((S j).mul (x j) (x j)) 0) L (𝓝 (dist (S'.mul y y) 0))

namespace Transport

variable {L : Filter J} {c : ℝ} {R : (∀ j, S j ((A j).reps I)) → S' (A'.reps I) → Prop}
    (t : Transport L c R)

include t

theorem gaps {x x' y y'} (h : R x y) (h' : R x' y') :
    Tendsto (fun j => c * gap (x j) (x' j)) L (𝓝 (gap y y')) := by
  simp only [gap_eq, mul_sub]
  exact (t.ranks (t.joins h h')).sub (t.ranks h')

variable [L.NeBot]

theorem le {x x' y y'} (h : R x y) (h' : R x' y') (hle : ∀ j, x j ≤ x' j) : y ≤ y' := by
  rw [← gap_eq_zero]
  exact tendsto_nhds_unique (t.gaps h h')
    (tendsto_const_nhds.congr fun j => by rw [gap_eq_zero.mpr (hle j), mul_zero])


theorem detect {x y} (h : R x y) (d : ∀ j, Detect (x j)) : Detect y := by
  refine tendsto_nhds_unique_of_eventuallyEq ((t.double h).pow 2)
    ((((t.dists h t.zero).pow 2).const_mul 2).add (((t.ranks h).pow 2).const_mul 2))
    (.of_forall fun j => ?_)
  beta_reduce
  unfold Detect at d
  rw [mul_pow, d j]
  ring

theorem wins {q : Quiz I T} {h : ℝ} {x : ∀ j, T → S j ((A j).reps I)}
    {y : T → S' (A'.reps I)} (r : ∀ i, R (fun j => x j i) (y i))
    (w : ∀ j, q.Wins h (x j)) : q.Wins (c*h) y where
  lower i := by
    rw [mul_left_comm, ← mul_neg]
    exact t.le (t.shifts t.zero _) (r i) fun j => (w j).lower i
  upper i := by
    rw [mul_left_comm]
    exact t.le (r i) (t.shifts t.zero _) fun j => (w j).upper i
  detect i := t.detect (r i) fun j => (w j).detect i
  detect_sup i g k s := by
    rw [mul_assoc]
    exact t.detect (t.joins (r i) (t.shifts (t.gates (r k) g) _)) fun j =>
      (w j).detect_sup i g k s
  success := by
    refine q.closed.mem_of_tendsto (b := L) (f := fun j => report h (x j)) ?_
      (.of_forall fun j => (w j).success)
    simp only [tendsto_pi_nhds, report]
    rintro i g k (_|s)
    · simpa only [mul_div_mul_left _ _ t.pos.ne'] using
        (t.dists (r i) (t.gates (r k) g)).div_const (c*h)
    · simpa only [mul_div_mul_left _ _ t.pos.ne', ← mul_assoc] using
        (t.gaps (r i) (t.shifts (t.gates (r k) g) (h*s))).div_const (c*h)

end Transport

section

variable {D : Ac.{0}} [Tensor D] [Rows D] [QLinear D] {V W : LMS D} {B : Row D}

/-- To transport a win to a pure system via the same language,
it suffices to preserve the ranks tested by determinacy conditions
(and the order bounds). -/
theorem Wins.replay {q : Quiz I T} {h : ℝ} {x : T → V (B.reps I)} {y : T → W (B.reps I)}
    (w : q.Wins h x)
    (lower : ∀ i, shift 0 (-(q.cap * h)) ≤ y i) (upper : ∀ i, y i ≤ shift 0 (q.cap * h))
    (det : ∀ z : W (B.reps I), Detect z)
    (r : ∀ i, rk (x i) = rk (y i))
    (s : ∀ i g j t,
      rk (x i ⊔ shift (V.gate g (x j)) t) = rk (y i ⊔ shift (W.gate g (y j)) t)) :
    q.Wins h y := by
  refine ⟨?_, lower, upper, fun _ => det _, fun _ _ _ _ => det _⟩
  suffices report h x = report h y from this ▸ w.success
  funext i g j
  have r' : rk (V.gate g (x j)) = rk (W.gate g (y j)) := by
    simp only [LMS.gate, LMS.rk_act, r]
  have fwd t : gap (x i) (shift (V.gate g (x j)) t) = gap (y i) (shift (W.gate g (y j)) t) := by
    rw [gap_eq, gap_eq, s, rk_shift, rk_shift, r', V.mass, W.mass]
  have bwd t : gap (V.gate g (x j)) (shift (x i) t) = gap (W.gate g (y j)) (shift (y i) t) := by
    rw [gap_shift_right, gap_shift_right, gap_eq, gap_eq, sup_comm, s, sup_comm, r]
  funext t
  cases t with
  | none => simp only [report, dist_eq_d₂, d₂, fwd, bwd]
  | some t => simp only [report, fwd]

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
