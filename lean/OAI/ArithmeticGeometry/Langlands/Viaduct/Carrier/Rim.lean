module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Ledger.Clearing

/-!
# Dyadic rim readings
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}

namespace Window

def rim (P : PrimePlaces R) (w : Window) (n : ℕ) (x y : V.Cut) : ℝ :=
  ∑ p ∈ w.s, meetLen P p (2 ^ n * w.d p) x y

@[simp] lemma rim_zero (P : PrimePlaces R) (w : Window) (x y : V.Cut) :
    w.rim P 0 x y = w.read P x y := by simp [rim, read]

lemma split_eq {P : PrimePlaces R} (hp : P.Valid) (w : Window) (n : ℕ) (x y : V.Cut) :
    w.split P (2 ^ n) x y =
      2 ^ n * (w.mass * (rk x + rk y)) - 2 * w.rim P n x y := by
  rw [split, rim, mass, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  let d := 2 ^ n * w.d p
  have pos : 0 ≤ d := mul_nonneg (by positivity) (w.pos p).le
  change rdist (down P p d x) (down P p d y) =
    _ - 2 * rk (down P p d x ⊓ down P p d y)
  rw [rdist, gap, gap, down_rank hp p pos, down_rank hp p pos,
    inf_comm (down P p d y)]
  dsimp only [d]
  ring

end Window

namespace Ledger.Blue
variable {P : PrimePlaces R} {u : UFrame ℕ} {d : Ledger u}

lemma symm {x y : ℕ → V.Cut} {r} (h : d.Blue P r x y) : d.Blue P r y x := by
  simpa only [Ledger.Blue, Window.split, splitLen, dist_comm] using h

lemma of_rim (hp : P.Valid) (n : ℕ) (x : V.Cut) {y : ℕ → V.Cut}
    (h : Tendsto (fun i => rk (y i)) u.f (𝓝 (rk x)))
    (r : d.Reads (fun i => (d.w i).rim P (n+1) x (y (roundOf i)))
      (2 ^ (n+1) * rk x)) :
    d.Blue P (2 ^ n + 2 ^ n : ℕ) (fun _ => x) y := by
  rw [show ((2 ^ n + 2 ^ n : ℕ):ℝ) = 2 ^ (n+1) by push_cast; ring]
  simp only [Ledger.Blue, Window.split_eq hp]
  rw [show 0 = 2 ^ (n+1) * (rk x + rk x) - 2 * (2 ^ (n+1) * rk x) by ring]
  exact ((d.lifted (tendsto_const_nhds.add h)).scale _).sub (r.scale _)

end Ledger.Blue
end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
