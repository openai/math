module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Modification

/-!
# Window overlap prices
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


/-- Finite window of billed durations; we always have strictly positive,
even off-window. -/
structure Window where
  s : Finset Nat.Primes
  d : Nat.Primes → ℝ
  pos (p : Nat.Primes) : 0 < d p

variable (P : PrimePlaces R)

namespace Window
variable (w : Window)

def mass : ℝ := ∑ p ∈ w.s, w.d p
def read (x y : V.Cut) : ℝ := ∑ p ∈ w.s, meetLen P p (w.d p) x y
def split (a : ℝ) (x y : V.Cut) : ℝ := ∑ p ∈ w.s, splitLen P p (a * w.d p) x y
def offer [Coherent R] {k : ℕ} (f : Stair V.Cut k) (x : V.Cut) : ℝ :=
  (∑ i ∈ Finset.range k, w.read P (f.rung (i+1)) x) - w.mass * (k/2:ℝ) * rk x

lemma mass_nn : 0 ≤ w.mass := Finset.sum_nonneg (fun p _ => (w.pos p).le)

end Window

abbrev down (p : Nat.Primes) (d : ℝ) (x : V.Cut) := P.sp p (-d) 0 V x

variable {P} (hv : P.Valid) (p : Nat.Primes) {d : ℝ}
include hv

lemma down_mono : Monotone (fun x : V.Cut => down P p d x) := by
  have := hv.spec (Set.mem_univ p)
  exact (P.spec p).sp_mono _ _ _

lemma down_rank (hd : 0 ≤ d) (x : V.Cut) :
    rk (down P p d x) = d * rk x := by
  have := hv.spec (Set.mem_univ p)
  simpa [hv.weight (Set.mem_univ p), Arith.width, hd] using (P.spec p).rk_sp (-d) 0 V x

lemma down_bot : down P p d (⊥ : V.Cut) = ⊥ := by
  have := hv.spec (Set.mem_univ p)
  exact (P.spec p).sp_bot ..

lemma split_le (hd : 0 ≤ d) (x y : V.Cut) :
    splitLen P p d x y ≤ d * dist x y := by
  have := hv.spec (Set.mem_univ p)
  simpa [hv.weight (Set.mem_univ p), Arith.width, hd] using!
    (P.spec p).dist_sp_le (-d) 0 V x y

lemma meet_bot (x : V.Cut) : meetLen P p d x ⊥ = 0 := by
  change rk (down P p d x ⊓ down P p d (⊥ : V.Cut)) = 0
  rw [down_bot hv, inf_bot_eq, rk_sb_bot]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
