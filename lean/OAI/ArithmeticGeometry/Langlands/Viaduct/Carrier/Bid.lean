module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Receipt

/-!
# Finite window bidding
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

open NumberTheory.Langlands

open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith} {V T : R.Bundle}


open Trade
variable [Coherent R] {P : PrimePlaces R} {k : ℕ}

def Window.lot (w : Window) (f : Stair V.Cut k) (g : Stair T.Cut k) (p : Nat.Primes) :
    Lot V T k := ⟨w.d p,w.pos p,f,g⟩

def Stamp.sale (m : Stamp R) (w : Window) (f : Stair V.Cut k) (g : Stair T.Cut k) :=
  ∑ p ∈ w.s, m.ticket (w.lot f g p) p

def Stair.test {L : Type*} [CompleteLattice L] [Ranked L]
    (f : Stair L k) (x : L) : ℝ :=
  (∑ i ∈ Finset.range k, rk (f.rung (i+1) ⊓ x)) - (k/2:ℝ) * rk x

/-- What's being asked of the sale with reference cut `z`. -/
def Window.ask (w : Window) (P : PrimePlaces R) (f : Stair V.Cut k) (g : Stair T.Cut k)
    (A z : (V.tensor T).Cut) : ℝ :=
  w.mass * (f.tensor (team V T) g).test A - 2 * w.split P (k + k : ℕ) A z

/-- Offer on factor tests; the gap from this bid to ask must be covered by quote. -/
def Window.bid (w : Window) (P : PrimePlaces R) (f : Stair V.Cut k) (g : Stair T.Cut k)
    (n : ℕ) (x : ℕ → V.Cut) (y : ℕ → T.Cut) : ℝ :=
  T.rank * avg n (fun i => w.offer P f (x i)) + V.rank * avg n (fun i => w.offer P g (y i))

def Window.cum (w : Window) (m : Stamp R) (f : Stair V.Cut k) (x : V.Cut) :=
  ∑ p ∈ w.s, m.gain ⟨p,w.d p,w.pos p⟩ f x

namespace Stamp.Sound
variable {m : Stamp R} (h : m.Sound P) (hk : 0 < k) (w : Window)
    (f : Stair V.Cut k) (g : Stair T.Cut k)

lemma cost_sale : cost (m.sale w f g) = 2*k*w.mass := by
  rw [Stamp.sale, map_sum, Window.mass, Finset.mul_sum]
  rfl

include h hk

lemma low (A z : V.Cut) :
    w.mass * f.test A ≤ w.cum m f z + 2 * w.split P k A z := by
  rw [Window.mass,Window.cum, Window.split, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ =>
    (h.lower hk ⟨p,w.d p,w.pos p⟩ f A).trans ?_
  exact sub_le_iff_le_add'.mp (abs_le.mp (h.lip hk _ _ _ _)).2

lemma high (x : V.Cut) : w.cum m f x ≤ w.offer P f x := by
  rw [Window.cum, Window.offer, Window.mass, Finset.sum_mul, Finset.sum_mul]
  unfold Window.read
  rw [Finset.sum_comm (s := Finset.range k), ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun p _ => h.upper hk ⟨p,w.d p,w.pos p⟩ f x

lemma bid (A z : (V.tensor T).Cut) (n : ℕ) (x : ℕ → V.Cut) (y : ℕ → T.Cut) :
    w.ask P f g A z - w.bid P f g n x y ≤ quote n z x y (m.sale w f g) := by
  rw [quote_eq]
  simp only [Window.ask, Window.bid, Stamp.sale, map_sum, Finset.sum_apply]
  apply sub_le_sub
  · exact sub_le_iff_le_add.mpr (h.low (add_pos hk hk) w (f.tensor (team V T) g) A z)
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (avg_mono fun i _ => h.high hk w f _) (rank_nn T))
      (mul_le_mul_of_nonneg_left (avg_mono fun i _ => h.high hk w g _) (rank_nn V))

end Stamp.Sound

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
