module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Edge

/-!
# High bins and low bins

Use mesh μ, low bound μ/2 for the first bin (and downward
from there); high start at 1. Bin boundaries are nonzero,
leaving splits affordable.

A cleave or binning is a property of **actual** pieces, e.g.
desk signals forming an exact decomposition in the local
test ring. We collect its interaction with the formal cuts.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

/-- For the piece obtained on one side of a split in bc,
use this apartment. -/
def aisle : Bool → Chart
  | true => .ab
  | false => .ac

def High (D : Tube) (x : Air D) : Prop := Palm D .ab 1 true x

/-- Exact transfer properties on actual signals, thanks
to common facet in the two apartments. -/
structure Hand (μ : ℝ) (D : Tube) (x : Air D) : Prop where
  switch (b) : Palm D (aisle b) 1 true x ↔ High D x
  low (b) : Palm D .bc (μ/2) b x → Palm D (aisle b) (μ/2) false x

structure Cleave (D : Tube) (i : Chart) (r : ℝ) (x : Air D) (y : Bool → Air D) : Prop where
  total : y true + y false = x
  palm (s) : Palm D i r s (y s)

lemma Cleave.agree {D i r x y} (h : Cleave D i r x y) (s) :
    cap D i r s x = front D (y s) := by
  have e : y s + y (!s) = x := by cases s; exact (add_comm ..).trans h.total; exact h.total
  rw [← e,map_add,cap_full D (h.palm s).2,cap_zero D (h.palm _).2, add_zero]


/-- Grid points. -/
def rung (μ : ℝ) : Bool → ℕ → ℝ
  | true, n => 1 + n*μ
  | false, n => μ/2 - n*μ

@[simp] lemma rung_high (μ) : rung μ true 0 = 1 := by simp [rung]
@[simp] lemma rung_low (μ) : rung μ false 0 = μ/2 := by simp [rung]

lemma rung_mono {μ : ℝ} (h : 0 ≤ μ) (b) {j k} (l : j ≤ k) :
    0 ≤ sg b * (rung μ b k - rung μ b j) := by
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) h
  cases b <;> simp [rung,sg,this]

lemma rung_far {μ : ℝ} (h : 0 ≤ μ) (m : μ ≤ 1) (b j) : μ/2 ≤ |rung μ b j| := by
  cases b
  · cases j with
    | zero => rw [rung_low]; exact le_abs_self _
    | succ n =>
      refine le_trans ?_ (neg_le_abs _)
      rw [rung]; push_cast
      nlinarith [show (0:ℝ) ≤ n from by positivity]
  · refine le_trans ?_ (le_abs_self _)
    rw [rung]
    linarith [show 0 ≤ (j:ℝ)*μ from by positivity]

variable {D : Tube} {i : Chart} {μ : ℝ} {b : Bool} {j : ℕ} {x y : Air D}

lemma palm_mono {r t : ℝ} (l : 0 ≤ sg b * (t-r))
    (h : Palm D i t b x) : Palm D i r b x := by
  cases b
  · exact h.below (by simpa [sg] using l)
  · exact h.above (by simpa [sg] using l)


lemma palm_anti {r t : ℝ} (l : 0 ≤ sg b * (t-r))
    (h : Palm D i r (!b) x) : Palm D i t (!b) x :=
  palm_mono (by rw [sg_not,neg_mul,neg_mul_eq_mul_neg,neg_sub]; exact l) h

/-- Bin bound. -/
structure Bin (μ : ℝ) (D : Tube) (i : Chart) (b : Bool) (j : ℕ) (x : Air D) : Prop where
  lower : Palm D i (rung μ b j) b x
  upper : Palm D i (rung μ b (j+1)) (!b) x

lemma Bin.zero : Bin μ D i b j 0 := ⟨.zero,.zero⟩

lemma Bin.cell (h : Bin μ D i b j x) (c) : Bin μ D i b j (cut D i c x) :=
  ⟨h.lower.cut _,h.upper.cut _⟩

lemma Bin.back (h : Bin μ D i b j x) : Bin μ D i b j (back D x) := by
  rw [back_in D i]
  exact h.cell _

lemma Bin.high {s} (h : Bin μ D (aisle s) true j x) (m : 0 ≤ μ)
    (k : Hand μ D x) : High D x := by
  apply (k.switch s).mp
  rw [← rung_high μ]
  exact palm_mono (rung_mono m _ (Nat.zero_le _)) h.lower

/-- Formal bin cut. -/
def slit (μ : ℝ) (D : Tube) (i : Chart) (b : Bool) (j : ℕ) :=
  cap D i (rung μ b j) b - cap D i (rung μ b (j+1)) b

lemma slit_front (μ D i b j x) :
    slit μ D i b j (front D x) = slit μ D i b j x := by
  simp [slit,cap_front]


lemma bin_slit (m : 0 ≤ μ) (D i b j x) : Bin μ D i b j (slit μ D i b j x) := by
  rw [slit,AddMonoidHom.sub_apply]
  have l := rung_mono m b j.le_succ
  refine ⟨(cap_palm ..).sub (palm_mono l (cap_palm ..)),?_⟩
  have e : cap D i (rung μ b j) b x - cap D i (rung μ b (j+1)) b x =
      cap D i (rung μ b (j+1)) (!b) x - cap D i (rung μ b j) (!b) x := by
    rw [sub_eq_sub_iff_add_eq_add,caps,add_comm,caps]
  rw [e]
  exact (cap_palm ..).sub (palm_anti l (cap_palm ..))

structure Portion (μ : ℝ) (D : Tube) (i : Chart) (b : Bool)
    (x : Air D) (n : ℕ) (y : ℕ → Air D) : Prop where
  total : ∑ j ∈ Finset.range n, y j = x
  bin (j : ℕ) : Bin μ D i b j (y j)
  tail (j : ℕ) : n ≤ j → y j = 0
  agree (j : ℕ) : slit μ D i b j x = front D (y j)

/-- Construct an actual binning by cleaving at grid points. -/
lemma portion (m : 0 ≤ μ) {z : ℕ → Bool → Air D} {n}
    (h : ∀ k, Cleave D i (rung μ b k) x (z k))
    (first : z 0 b = x) (last : ∀ k, n ≤ k → z k b = 0) :
    Portion μ D i b x n (fun j => z j b - z (j+1) b) := by

  constructor
  · simpa only [first, last n le_rfl, sub_zero] using! Finset.sum_range_sub' (fun j => z j b) n
  · intro j
    have l := rung_mono m b j.le_succ
    refine ⟨((h j).palm b).sub (palm_mono l ((h _).palm b)), ?_⟩
    have e (k) : z k b + z k (!b) = x := by
      cases b; exact (add_comm ..).trans (h k).total; exact (h k).total
    rw [show z j b - z (j+1) b = z (j+1) (!b) - z j (!b) by
      rw [sub_eq_sub_iff_add_eq_add,e,add_comm,e]]
    exact ((h _).palm _).sub (palm_anti l ((h _).palm _))
  · intro j l
    rw [last j l,last (j+1) (by omega),sub_self]
  · intro j
    rw [slit,AddMonoidHom.sub_apply,(h j).agree,(h (j+1)).agree,map_sub]

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
