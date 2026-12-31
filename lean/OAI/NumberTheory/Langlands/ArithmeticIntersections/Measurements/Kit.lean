module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Book

/-!
# Kits

Core data for component polynomial tests. Frames measure the rational lengths
of requested powers. A kit has
* a finite forest of oscillators;
* a stock, possibly infinite, of available offers. These are binary optional
  requests, with unlimited repetitions allowed. They encode integer-powers
  requests, full requests, records.

`Kit.Rel` is indistinguishability based on records available per-site.
This feeds into the notions of kit goodness and signal liveness.
-/

@[expose] public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Oscillator

namespace Oscillator.Frame

variable {s : Scale} (f : Frame s)

/-- Power at a rational step. -/
def len (q : ℚ≥0) (i : s.ι) : ℕ := ⌊(q : ℝ) * f.k i⌋₊

@[simp] theorem len_zero (i) : f.len 0 i = 0 := by simp [len]

@[simp] theorem len_one (i) : f.len 1 i = f.k i := by simp [len]

@[simp] theorem len_natCast (n : ℕ) (i) : f.len n i = n * f.k i := by
  rw [len, NNRat.cast_natCast, ← Nat.cast_mul, Nat.floor_natCast]

@[gcongr]
theorem len_mono {q r} (h : q ≤ r) (i) : f.len q i ≤ f.len r i :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))

theorem len_le (q : ℚ≥0) (i) : (f.len q i : ℝ) ≤ q * f.k i :=
  Nat.floor_le (by positivity)

theorem cast_len (q : ℚ≥0) : ∀ᶠ i in s.U, (f.len q i : ℝ) = q * f.k i := by
  filter_upwards [f.k_dvd _ q.den_pos] with i hi
  obtain ⟨k, hk⟩ := hi
  have : (q : ℝ) * f.k i = ↑(q.num * k) := by
    rw [hk, Nat.cast_mul, ← mul_assoc, Nat.cast_mul]
    congr 1
    exact_mod_cast q.mul_den_eq_num
  rw [len, this, Nat.floor_natCast]

theorem len_pos {q} (hq : 0 < q) : ∀ᶠ i in s.U, 0 < f.len q i := by
  filter_upwards [f.cast_len q] with i h
  rw [← Nat.cast_pos (α := ℝ), h]
  have := f.k_pos i
  positivity

theorem len_add (q r : ℚ≥0) :
    ∀ᶠ i in s.U, f.len (q + r) i = f.len q i + f.len r i := by
  filter_upwards [f.cast_len (q+r), f.cast_len q, f.cast_len r] with i h1 h2 h3
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_add, h1, h2, h3, NNRat.cast_add, add_mul]

theorem len_mul_natCast (q : ℚ≥0) (n : ℕ) :
    ∀ᶠ i in s.U, f.len (q * n) i = f.len q i * n := by
  filter_upwards [f.cast_len (q*n), f.cast_len q] with i h1 h2
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_mul, h1, h2, NNRat.cast_mul,
    NNRat.cast_natCast, mul_right_comm]

end Oscillator.Frame

namespace Vertical

/-- Bare signal. -/
abbrev Signal (p : ℕ) [Fact p.Prime] (L : Type) := L → Poly p Var

/-- Polynomial sequence. -/
abbrev Waves (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) :=
  L → s.ι → Poly p Var

/-- An offer represents a small leg with values `1` at score zero and the
specified polynomial sequence at the specified score. -/
@[ext] structure Offer (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  site : Book N
  score : ℝ
  val : Waves s p L

/-- Kit data. -/
@[ext] structure Kit (s : Scale) (p : ℕ) [Fact p.Prime] (N L : Type) where
  osc : Osc p L
  stock : Set (Offer s p N L)

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L L' : Type}

/-- A power of a bare signal. -/
def power (f : Frame s) (q : ℚ≥0) (Z : Signal p L) : Waves s p L :=
  fun l i => Z l ^ f.len q i

open Classical in
/-- Indicator signal. -/
def bit (u : Set L) : Signal p L :=
  fun l => if l ∈ u then 1 else 0

/-- Legality for entries in a stamp or stock. -/
def Proper (M : Osc p L) (P : Waves s p L) : Prop :=
  ∀ l, M.Legal s l (P l)

namespace Offer

/-- Encoding of a record. -/
@[simps] def record (x : Book N) (u : Set L) : Offer s p N L :=
  ⟨x, 0, fun l _ => bit u l⟩

/-- Offer of a power at a single step. -/
@[simps] def step (f : Frame s) (x : Book N) (Z : Signal p L) (b : ℝ) (q : ℚ≥0) :
    Offer s p N L :=
  ⟨x, q * b, power f q Z⟩

variable (a : Offer s p N L)

@[simps] def pull (g : L' → L) : Offer s p N L' :=
  ⟨a.site, a.score, fun l => a.val (g l)⟩

@[simps] def rename (e : Equiv.Perm Var) : Offer s p N L :=
  ⟨a.site, a.score, fun l i => MvPolynomial.rename e (a.val l i)⟩

@[simps] def shift (t : ℝ) : Offer s p N L :=
  ⟨(a.site.1, a.site.2 + t), a.score, a.val⟩

end Offer

/-- Full request. -/
def full (f : Frame s) (x : Book N) (Z : Signal p L) (b : ℝ) :
    Set (Offer s p N L) :=
  Set.range (Offer.step f x Z b)

namespace Kit

variable (K : Kit s p N L)

/-- Recorded-bit indistinguishability. -/
def Rel (x : Book N) (l l' : L) : Prop :=
  ∀ u, Offer.record x u ∈ K.stock → (l ∈ u ↔ l' ∈ u)

/-- Special case: vertical time t. -/
abbrev RelV (t : ℝ) := K.Rel (0,t)

/-- Liveness. -/
def Live (t : ℝ) (Z : Signal p L) : Prop :=
  K.osc.Live t (K.RelV t) Z

/-- Liveness in label-open sense. -/
def Here (t : ℝ) (Z : Signal p L) : Prop :=
  ∀ l, K.osc.Here t l (Z l)

/-- Suffices to insert offers of the signal's powers. -/
def Open (Z : Signal p L) : Prop := ∃ t, K.Here t Z

/-- Label quantity controlled by recorded bits. -/
def Control {M : Type*} (x : Book N) (z : L → M) : Prop :=
  ∀ ⦃l l'⦄, K.Rel x l l' → z l = z l'

/-- A stock augmentation is legal. -/
def Legal (S : Set (Offer s p N L)) : Prop :=
  ∀ a ∈ S, Proper K.osc a.val

/-- Well-formed kit. -/
structure Good : Prop extends K.osc.Good K.RelV where
  legal : K.Legal K.stock

/-- Contains full request. -/
def Full (f : Frame s) (x : Book N) (Z : Signal p L) (b : ℝ) : Prop :=
  full f x Z b ⊆ K.stock

/-! Operations on kits. -/

@[simps] def pull (g : L' → L) : Kit s p N L' :=
  ⟨K.osc.pull g, (fun a => a.pull g) '' K.stock⟩

@[simps] def rename (e : Equiv.Perm Var) : Kit s p N L :=
  ⟨K.osc.rename e, (fun a => a.rename e) '' K.stock⟩

@[simps] def shift (t : ℝ) : Kit s p N L :=
  ⟨K.osc.shift t, (fun a => a.shift t) '' K.stock⟩

/-- Add offers. -/
@[simps] def add (S : Set (Offer s p N L)) : Kit s p N L :=
  ⟨K.osc, K.stock ∪ S⟩

@[simps] def empty : Kit s p N L := ⟨.empty, ∅⟩

/-- Extension by one oscillator. -/
@[simps] def insert (o : Var) (r : Port) (Z : Signal p L) : Kit s p N L :=
  ⟨K.osc.insert o r Z, K.stock⟩

/-- General extension relation. -/
structure Sub (K' : Kit s p N L) : Prop where
  osc : K.osc.Sub K'.osc
  stock : K.stock ⊆ K'.stock

/-- Union: left-biased. -/
@[simps] def union (K' : Kit s p N L) : Kit s p N L :=
  ⟨K.osc.union K'.osc, K.stock ∪ K'.stock⟩

/-- Compatible kits can be unioned in either order. -/
def Compat (K' : Kit s p N L) : Prop :=
  K.osc.Compat K'.osc

/-- No new oscillator names in common between extensions. -/
def Apart (A B : Kit s p N L) : Prop :=
  ∀ o, o ∈ A.osc.dom → o ∈ B.osc.dom → o ∈ K.osc.dom

end Kit
end Vertical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
