module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic


set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment

open Kernel Matrix Filter

/-! Grid -/

def d (R L : ℝ) : ℕ := ⌊R * L⌋₊
def u (R L : ℝ) (i : Fin (d R L)) : ℝ := i.val / R

structure Scale (R L : ℝ) : Prop where
  len : 1 ≤ L
  rad : Real.exp (100 * L) ≤ R

namespace Scale

variable {R L : ℝ} (h : Scale R L)

include h

theorem Lpos : 0 < L := lt_of_lt_of_le zero_lt_one h.len

theorem two : 2 ≤ R := calc
  _ ≤ 100 * L + 1 := by linarith [h.len]
  _ ≤ _ := (Real.add_one_le_exp _).trans h.rad

theorem Rpos : 0 < R := lt_of_lt_of_le (by norm_num) h.two

theorem d_le : d R L ≤ R * L := Nat.floor_le (mul_nonneg h.Rpos.le h.Lpos.le)

theorem le_d : R * L / 2 ≤ d R L := by
  have hr : 2 ≤ R * L := h.two.trans (le_mul_of_one_le_right h.Rpos.le h.len)
  unfold d
  linarith [Nat.lt_floor_add_one (R * L)]

theorem dpos : 0 < (d R L : ℝ) :=
  lt_of_lt_of_le (half_pos (mul_pos h.Rpos h.Lpos)) h.le_d

theorem u_mem (i : Fin (d R L)) : u R L i ∈ Set.Icc 0 L := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) h.Rpos.le, (div_le_iff₀' h.Rpos).mpr ?_⟩
  exact (Nat.cast_le.mpr i.isLt.le).trans h.d_le

end Scale

/-! Kernel -/

def phi (x : ℝ) : ℝ := Real.sinc (x / 1000) ^ 24
def P : ℝ := ∫ x, phi x
def Q : ℝ := ∫ x, phi x ^ 2
def fee : ℝ := 10 ^ 13 * P
def tri (x : ℝ) : ℝ := max (1 - |x|) 0

theorem phi_nonneg (x : ℝ) : 0 ≤ phi x := (by decide : Even 24).pow_nonneg _

structure Envelope (R lo hi C : ℝ) (F : ℝ → ℂ) : Prop where
  lo_nonneg : 0 ≤ lo
  hi_nonneg : 0 ≤ hi
  C_nonneg : 0 ≤ C
  bound (v) : ‖F v‖ ≤ C * phi (R * v)
  below (v) : |v| ≤ 1 / √R → lo * phi (R * v) ≤ ‖F v‖
  above (v) : |v| ≤ 1 / √R → ‖F v‖ ≤ hi * phi (R * v)

/-! Arithmetic terms -/

def terms (L : ℝ) : Finset ℕ := Finset.Icc 1 ⌊Real.exp (8 * L)⌋₊
def primes (L : ℝ) := (terms L).filter Nat.Prime
def rest (L : ℝ) := (terms L).filter fun n => ¬n.Prime
def band (L t : ℝ) := (primes L).filter fun p : ℕ => |Real.log p - t| ≤ L / 2
def energy (c : ℕ → ℂ) (s : Finset ℕ) := ∑ n ∈ s, ‖c n‖ ^ 2

/-! Toeplitz matrices -/

def raw (R L t : ℝ) (F : ℝ → ℂ) (n : ℕ) : Mat (Fin (d R L)) :=
  Matrix.of fun i j => F (Real.log n - (t + u R L i - u R L j))

def total (R L t : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) :=
  ∑ n ∈ terms L, c n • raw R L t F n

theorem total_apply (R L t : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) (i j) :
    total R L t F c i j = ∑ n ∈ terms L, c n * F (Real.log n - (t + u R L i - u R L j)) := by
  simp [total, raw, Matrix.sum_apply]

def trim (R : ℝ) (F : ℝ → ℂ) (x : ℝ) : ℂ := if |x| ≤ 1 / √R then F x else 0

def B (R L t : ℝ) (F : ℝ → ℂ) := raw R L t (trim R F)

def core (R L t : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ) :=
  ∑ p ∈ primes L, c p • B R L t F p

def hs {ι : Type} [Fintype ι] (A : Mat ι) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

structure Estimates (R L t lo hi C : ℝ) (F : ℝ → ℂ) : Prop where
  disjoint {m n} (hm : m ∈ terms L) (hn : n ∈ terms L) {i j} :
    B R L t F m i j ≠ 0 → B R L t F n i j ≠ 0 → m = n
  lower (n : ℕ) :
    d R L * lo ^ 2 * (Q * tri ((Real.log n - t) / L) - fee / √R) ≤ hs (B R L t F n)
  upper (n : ℕ) :
    hs (B R L t F n) ≤ d R L * hi ^ 2 * (Q * tri ((Real.log n - t) / L) + fee / √R)
  second (c) : hs (core R L t F c) = ∑ p ∈ primes L, ‖c p‖ ^ 2 * hs (B R L t F p)
  fourth (c) :
    hs (core R L t F c * (core R L t F c)ᴴ) ≤
      2 * d R L * (C * P) ^ 4 * energy c (primes L) ^ 2
  error (c) :
    hs (total R L t F c - core R L t F c) ≤
      d R L * C ^ 2 * fee * (energy c (rest L) + energy c (terms L) / R)

/-- A spectral peek survives deleting a positive fraction of locations (where
positive fraction refers to matrix dimension). Single-grid version; the
grid runs from `0` to `(d-1)/R`. In the unshifted case no phase is needed.
-/
def Detects (C δ L : ℝ) : Prop :=
  ∀ (R : ℝ), Real.exp (100 * L) ≤ R → ∀ (t : ℝ) (F : ℝ → ℂ) (c : ℕ → ℂ),
    (∀ v, ‖F v‖ ≤ phi (R * v)) →
    (∀ v, |v| ≤ 1 / √R → phi (R * v) / 2 ≤ ‖F v‖) →
    energy c (primes L) ≤ C * L ^ 2 →
    energy c (rest L) ≤ C →
    L ^ 2 ≤ C * energy c (band L t) →
    ∀ {α : Type} (s : Finset α), s.card ≤ δ * d R L → ∀ col : α → Fin (d R L) → ℂ,
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (t = 0 → ζ = 1) ∧
      ∃ mask : Mask (Fin (d R L)), (∀ a ∈ s, mask.kills (col a)) ∧
        δ * d R L * L ≤ (mask.peek (ζ • total R L t F c)).re

structure Diagonals : Prop where
  poisson (x : ℝ) : HasSum (fun m : ℤ => phi (x - m)) P
  poisson_sq (x : ℝ) : HasSum (fun m : ℤ => phi (x - m) ^ 2) Q
  one_le_Q : 1 ≤ Q
  Q_le_P : Q ≤ P
  estimates {R L lo hi C F} (h : Scale R L) (hf : Envelope R lo hi C F) (t : ℝ) :
    Estimates R L t lo hi C F
  detect (C : ℝ) (hC : 1 ≤ C) : ∃ δ > 0, ∀ᶠ L in atTop, Detects C δ L

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Moment
