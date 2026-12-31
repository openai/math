module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Alpha

/-!
# Stories: simultaneous requests at raw scale

Paper 1, `realization:F:pf`. Syntax binding the `s`–filter.
All references to prices are elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Real
open scoped Topology
open Measurements.Entropy (alpha)

namespace Story

/-- Counting slots (per drawer). Empty allowed. -/
structure Copies where
  index : ℕ → Type
  [finite : ∀ s, Finite (index s)]
attribute [instance] Copies.finite

def Copies.Rate (c : Copies) (l : Filter ℕ) (w : ℝ) : Prop :=
  Tendsto (fun s => (Nat.card (c.index s) : ℝ) / (2 * scale s ^ 2)) l (𝓝 w)

lemma Copies.Rate.nonneg {c : Copies} {l : Filter ℕ} [l.NeBot] {w : ℝ}
    (h : c.Rate l w) : 0 ≤ w :=
  ge_of_tendsto h (Eventually.of_forall fun _ => by positivity)

/-- Physical reading family. M = baseline; T = reading duration. -/
structure Phys where
  r : Reading
  gauge : Gauge r
  slope : ℕ → Rise
  M : ℝ
  T : ℝ
  w : ℝ
  copies : Copies

def Phys.bill (p : Phys) : ℝ := p.w * p.T * p.gauge.bill

structure Phys.Valid (p : Phys) (l : Filter ℕ) (e : ℝ) : Prop where
  base : 0 ≤ p.M
  duration : 0 < p.T
  rate : p.copies.Rate l p.w
  steep : e ≤ p.gauge.c ^ 2

/-- Ordinary letter box at one scale. Orientation: use branch `ι ∘ color`. -/
structure Cube where
  F : GField
  color : F ≃ₐ[ℚ] F
  N : ℕ+
  q : ℕ
  a : ℝ
  b : ℝ

namespace Cube

variable (c : Cube)

abbrev letters := OKMod c.F c.N
abbrev lab := Lab.ofFinite c.letters
def width := log (c.b / c.a)
def nu := 1 / c.a - 1 / c.b

def dil (x : ℝ) : Cube := { c with a := x*c.a, b := x*c.b }

structure Valid (E : Finset Nat.Primes) : Prop where
  order : 0 < c.q
  a_pos : 0 < c.a
  lt : c.a < c.b
  width_lt : c.width < log 2
  dvd (p) : p ∈ E → (p:ℕ)^c.q ∣ (c.N:ℕ)

lemma Valid.b_pos {c : Cube} {E} (h : c.Valid E) : 0 < c.b := h.a_pos.trans h.lt

lemma Valid.b_small {c : Cube} {E} (h : c.Valid E) : c.b < 2*c.a :=
  (div_lt_iff₀ h.a_pos).mp ((log_lt_log_iff (div_pos h.b_pos h.a_pos) (by norm_num)).mp h.width_lt)

lemma Valid.dil {c : Cube} {E} (h : c.Valid E) {x : ℝ} (hx : 0 < x) :
    (c.dil x).Valid E where
  order := h.order
  a_pos := mul_pos hx h.a_pos
  lt := mul_lt_mul_of_pos_left h.lt hx
  width_lt := by
    change log (x*c.b/(x*c.a)) < log 2
    rw [mul_div_mul_left _ _ hx.ne']
    exact h.width_lt
  dvd := h.dvd

end Cube

/-- KRIN constants depending just on the field;
thresholds depending only on E, field, CI,a,b. -/
structure Schedule where
  C : GField → ℝ
  nonneg : ∀ F, 1 ≤ C F
  floor : Finset Nat.Primes → GField → ℝ → ℝ → ℝ → ℕ

/-- Box family over J ordinary drawers. Baseline M and duration T are
divided by `α` in a drawer with factor `α`; band is multiplied by `α`. -/
structure Box where
  c : Cube
  M : ℝ
  T : ℝ
  w : ℝ
  CI : ℝ
  J : ℕ
  copies : Fin J → Copies

namespace Box

variable (p : Box)

def α (j : Fin p.J) : ℝ := alpha p.J j

def drawer (j : Fin p.J) : Cube := p.c.dil (p.α j)

def bill (S : Schedule) : ℝ :=
  p.w * p.T * p.c.q * p.c.nu *
    (log p.c.N + S.C p.c.F * p.c.q / p.c.width^2)

structure Valid (S : Schedule) (E : Finset Nat.Primes) (l : Filter ℕ) : Prop where
  cube : p.c.Valid E
  base : 0 ≤ p.M
  duration : 0 < p.T
  bins : 0 < p.J
  ci : 1 ≤ p.CI
  parameters : p.M + 4*p.T ≤ p.CI * p.c.q
  j_le : p.J ≤ p.CI * p.c.q
  size_le : log p.c.N ≤ p.CI * p.c.q
  large : S.floor E p.c.F p.CI p.c.a p.c.b ≤ min p.J p.c.q
  rate (j) : (p.copies j).Rate l (p.w * p.α j ^ 2 / p.J)

end Box

/-- Plain heat motion on arbitrary labels. Signed duration. -/
structure Heat where
  lab : ℕ → Lab finiteKit
  M : ℝ
  T : ℝ

structure Heat.Valid (p : Heat) (l : Filter ℕ) : Prop where
  base : 0 ≤ p.M
  target : 0 ≤ p.M + p.T
  growth : ∃ C : ℝ, ∀ᶠ s in l, log (Nat.card (p.lab s)) ≤ C * scale s ^ 2

end Story

/-- A simultaneous request for the raw comparison theorem. -/
structure Story where
  P : Type
  [finiteP : Finite P]
  O : Type
  [finiteO : Finite O]
  H : Type
  [finiteH : Finite H]
  phys : P → Story.Phys
  box : O → Story.Box
  heat : H → Story.Heat

namespace Story

attribute [instance] Story.finiteP Story.finiteO Story.finiteH

variable (p : Story)

def bill (S : Schedule) :=
  (∑ᶠ i, (p.phys i).bill) + ∑ᶠ j, (p.box j).bill S

structure Valid (S : Schedule) (E : Finset Nat.Primes) (l : Filter ℕ) (e : ℝ) : Prop where
  phys (i) : (p.phys i).Valid l e
  box (i) : (p.box i).Valid S E l
  heat (i) : (p.heat i).Valid l

abbrev PhysSlot (s : ℕ) := Σ i, (p.phys i).copies.index s
abbrev BoxSlot (s : ℕ) := Σ i, Σ j, ((p.box i).copies j).index s

abbrev Slot (s : ℕ) := p.PhysSlot s ⊕ p.BoxSlot s ⊕ p.H

/-- Alphabet by slot. -/
def lab {s : ℕ} : p.Slot s → Lab finiteKit
  | .inl i => (p.phys i.1).r.lab
  | .inr (.inl i) => (p.box i.1).c.lab
  | .inr (.inr i) => (p.heat i).lab s

/-- Total letter alphabet. -/
abbrev Word (s : ℕ) := (i : p.Slot s) → (p.lab i)

instance wordFinite {s : ℕ} : Finite (p.Word s) := by unfold Word; infer_instance

instance wordNonempty {s : ℕ} : Nonempty (p.Word s) := by unfold Word; infer_instance

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
