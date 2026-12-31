module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Axial
public import OAI.NumberTheory.Langlands.GField

/-!
# Charges for horizontal requests

This is the angular geometry, field, and packet-charge part of the
specification for N; actual requested price configurations will
depend on this.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin

open Filter MeasureTheory NumberField
open Real (log exp)
open scoped RealInnerProductSpace ENNReal


/-- Moment Ω over a set of slope directions, applied to positive part
of the linear form v. -/
def omega (s : Pole) (S : Set ℝ) (v : Plane) : ℝ :=
  (s.moment S fun q => ENNReal.ofReal ⟪v,q⟫).toReal

/-- Index just to put integral bases in a set. -/
abbrev Axis (F : GField) := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

/-- Grid for alphabet boxes. -/
structure Grid where
  F : GField
  basis : Module.Basis (Axis F) ℤ (𝓞 F)

namespace Grid

variable (g : Grid)

abbrev d := g.F.d
abbrev index := Axis g.F

lemma card : Nat.card g.index = g.d := by
  unfold d LField.d
  rw [← RingOfIntegers.rank _, Module.finrank_eq_card_basis g.basis, Nat.card_eq_fintype_card]

/-- The image of the alphabet is in an integral basis box, with
arbitrary offset in each coordinate. -/
def Box {A : Type*} (x : A → 𝓞 g.F) (N : ℕ) : Prop :=
  ∀ j, ∃ c : ℤ, ∀ a, g.basis.repr (x a) j ∈ Set.Ico c (c + N)

end Grid

structure Palette extends Grid where
  color : F ≃ₐ[ℚ] F

abbrev Prices := Grid → ℝ

/-- A packet model at one palette, indexed by pole. -/
abbrev Album (C : Prices) (P : Palette) :=
  Pole → Ridge.Model P.d (C P.toGrid)

/-- Axial slope-bin and asking speed. -/
structure Bin where
  s : Pole
  c : Cone
  A : ℝ

/-- Bookkeeping fields of a request. The particular records are not
fixed at this stage. -/
structure Request where
  P : Palette
  a : ℝ
  b : ℝ
  q : ℕ
  N : ℕ
  v : Plane
  wedge : Pole → Set ℝ
  idx : Type
  [finite : Finite idx]
  bin : idx → Bin

attribute [instance] Request.finite

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

namespace Bin

def slopes (b : Bin) : Set ℝ := Set.Ioo b.c.l b.c.h

structure Valid (b : Bin) (v : Plane) : Prop where
  one_le : 1 ≤ b.c.l
  speed : 0 < b.A
  bound (x : ℝ) : x ∈ b.slopes → ⟪v, b.s.slice x⟫ ≤ b.A

end Bin

namespace Request

variable (r : Request)

/-- Constant in the packet entropy bound. -/
def K : ℝ := r.P.d * log r.N - r.q * log (r.b/r.a)

/-- Remainder slopes, incl. seams. -/
def rest (s : Pole) : Set ℝ :=
  {x | x ∈ r.wedge s ∧ ∀ i, (r.bin i).s = s → x ∉ (r.bin i).slopes}

structure Valid (E : Finset Nat.Primes) : Prop where
  a_pos : 0 < r.a
  lt : r.a < r.b
  width : log (r.b/r.a) ≤ log 2
  q_pos : 0 < r.q
  side : 0 < r.N
  dvd (p) : p ∈ E → p.val ^ r.q ∣ r.N
  measurable (s) : MeasurableSet (r.wedge s)
  pos (s) : r.wedge s ⊆ Set.Ioi 0
  valid (i) : (r.bin i).Valid r.v
  sub (i) : (r.bin i).slopes ⊆ r.wedge (r.bin i).s
  apart (i j) : i ≠ j → (r.bin i).s = (r.bin j).s →
    Disjoint (r.bin i).slopes (r.bin j).slopes

/-- A packet per bin, with entropy-height report Y. -/
def Has {C} (S : Album C r.P) (Y : r.idx → Ridge.Report) : Prop :=
  ∀ i,
    let b := r.bin i
    (S b.s).pack b.c.l b.c.h r.q (r.a / b.c.h) (r.b / b.c.l) r.N (Y i)

/-- Charge, including heights and deficits (per occurrence).
The normalization in Model makes these linear in aperture. -/
def charge (R : ℝ) (Y : r.idx → Ridge.Report) : ℝ :=
  (∑ᶠ i, ((Y i).height + R * (r.bin i).A * (r.K - (Y i).entropy))
      * (r.bin i).c.arch)
    + R * ∑ s : Pole,
        (r.P.d * log (1 + Nat.card r.idx) * omega s (r.wedge s) r.v
          + r.K * omega s (r.rest s) r.v)

namespace Valid
variable {r} {E : Finset Nat.Primes} (h : r.Valid E)
include h

lemma band (i : r.idx) :
    let c := (r.bin i).c
    Ridge.Valid c.l c.h r.q (r.a / c.h) (r.b / c.l) r.N := by
  intro c
  have cl := (h.valid i).one_le
  have cl0 : 0 < c.l := zero_lt_one.trans_le cl
  refine ⟨cl, c.lt, h.q_pos, div_pos h.a_pos (cl0.trans c.lt), ?_, h.side⟩
  calc
    _ ≤ r.a/c.l := div_le_div_of_nonneg_left h.a_pos.le cl0 c.lt.le
    _ < _ := div_lt_div_of_pos_right h.lt cl0

lemma K_nonneg (h2 : two ∈ E) : 0 ≤ r.K := by
  have ha : (2:ℝ)^r.q ≤ r.N := by
    exact_mod_cast Nat.le_of_dvd h.side (h.dvd _ h2)
  have dn : 1 ≤ (r.P.d : ℝ) := by exact_mod_cast r.P.F.d_pos
  have ns : 1 ≤ (r.N : ℝ) := by exact_mod_cast h.side
  apply sub_nonneg.mpr
  calc
    _ ≤ r.q * log 2 := mul_le_mul_of_nonneg_left h.width (by positivity)
    _ ≤ log r.N := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) ha
    _ ≤ _ := le_mul_of_one_le_left (Real.log_nonneg ns) dn

lemma charge_nonneg (h2 : two ∈ E) {Y : r.idx → Ridge.Report}
    (hh : ∀ i, 0 ≤ (Y i).height) (he : ∀ i, (Y i).entropy ≤ r.K)
    {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ r.charge R Y := by
  apply add_nonneg
  · apply finsum_nonneg
    intro i
    have ha := (h.valid i).speed
    have hh := hh i
    have he := sub_nonneg.mpr (he i)
    have hc := (r.bin i).c.arch_pos
    positivity
  · apply mul_nonneg hR
    have hk := h.K_nonneg h2
    have hl : 0 ≤ log (1 + Nat.card r.idx) := Real.log_nonneg (by simp)
    unfold omega
    positivity

end Valid

end Request

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
