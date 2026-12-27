module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Key
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Table.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Fit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Index
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Factorial.Factorial

/-!
# Spacing pencils and estimates
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common Filter

open P2 Masks

/-- The global pencil associated to one spacing, with identification
of the point set. -/
structure Pipe (M : Dyad) where
  P : Pencil
  fit : P.Fit
  coded : P.Coded
  pts : T Ω ≃ P.Point
  degree : P.deg = 2 * M.m^2

variable (M : Dyad)

/-- For depth u on the whole grid, this is the slot width a. -/
def Dyad.width (u : ℚ) : ℚ := u * M.m^2

lemma Dyad.width_pos {u : ℚ} (hu : 0 < u) : 0 < M.width u := by
  have := M.m_pos
  unfold Dyad.width
  positivity

variable {M} {I : Type}

namespace Pipe

variable (g : Pipe M) (u : ℚ)

def table (R : Grid M Ω I) : Table g.P (M.width u) I where
  pt i := g.pts (R.p i)
  dep _ := u

lemma table_pt (R : Grid M Ω I) (i) :
    (g.table u R).pt i = g.pts (R.p i) := rfl

lemma table_dep (R : Grid M Ω I) (i) :
    (g.table u R).dep i = u := rfl

abbrev S (k : ℕ) := g.P.power (M.width u) k

lemma S_floor (k : ℕ) : g.S u k = ⌊u/2 * k⌋₊ := by
  unfold S Pencil.power
  congr 1
  rw [Dyad.width, g.degree]
  have := M.m_pos
  push_cast
  field_simp

variable {u}

lemma eventual_S (hu : 0 < u) :
    ∀ᶠ n in atTop,
      let k := Nat.factorial n
      2 * (g.S u k : ℝ) = k * (u : ℝ) := by
  filter_upwards [Factorial.eventually_floor (show 0 ≤ u/2 by positivity)] with n hn
  dsimp only
  have : 2 * (g.S u n.factorial : ℚ) = n.factorial * u := by
    rw [g.S_floor, hn]
    ring
  exact_mod_cast this

lemma eventual_dvd (hu : 0 < u) (r : ℕ) (hr : 0 < r) :
    ∀ᶠ n in atTop, r ∣ g.S u (Nat.factorial n) := by
  filter_upwards [Factorial.eventually_nat (show 0 ≤ u/2/r by positivity)] with n hn
  obtain ⟨m, hm⟩ := hn
  have : ((r*m : ℕ) : ℚ) = u/2 * n.factorial := by
    rw [Nat.cast_mul, hm]
    field_simp
  rw [g.S_floor, ← this, Nat.floor_natCast]
  exact dvd_mul_right ..

lemma tendsto_S (hu : 0 < u) : Tendsto (fun n => g.S u (Nat.factorial n)) atTop atTop := by
  rw [tendsto_atTop]
  intro i
  filter_upwards [g.eventual_dvd hu (i+1) (by omega), g.eventual_S hu] with n hd he
  have : 0 < 2 * (g.S u n.factorial : ℝ) := he.symm ▸ by positivity
  exact (Nat.le_succ i).trans (Nat.le_of_dvd (by exact_mod_cast pos_of_mul_pos_right this (by norm_num)) hd)

end Pipe

/-- A uniform bill per unit depth for *all* grid masks.
Besides a fixed bill, we allow a fixed multiple of the exponent at 2. -/
structure Fare where
  base : Place ℚ →₀ ℝ
  nonneg : 0 ≤ base
  slope : ℝ
  slope_pos : 0 < slope

abbrev p2 : Nat.Primes := ⟨2, Nat.prime_two⟩

def Fare.bill (f : Fare) (M : Dyad) (u : ℚ) : Place ℚ →₀ ℝ :=
  (u:ℝ) • (f.base + Finsupp.single (.finite (ratPlace p2)) (f.slope * M.a))

def Pays (g : Pipe M) (f : Fare) : Prop :=
  ∀ {I : Type} [Fintype I] (R : Grid M Ω I) {u}, 0 < u →
    (g.table u R).Admissible (Pole.uniform (f.bill M u))

/-- In one complex sector: the mask for the given cells,
with period coordinates (digit+offset)/m. -/
def Grid.Shade (R : Grid M ℂ I) (W : Set (Cell M.m)) (v : Box) (A : Set I) : Prop :=
  ∀ i, ∃ d, R.p i = center v d ∧ (i ∈ A ↔ d ∈ W)

def Grid.Digit (R : Grid M ℂ I) (j : κ) (h : ℕ) (A : Set I) : Prop :=
  ∃ v, ‖v‖ ≤ 4 ∧ R.Shade {d | (d j).val.testBit h} v A

/-- Coupling estimate loss. h=0 is units digit. -/
def loss (C : ℝ) (u : ℚ) (h : ℕ) (d c : ℝ) : ℝ :=
  C * Real.sqrt (1 + (d+2*c)/u) / 2^h

/-- Coupling for each pair of bounded-offset grids in any complex sector.
No regularity in the choice of sector needed. -/
def Couples (g : Pipe M) (C : ℝ) : Prop :=
  ∀ (e : Ω →+* ℂ) {I : Type} [Fintype I] (R R' : Grid M Ω I)
    {u}, 0 < u →
    ∀ (j : κ) (h : ℕ) {A A' : Set I},
      (R.map e).Digit j h A → (R'.map e).Digit j h A' →
      ∀ {d c}, 0 ≤ d → 0 ≤ c →
        (g.table u R).CoupledOver (g.table u R') e A A' d c (loss C u h d c)

/-! ## Marker motion -/

def depth (N : ℕ) : ℚ := 1/(N:ℚ)^5

def Tracks {M : Dyad} (g : Pipe M) (N : ℕ) : Prop :=
  ∀ (e : Ω →+* ℂ) {I : Type} [Fintype I]
    (W : Set (Cell M.m)) {α : Type} [Finite α]
    (z : α → ℂ) (R : α → Grid M Ω I) (A : α → Set I),
    (∀ j, ∃ v : Box, ‖v - period.symm (z j)‖ ≤ Real.exp (-((N:ℝ)^25)) ∧
      ((R j).map e).Shade W v (A j)) →
    Proxy.Slide.Marker e N z (fun j => g.table (depth N) (R j)) A

structure Suite where
  pipe (M : Dyad) : Pipe M
  fare : Fare
  C : ℝ
  pos : 0 < C
  pays (M : Dyad) : Pays (pipe M) fare
  couples (M : Dyad) : Couples (pipe M) C
  tracks : ∀ᶠ N in atTop, ∀ M, Tracks (pipe M) N

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
