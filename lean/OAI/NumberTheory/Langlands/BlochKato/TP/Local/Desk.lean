module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Excellent
public import OAI.NumberTheory.Langlands.BlochKato.TP.RayOps

/-! # The ambient for marker-polynomial jets -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial

abbrev Q := ℕ × ℕ

/-- Context for the marker-polynomial calculus. -/
structure Desk where
  P : Type
  [add : AddCommGroup P]
  [lat : Lattice P]
  [ord : IsOrderedAddMonoid P]
  [vec : Module ℝ P]
  [pos : PosSMulMono ℝ P]
  pin : Pin →ₗ[ℝ] P
  pin_inf (a b) : pin (a ⊓ b) = pin a ⊓ pin b
  R : Type
  [ring : CommRing R]
  [red : IsReduced R]
  B : Budget R (Cost P)
  E : Point
  [modu : Module E.R R]
  [res : B.toSpectrum.Resonates E]
  [finite : B.FiniteLength E]
  A : Chart P
  w : Widths
  exc : Excellent A w B E
  T : ℕ → Film → ℝ → R
  ink (i) : (Bills.ink B E pin i (T i)).Realized

namespace Desk

attribute [instance] add lat ord vec pos ring red modu res finite

variable (D : Desk)

abbrev U := Cost D.P


theorem pin_mono : Monotone D.pin :=
  fun _ _ h => inf_eq_left.mp (by rw [← D.pin_inf, inf_eq_left.mpr h])

theorem closed : D.B.Closed := D.exc.radial.closed

theorem stone : D.E.Stone D.R := D.B.stone D.E

/-- Arch pole. -/
def H (i : ℕ) : D.U := poi i (D.pin Pin.H)

theorem H_nonneg (i : ℕ) : 0 ≤ D.H i :=
  poi_nonneg.mpr ((map_zero _).ge.trans (D.pin_mono Pin.H_nonneg))

/-- Upper and lower marker charges, and unit directions. -/
def hi (x : Q) : D.U →ₗ[ℝ] ℝ where
  toFun c := (c.2 x).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lo (x : Q) : D.U →ₗ[ℝ] ℝ where
  toFun c := (c.2 x).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hi_mono (x) : Monotone (D.hi x) := fun _ _ h => (h.2 x).1
theorem lo_mono (x) : Monotone (D.lo x) := fun _ _ h => (h.2 x).2

def top (x : Q) := mark D.P x (1,0)

def bot (x : Q) := mark D.P x (0,1)

def sh (x : Q) := mark D.P x (1,-1)

theorem top_nonneg (x) : 0 ≤ D.top x := mark_nonneg.mpr ⟨zero_le_one, le_rfl⟩
theorem bot_nonneg (x) : 0 ≤ D.bot x := mark_nonneg.mpr ⟨le_rfl, zero_le_one⟩

theorem sh_eq (x) : D.sh x = D.top x - D.bot x := by
  rw [top, bot, ← map_sub, sh]
  congr 1
  simp

theorem sh_le (x) : D.sh x ≤ D.top x := (D.sh_eq x).trans_le (sub_le_self _ (D.bot_nonneg _))

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem hi_mark (x y a) :
    D.hi x (mark D.P y a) = if y = x then a.1 else 0 := by
  simp [hi, Finsupp.single_apply]; split <;> simp

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem lo_mark (x y a) :
    D.lo x (mark D.P y a) = if y = x then a.2 else 0 := by
  simp [lo, Finsupp.single_apply]; split <;> simp

@[simp] theorem hi_poi (x i a) : D.hi x (poi i a) = 0 := rfl

@[simp] theorem hi_H (x i) : D.hi x (D.H i) = 0 := rfl

@[simp] theorem hi_inf (x c d) :
    D.hi x (c ⊓ d) = min (D.hi x c) (D.hi x d) := rfl

@[simp] theorem hi_sup (x c d) :
    D.hi x (c ⊔ d) = max (D.hi x c) (D.hi x d) := rfl

@[simp] theorem hi_top (x y) :
    D.hi x (D.top y) = if y = x then 1 else 0 := by simp [top]

@[simp] theorem hi_bot (x y) :
    D.hi x (D.bot y) = 0 := by simp [bot]

@[simp] theorem hi_sh (x y) :
    D.hi x (D.sh y) = if y = x then 1 else 0 := by simp [sh]

@[simp] theorem lo_poi (x i a) : D.lo x (poi i a) = 0 := rfl

@[simp] theorem lo_H (x i) : D.lo x (D.H i) = 0 := rfl

@[simp] theorem lo_inf (x c d) :
    D.lo x (c ⊓ d) = min (D.lo x c) (D.lo x d) := rfl

@[simp] theorem lo_sup (x c d) :
    D.lo x (c ⊔ d) = max (D.lo x c) (D.lo x d) := rfl

@[simp] theorem lo_top (x y) :
    D.lo x (D.top y) = 0 := by simp [top]

@[simp] theorem lo_bot (x y) :
    D.lo x (D.bot y) = if y = x then 1 else 0 := by simp [bot]

@[simp] theorem lo_sh (x y) :
    D.lo x (D.sh y) = if y = x then -1 else 0 := by simp [sh]

/-- Test all markers and arithmetic costs separately. -/
theorem le_of {c d : D.U} (hf : c.1 ≤ d.1)
    (hh : ∀ x, D.hi x c ≤ D.hi x d) (hl : ∀ x, D.lo x c ≤ D.lo x d) : c ≤ d :=
  ⟨hf,fun x => ⟨hh x,hl x⟩⟩

@[simp] theorem top_fst (x) : (D.top x).1 = 0 := rfl

@[simp] theorem bot_fst (x) : (D.bot x).1 = 0 := rfl

@[simp] theorem sh_fst (x) : (D.sh x).1 = 0 := rfl

theorem le_add_top {x : Q} {c d : D.U} {t : ℝ}
    (h : c ≤ d) (hx : D.hi x c ≤ D.hi x d + t) :
    c ≤ d + t • D.top x := by
  apply D.le_of
  · simpa using h.1
  · intro y
    by_cases he : x = y
    · subst y; simpa using hx
    · simpa [he] using D.hi_mono y h
  · intro y
    simpa using D.lo_mono y h

theorem le_add_bot {x : Q} {c d : D.U} {t : ℝ}
    (h : c ≤ d) (hx : D.lo x c ≤ D.lo x d + t) :
    c ≤ d + t • D.bot x := by
  apply D.le_of
  · simpa using h.1
  · intro y
    simpa using D.hi_mono y h
  · intro y
    by_cases he : x = y
    · subst y; simpa using hx
    · simpa [he] using D.lo_mono y h

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
