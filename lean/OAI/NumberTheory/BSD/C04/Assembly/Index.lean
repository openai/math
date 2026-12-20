module

public import OAI.NumberTheory.BSD.C04.WallExp
public import OAI.NumberTheory.BSD.C04.GRW
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Star

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

/-- Matrix and scalar widths. -/
abbrev State (ι : Type*) := Herm ι ℚ × ℝ

variable {ι : Type*}

/-- Widths of a nonzero tape. -/
def State.Ok (x : State ι) : Prop := x.1.PD ∧ 0 < x.2

/-- Required rank at these widths (also defined in the degenerate cases). -/
def State.rank [Finite ι] (x : State ι) : ℝ := (x.1.delta : ℝ) * max x.2 0

abbrev TIndex (ι : Type*) (pr : Set Nat.Primes) := WallExp ι ℚ × (pr →₀ ℝ)

variable {pr : Set Nat.Primes}

namespace TIndex

/-- Width decrement. -/
def deg : TIndex ι pr →+ State ι :=
  AddMonoidHom.prodMap WallExp.weight Finsupp.degree

theorem deg_fst (x : TIndex ι pr) : (deg x).1 = WallExp.weight x.1 := rfl
theorem deg_snd (x : TIndex ι pr) : (deg x).2 = Finsupp.degree x.2 := rfl

/-- Supported on a single wall. -/
def wall (w : Wall ι) : ℚ →+ TIndex ι pr where
  toFun s := (Finsupp.single w s, 0)
  map_zero' := by simp
  map_add' _ _ := by simp [Finsupp.single_add]

/-- Supported on a single prime. -/
def prime (p : pr) : ℝ →+ TIndex ι pr where
  toFun s := (0, Finsupp.single p s)
  map_zero' := by simp
  map_add' _ _ := by simp [Finsupp.single_add]

@[simp] theorem wall_fst (w : Wall ι) (s : ℚ) :
    (wall (pr := pr) w s).1 = Finsupp.single w s := rfl

@[simp] theorem wall_snd (w : Wall ι) (s : ℚ) : (wall (pr := pr) w s).2 = 0 := rfl

@[simp] theorem prime_fst (p : pr) (s : ℝ) : (prime (ι := ι) p s).1 = 0 := rfl

@[simp] theorem prime_snd (p : pr) (s : ℝ) :
    (prime (ι := ι) p s).2 = Finsupp.single p s := rfl

@[simp] theorem deg_wall (w : Wall ι) (s : ℚ) :
    deg (wall (pr := pr) w s) = (s • w.sq ℚ, 0) := by
  apply Prod.ext <;> simp [deg_fst, deg_snd]

@[simp] theorem deg_prime (p : pr) (s : ℝ) :
    deg (prime (ι := ι) p s) = (0, s) := by
  apply Prod.ext <;> simp [deg_fst, deg_snd, Finsupp.degree_single]

@[simp] theorem wall_nonneg (w : Wall ι) (s : ℚ) :
    0 ≤ wall (pr := pr) w s ↔ 0 ≤ s :=
  (and_iff_left (le_refl _)).trans Finsupp.single_nonneg

@[simp] theorem prime_nonneg (p : pr) (s : ℝ) :
    0 ≤ prime (ι := ι) p s ↔ 0 ≤ s :=
  (and_iff_right (le_refl _)).trans Finsupp.single_nonneg

end TIndex

namespace GRW

/-- Starting widths of a finite diagram. -/
def base (g : GRW) : State (Fin g.g) :=
  ((g.R : ℚ) • 1, g.W)

/-- Widths after imposing conditions at an index. -/
def state (g : GRW) (x : TIndex (Fin g.g) pr) : State (Fin g.g) :=
  g.base - x.deg

@[simp] theorem state_zero (g : GRW) :
    g.state (pr := pr) 0 = g.base := by simp [state]

theorem state_add (g : GRW) (x y : TIndex (Fin g.g) pr) :
    g.state (x + y) = g.state x - y.deg := by
  rw [state, map_add, state, sub_sub]

end GRW

end OAI.NumberTheory.BSD.C04
