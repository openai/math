module

public import OAI.NumberTheory.Langlands.PosReal
public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.EntropyGate
public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import Mathlib.Analysis.Real.Sqrt

/-!
# Stages in replication

At stage `n` use the geometry on labels repeated 2^n times.
`repScale d n` *multiplies* distances, so square of this factor multiplies
longitudes, degree values and pairings. States themselves are in original
units; no rescaling inside `State`. Total temperature shifts still use the
same parameter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab

variable {K : LabelKit} {G : Geo K} {A B : Lab K}

/-- Single doubling. -/
def doubling : KitFun K K where
  obj A := A.prod A
  map f := f.prod f
  pairMap A B := (Gate.shuffle A A B B).toMap
  Coord := Bool
  read i x := match i with
    | false => x.1
    | true => x.2
  read_map := by rintro _ _ (_|_) <;> intros <;> rfl
  read_pairMap := by rintro _ _ (_|_) <;> intros <;> rfl
  read_ext h := Prod.ext (h false) (h true)

/-- The repetition functor. -/
def rep : ℕ → KitFun K K
  | 0 => .id _
  | n+1 => (rep n).seq doubling

variable (d : PosReal)

/-- Distance multiplier. -/
def repScale (n : ℕ) : ℝ := d.val * ((Real.sqrt 2)⁻¹) ^ n

theorem repScale_pos (n : ℕ) : 0 < repScale d n := by exact mul_pos d.property (by positivity)

@[simp] theorem repScale_zero : repScale d 0 = d := by simp [repScale]

theorem repScale_succ (n : ℕ) :
    repScale d (n + 1) = repScale d n * (Real.sqrt 2)⁻¹ := by rw [repScale, pow_succ, ← mul_assoc]; rfl

theorem repScale_sq (n : ℕ) :
    repScale d n ^ 2 = d.val ^ 2 * ((2 : ℝ) ^ n)⁻¹ := by
  rw [repScale, mul_pow, pow_right_comm _ n 2, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]

/-- Tensor in stage coordinates. -/
def repTens {n} (x : State G (rep n A)) (y : State G (rep n B)) :
    State G (rep n (A.prod B)) :=
  push ((rep n).mul ..) (x ⊗ₑ y)

/-- Transition map for a single doubling. -/
def repNext {n} (x : State G (rep n A)) : State G (rep (n+1) A) := x ⊗ₑ x

section

variable {S : ℕ → Type*} (s : ∀ n, S n) (step : ∀ {n}, S n → S (n+1)) {n m : ℕ}

/-- Iterate from stage `n`; use default values earlier. -/
def atStages (u : S n) (m) : S m :=
  if h : n ≤ m then
    Nat.leRec (motive := fun i _ => S i) u (fun _ _ => step) h
  else s m

theorem atStages_self (u : S n) : atStages s step u n = u := by
  rw [atStages, dite_eq_left le_rfl, Nat.leRec_self]

theorem atStages_succ (u : S n) (h : n ≤ m) :
    atStages s step u (m+1) = step (atStages s step u m) := by
  rw [atStages, dite_eq_left (Nat.le_succ_of_le h), Nat.leRec_succ _ _ h, atStages, dite_eq_left h]

end

/-- Sequence of repetitions of `x` in later stages. -/
def repFurther {n} (x : State G (rep n A)) (m) : State G (rep m A) :=
  atStages (S := fun i => State G (rep i A)) 0 repNext x m

@[simp] theorem repFurther_self {n} (x : State G (rep n A)) : repFurther x n = x :=
  atStages_self ..

theorem repFurther_succ {n m} (x : State G (rep n A)) (h : n ≤ m) :
    repFurther x (m+1) = repNext (repFurther x m) :=
  atStages_succ _ _ _ h

end OAI.NumberTheory.Langlands.BlochKato
