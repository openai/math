module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
public import OAI.MathematicalPhysics.NewtonianGravity.NC.Index
public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linear synthesis – interface

For use in Block CH. Here we work in the real symplectic group.
Inputs for approximation are root elements of bounded parameter,
or single-pair squeezes. Words use positive and negative generators;
Block CH implements each symbol approximately by a positive block of
letters. Controlling the growth of prefixes independently of approximation
precision is crucial.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.SK

open Filter NC

variable {d : ℕ}

/-- Root element or squeeze (expand the indicated axis). -/
abbrev Request (d : ℕ) := (Root d ⊕ Axis d) × RawQ

abbrev coeff (r : Request d) : ℝ := r.2.toRat

def Valid (n : ℕ) (r : Request d) : Prop :=
  match r.1 with
  | .inl _ => |coeff r| ≤ 1
  | .inr _ => 1 ≤ coeff r ∧ coeff r ≤ 2 ^ n

def dilate (x : Axis d) (u : ℝˣ) : Sp d ℝ :=
  match x with
  | .inl i => Sp.squeeze i u
  | .inr i => Sp.squeeze i u⁻¹

def target (r : Request d) : Sp d ℝ :=
  match r.1 with
  | .inl a => a.sp (coeff r)
  | .inr x => if h : coeff r ≠ 0 then dilate x (Units.mk0 _ h) else 1

abbrev Symbol (d : ℕ) := Option ((Root d ⊕ Fin d) × Bool)

def two : ℝˣ := Units.mk0 2 two_ne_zero

def gen (k : ℕ) : Symbol d → Sp d ℝ
  | none => 1
  | some (.inl a, neg) => a.sp (if neg then -(k : ℝ) else k)
  | some (.inr i, neg) => Sp.squeeze i (if neg then (two ^ k)⁻¹ else two ^ k)

def eval (k : ℕ) (w : List (Symbol d)) : Sp d ℝ :=
  (w.reverse.map (gen k)).prod

structure Good (k : ℕ) (P δ : ℝ) (n : ℕ) (r : Request d) (w : List (Symbol d)) : Prop where
  close : ‖(eval k w).clm - (target r).clm‖ ≤ ((2 : ℝ) ^ n) ^ (-P)
  bound (i : ℕ) : ‖(eval k (w.take i)).clm‖ ≤ (1 + |coeff r|) * ((2 : ℝ) ^ n) ^ δ
  inv_bound (i : ℕ) : ‖((eval k (w.take i))⁻¹).clm‖ ≤ (1 + |coeff r|) * ((2 : ℝ) ^ n) ^ δ

structure Solver (d k : ℕ) (P δ : ℝ) where
  cost : ℕ
  solve (n : ℕ) (r : Request d) : List (Symbol d)
  length (n r) : (solve n r).length = cost * (n + 1) ^ 2
  good : ∀ᶠ n in atTop, ∀ r, Valid n r → Good k P δ n r (solve n r)
  index {α : Type} {C : Ctx α} {n : α → ℕ} {r : α → Request d}
      (rn : Runs .nc C n) (pn : C.Poly n) (rr : Runs .nc C r) :
    Index .nc C (fun a => solve (n a) (r a))

def Contract : Prop :=
  ∀ d k : ℕ, 2 ≤ d → 0 < k → ∀ P δ : ℝ, 0 < δ → Nonempty (Solver d k P δ)

end OAI.MathematicalPhysics.NewtonianGravity.Three.SK
