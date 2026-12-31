module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Short measurements of the leading wave

Deterministic input to the averaging calculation Rf9.1.
A query probes a single spatial snapshot by Wick polynomials of all finite degrees.
We compare to a prediction covariance that is itself close in operator norm
to a spectral model. Predicted linear values are zero. Quadratic values are
given by contracting the row with the covariance. In higher degree we only
need predictions on pure powers, so do not impose symmetry on Wick tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Set

/-- Positive-length tuple, indexed by length minus one. -/
def Spool (I : Type) : ℕ → Type
  | 0 => I
  | d+1 => I × Spool I d

def outerPow {I : Type} : (d : ℕ) → Arr I → Arr (Spool I d)
  | 0 => id
  | d+1 => fun x => outer x (outerPow d x)

/-- Scalar Wick polynomial with bilinear (possibly complex) variance. -/
def hermite : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, x, _ => x
  | d+2, x, v => x * hermite (d+1) x v - (d+1 : ℕ) * v * hermite d x v

abbrev Roll (I : Type) := (d : ℕ) → Arr (Spool I d)

/-- Wick tensor data for sampling. -/
structure Matches {I : Type} (a : Arr I) (c : Arr (I × I)) (r : Roll I) : Prop where
  one : r 0 = a
  two : r 1 = outer a a - c
  pure (d : ℕ) (x : Arr I) : FinSupp x →
    pair (outerPow d x) (r d) = hermite (d+1) (pair x a) (pair (outer x x) c)

structure Query (I : Type) where
  rows (d : ℕ) : Finset (Arr (Spool (Port I) d))

abbrev Query.one {I : Type} (Q : Query I) : Finset (FSeq 3 I) := Q.rows 0
abbrev Query.two {I : Type} (Q : Query I) : Finset (FPair I I) := Q.rows 1

section
open scoped Ultra.Grow

variable [Freq] {I : Type} {X : Indices}
local notation "N" => Freq.N

structure CheapQuery (Q : Hy (Query I)) : Prop where
  fin (d : ℕ) : Ev (∀ x ∈ Q.rows d, FinSupp x)
  card (d : ℕ) : Real.log ((Q.rows d).card + 2) ≲ₛ 1

/-- Correct readings to the accuracy suggested by independence.
We use a volume-scaled prediction C, as in `cov`.
Pairing convention: conj of row times data. -/
def Sample (Q : Hy (Query I)) (A : Hy (FSeq 3 I)) (C : Hy (FPair I I)) : Prop :=
  ∃ r : Hy (Roll (Port I)), Ev (Matches A ((N ^ 3)⁻¹ • C) r) ∧
    ∀ (d : ℕ) (x : Hy (Arr (Spool (Port I) d))), Ev (x ∈ Q.rows d) →
      ‖pair x (r d)‖ ≲ₛ ((bern N)⁻¹ ^ (d+1)) * wnorm 1 x

variable {Q : Hy (Query I)} {A : Hy (FSeq 3 I)} {C : Hy (FPair I I)}

theorem Sample.one (h : Sample Q A C) (x : Hy (FSeq 3 I)) (hx : Ev (x ∈ Q.one)) :
    ‖pair x A‖ ≲ₛ (bern N)⁻¹ * wnorm 1 x := by
  obtain ⟨r, hr, cost⟩ := h
  have m := cost 0 x hx
  rw [show 0+1 = 1 from rfl] at m
  simp only [pow_one] at m
  exact .trans (.of_ev_eq (hr.mono fun k => by rw [k.one]; rfl)) m

theorem Sample.two (h : Sample Q A C) (x : Hy (FPair I I)) (hx : Ev (x ∈ Q.two)) :
    ‖pair x (outer A A - (N ^ 3)⁻¹ • C)‖ ≲ₛ (N ^ 3)⁻¹ * wnorm 1 x := by
  obtain ⟨r, hr, cost⟩ := h
  refine .trans (.of_ev_eq ?_) ((cost 1 x hx).trans (.mul ?_ .rfl))
  · exact hr.mono fun k => by rw [k.two]; rfl
  · change (bern N)⁻¹ ^ 2 ≲ₛ _
    unfold bern
    vgrow [Freq.huge.pos]

structure Carrier (x : Hy (FSeq 3 I)) : Prop where
  capped : Ev (Capped N x)
  peak {p : Hy ℝ} : Dyad p → Peak subpow (lpBand p x) 1
  tail {p : Hy ℝ} : Dyad p → ¬ p ≐ₛ N → lpBand p x ≋ 0

structure MeasuredWave [Fintype I] (s : Hy (Sys I X)) (q : Hy (Spectrum I))
    (Q : Hy (Query I)) (A A' : Hy (ℝ → FSeq 3 I)) : Prop where
  real : Ev (∀ t ∈ Icc 0 1, vflipConj (A t) = A t)
  deriv : Ev (PathDerivOn (Icc 0 1) A A')
  cont : Ev (ContinuousOn A' (Icc 0 1))
  wave (t : Hy ℝ) : Ev (t ∈ Icc 0 1) → Carrier (A t)
  diff (t : Hy ℝ) : Ev (t ∈ Icc 0 1) → Carrier (A' t - s.lin N t (A t))
  measured (t : Hy ℝ) : Ev (t ∈ Icc 0 1) →
    ∃ C : Hy (FPair I I), Ev (PairCapped N C) ∧
      PairLittle (C - target N (qsum q t)) ∧ Sample Q (A t) C

end

class WaveMomentAPI : Prop where
  averages [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
    {s : Hy (Sys I X)} {q : Hy (Spectrum I)} (hs : Good s) (hq : Model s q) :
    ∃ Q : Hy (Query I), CheapQuery Q ∧ ∀ {A A' : Hy (ℝ → FSeq 3 I)},
      MeasuredWave s q Q A A' → Moments s A

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
