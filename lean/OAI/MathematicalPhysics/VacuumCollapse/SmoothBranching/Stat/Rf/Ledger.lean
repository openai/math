module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.EnergyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.VertexDefs

/-!
# Rf8: feedback accounting

For the remainder equation, which terms are estimated how? This file defines:
* The realized fields tagged by `Piece`, their amplitude estimates `Amp`.
* `Sys.due`, `Sys.tab`: the part falling to statistical estimates.
* `Cheap`: terms with power savings in raw and response Sobolev spaces.
* `BillSharp`: the sharp estimate we seek for a mean stress.
* `Posted`: an estimate modulo cheap errors.

In the split into a remainder r and several statistical pieces adding to a field V,
we write (ignoring projection errors)

    D (r+V) = Kᵣ r + due + surplus
    D r = Kᵣ r + tab + surplus

where D is ∂t minus the unperturbed generator and Kᵣ is the soft insertion
operator (`ins`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro Ultra Set

variable {I : Type} {X : Indices}

set_option backward.isDefEq.respectTransparency.types false in
/-- Statistical fields in Rf. Respectively, A, Z, B_H, B_S, W. -/
inductive Piece
  | a | z | h | v | w
deriving DecidableEq, Fintype, Inhabited

def Piece.flavor : Piece → Flavor
  | .a | .h => .hard
  | .z | .v | .w => .soft

/-- Add the pieces. -/
def combine : (Piece → FSeq 3 I) →ₗ[ℂ] FSeq 3 I :=
  ∑ i, LinearMap.proj i

theorem combine_apply (v : Piece → FSeq 3 I) :
    combine v = ∑ i, v i := by
  simp only [combine, LinearMap.sum_apply, LinearMap.proj_apply]

set_option backward.isDefEq.respectTransparency.types false in
theorem Piece.sum_eq {A : Type*} [AddCommMonoid A] (f : Piece → A) :
    ∑ i, f i = f .a + f .z + f .h + f .v + f .w := by
  rw [show (Finset.univ : Finset Piece) = {.a, .z, .h, .v, .w} by decide]
  simp [add_assoc]

theorem combine_eq (v : Piece → FSeq 3 I) :
    combine v = v .a + v .z + v .h + v .v + v .w := by
  rw [combine_apply, Piece.sum_eq]

/-- C¹ curves of realized fields. -/
structure RunPieces (N T : ℝ) (v v' : ℝ → Piece → FSeq 3 I) : Prop where
  deriv (i) : PathDerivOn (Icc 0 T) (v · i) (v' · i)
  cont (i) : ContinuousOn (v' · i) (Icc 0 T)
  capped {t} : t ∈ Icc 0 T → ∀ i, Capped N (v t i)
  capped' {t} : t ∈ Icc 0 T → ∀ i, Capped N (v' t i)

/-- Strong admissibility with a particular choice of derivative. -/
structure StrongHist (N T : ℝ) (r r' : ℝ → FSeq 3 I) : Prop
    extends Admissible N (radius N) T r where
  deriv : PathDerivOn (Icc 0 T) r r'
  cont' : ContinuousOn r' (Icc 0 T)
  capped {t} : t ∈ Icc 0 T → Capped N (r t)
  capped' {t} : t ∈ Icc 0 T → Capped N (r' t)
  flip' {t} : t ∈ Icc 0 T → vflipConj (r' t) = r' t
  bound' {t} : t ∈ Icc 0 T → Ball (vsob (-0.495)) (r' t) (radius N ^ 2 / N)

namespace Sys

variable (s : Sys I X) (N t : ℝ) (r : FSeq 3 I) (v v' : Piece → FSeq 3 I)

/-- Influence of potential, piece by piece. -/
def influ (i : Piece) : FSeq 3 I :=
  s.ins N i.flavor t r (v i)

/-- Statistical share of the nonlinearity. -/
def due : FSeq 3 I :=
  let q := s.q N t
  let c := s.c N t
  let a := v .a
  let z := v .z
  let h := v .h
  s.src N t
  + (q a a + (3 : ℂ) • c (low .hard N r) a a)
  + (2 : ℂ) • q a z
  + c a a a
  + (2 : ℂ) • q (lpLow (N ^ (0.97 : ℝ)) z) h
  + lpLow (N ^ (0.60 : ℝ)) ((2 : ℂ) • q a (h + v .v))
  + combine (s.influ N t r v)

/-- After moving the statistical fields to the right hand side. -/
def tab : FSeq 3 I :=
  s.due N t r v - (combine v' - s.lin N t (combine v))

/-- Remaining deterministic nonlinearities in the cubic Taylor expansion,
after extracting the soft insertion and `due`. -/
def surplus : FSeq 3 I :=
  let x := r + combine v
  s.src N t + s.q N t x x + s.c N t x x x - s.ins N .soft t r r - s.due N t r v

end Sys

/-! ## Amplitudes -/

/-- Soft dyadic amplitude costs. -/
def Piece.size (i : Piece) (N p : ℝ) : ℝ :=
  match i with
  | .a => 1
  | .z => p ^ (0.5 : ℝ) * N ^ (-1.5 : ℝ)
  | .h => N ^ (-0.73 : ℝ)
  | .v => p ^ (1.5 : ℝ) * N ^ (-2.44 : ℝ)
  | .w => p ^ (1.5 : ℝ) * N ^ (-2.69 : ℝ)

def Piece.dsize (i : Piece) (N p : ℝ) : ℝ :=
  if i = .z then p * i.size N p else i.size N p

variable [Freq]
local notation "N" => Freq.N

def Piece.InBand (i : Piece) (p : Hy ℝ) : Prop :=
  match i with
  | .a | .h => p ≐ₛ N
  | .z | .v | .w => N ^ (0.46 : ℝ) ≲ₛ p ∧ p ≲ₛ N

variable (s : Hy (Sys I X))

/-- Realized amplitude bounds at time t (on the fields and their
D derivatives). Soft price throughout the band; tiny tails; and
the leading field is sharp rapid with a logarithmic loss. -/
structure Amp (t : Hy ℝ) (v v' : Hy (Piece → FSeq 3 I)) : Prop where
  peak (i : Piece) {p : Hy ℝ} : Dyad p → Peak subpow (lpBand p (v i)) (i.size N p)
  peakD (i : Piece) {p : Hy ℝ} : Dyad p →
    Peak subpow (lpBand p (v' i - s.lin N t (v i))) (i.dsize N p)
  tail (i : Piece) {p : Hy ℝ} : Dyad p → ¬ i.InBand p → lpBand p (v i) ≋ 0
  tailD (i : Piece) {p : Hy ℝ} : Dyad p → ¬ i.InBand p → lpBand p (v' i - s.lin N t (v i)) ≋ 0
  rapid {p : Hy ℝ} : Dyad p → ∀ j : ℝ,
    Peak sharp (lpBand p (v .a)) (Real.log N ^ (0.7 : ℝ) * wt N p ^ j)

/-! ## Stress bounds -/

/-- Power-small raw cost. -/
def CheapAt (u : Hy (FSeq 3 I)) : Prop :=
  RBall subpow.Little (vsob (-0.465)) u N⁻¹

variable (T : Hy ℝ)

/-- Power-small response cost. -/
def CheapResponse (m : Hy (ℝ → FSeq 3 I)) : Prop :=
  ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Icc 0 T) →
    RBall subpow.Little (vsob 0.505) (respond (s.lin N) 0 m t) N⁻¹

/-- Power-small in both norms. -/
structure Cheap (m : Hy (ℝ → FSeq 3 I)) : Prop where
  raw {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → CheapAt (m t)
  resp : CheapResponse s T m

/-- Sharp estimates for a stress m on a remainder path. -/
structure BillSharp (r r' m : Hy (ℝ → FSeq 3 I)) : Prop where
  cont : Ev (ContinuousOn m (Icc 0 T))
  capped : Ev (∀ t ∈ Icc 0 T, Capped N (m t))
  /-- Discounted raw bound. -/
  raw {k B : Hy ℝ} : Ev (1 ≤ k) → Ev (1 ≤ B) →
    Ev (∀ t ∈ Icc 0 T, N * wnorm 1 (r t) ≤ B * Real.exp (k * t)) →
    Ev (∀ t ∈ Icc 0 T, N * wnorm (vsob (-1)) (r' t) ≤ k * (B * Real.exp (k * t))) →
    ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Icc 0 T) →
      OBall sharp 1 (m t) (B * Real.exp (k * t) / N)
  /-- Stronger response if low norms are sharp throughout. -/
  resp :
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp 1 (r t) N⁻¹) →
    (∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → OBall sharp (vsob (-1)) (r' t) N⁻¹) →
    ∀ ⦃t : Hy ℝ⦄, Ev (t ∈ Icc 0 T) →
      OBall sharp (vsob 0.9) (respond (s.lin N) 0 m t) (radius N / N)

/-- Paid modulo cheap errors. -/
def Posted (r r' m : Hy (ℝ → FSeq 3 I)) : Prop :=
  ∃ M : Hy (ℝ → FSeq 3 I), BillSharp s T r r' M ∧ Cheap s T (m - M)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
