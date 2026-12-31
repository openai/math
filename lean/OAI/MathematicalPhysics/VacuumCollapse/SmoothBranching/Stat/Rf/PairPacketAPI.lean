module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairNoiseAPI

/-!
# Sharp pair estimate (Rf7)

Consider evolution along a remainder path r and a leading wave A,
with one column per noise slot. Its covariance initially matches a
model spectrum. In feedback accounting we need to handle stresses
arising from pairing A either with itself or with another field of
the expansion, keeping the sharp losses under control. Here:

* B is a field under a single insertion, driven by the interaction
  of A with a lower frequency field z and an additional small source.
* V₁ corresponds to the first-chaos piece of a cubic response field.
  We can work indirectly with a long part of V₁ (compare late in Rf7,
  column-root rule).
* `tabMean` is the resulting stress, also including the background
  source.

`PairPacketAPI` gives both the sharp estimate from the ledger and
the covariance comparison in operator norm. This is deterministic
and does not require any direct knowledge of the random fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Set

variable {I : Type} {X : Indices}

/-- Stress from pairs. -/
def Sys.tabMean {K : Type} [Fintype K] (s : Sys I X) (N t : ℝ) (r : FSeq 3 I)
    (A B V₁ : K → FSeq 3 I) : FSeq 3 I :=
  s.src N t
  + (∑ k, (s.q N t (A k) (A k) + (3 : ℂ) • s.c N t (low .hard N r) (A k) (A k)))
  + lpLow (N ^ (0.60 : ℝ)) (∑ k, (2 : ℂ) • s.q N t (A k) (B k + V₁ k))

attribute [irreducible] Sys.tabMean

abbrev ColPath (I K : Type) := ℝ → K → FSeq 3 I

/-- Capped continuous columns. -/
structure ColPath.Good {K : Type} (N T : ℝ) (A : ColPath I K) : Prop where
  cont (k : K) : ContinuousOn (fun t => A t k) (Icc 0 T)
  cap (t : ℝ) : t ∈ Icc 0 T → ∀ k, Capped N (A t k)

local notation "N" => Freq.N

section
variable [Freq] {K : Hy Type}

/-- The low frequency field for insertion, and its derivative. -/
structure InsertLow (T : Hy ℝ) (z z' : Hy (ℝ → FSeq 3 I)) : Prop where
  deriv : Ev (PathDerivOn (Icc 0 T) z z')
  cont : Ev (ContinuousOn z' (Icc 0 T))
  supp : Ev (∀ t ∈ Icc 0 T, Supported (fball (3 * N ^ (0.97 : ℝ))) (z t))
  supp' : Ev (∀ t ∈ Icc 0 T, Supported (fball (3 * N ^ (0.97 : ℝ))) (z' t))
  peak {t p : Hy ℝ} : Ev (t ∈ Icc 0 T) → Dyad p →
    Peak subpow (lpBand p (z t)) (Piece.z.size N p)
  peak' {t p : Hy ℝ} : Ev (t ∈ Icc 0 T) → Dyad p →
    Peak subpow (lpBand p (z' t)) (p * Piece.z.size N p)

variable (s : Hy (Sys I X)) (T : Hy ℝ) (r : Hy (ℝ → FSeq 3 I))

/-- Leading wave and its sharp operator price. -/
structure WaveRuns (A : Family (ColPath I K)) : Prop where
  deriv : Ev (∀ k, PathDerivOn (Icc 0 T) (fun t => A t k)
    (fun t => s.gen N .hard r t (A t k)))
  cap : Ev (∀ t ∈ Icc 0 T, ∀ k, Capped N (A t k))
  op {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → ColOpCost sharp (A t) 1

/-- Single insertion, with extra small forcing h. -/
structure InsertRuns (A : Family (ColPath I K)) (z : Hy (ℝ → FSeq 3 I))
    (B h : Family (ColPath I K)) : Prop where
  force : Ev (ColPath.Good N T h)
  deriv : Ev (∀ k, PathDerivOn (Icc 0 T) (fun t => B t k)
    (fun t => s.gen N .hard r t (B t k) +
      ((2 : ℂ) • s.q N t (A t k) (z t) + h t k)))
  cap : Ev (∀ t ∈ Icc 0 T, ∀ k, Capped N (B t k))
  hs {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → ColCost sharp (h t) N⁻¹

/-- Approximation by long columns and their evolution. -/
structure LongRuns (V₁ Y g : Family (ColPath I K)) : Prop where
  good : Ev (ColPath.Good N T V₁)
  force : Ev (ColPath.Good N T g)
  deriv : Ev (∀ k, PathDerivOn (Icc 0 T) (fun t => Y t k)
    (fun t => s.gen N .soft r t (Y t k) + g t k))
  cap : Ev (∀ t ∈ Icc 0 T, ∀ k, Capped N (Y t k))
  close {t : Hy ℝ} : Ev (t ∈ Icc 0 T) →
    OBall subpow 1 (Function.uncurry (V₁ t - Y t)) (N ^ (-1.7 : ℝ))
  long {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → OBall sharp 1 (Function.uncurry (Y t)) N⁻¹
  hs {t : Hy ℝ} : Ev (t ∈ Icc 0 T) → OBall sharp 1 (Function.uncurry (g t)) N⁻¹

end

class PairPacketAPI [Engine] [Spectral] : Prop where
  pay [Freq] [Later] {I : Type} [Fintype I] {X : Indices}
      {K : Hy Type} [∀ [UIdx], Fintype K] [Testable K]
      {s : Hy (Sys I X)} (hs : Good s)
      {q : Hy (Spectrum I)} (hq : Model s q)
      {T : Hy ℝ} {r r' : Hy (ℝ → FSeq 3 I)} (hr : Ev (StrongHist N T r r'))
      {A B h V₁ Y g : Family (ColPath I K)}
      {z z' : Hy (ℝ → FSeq 3 I)}
      (ha : WaveRuns s T r A)
      (hz : InsertLow T z z')
      (hb : InsertRuns s T r A z B h)
      (hv : LongRuns s T r V₁ Y g)
      (hinit : Match (qsum q 0) (A 0))
      (hi : InsertOK (A 0) (B 0)) :
    BillSharp s T r r' (fun t => s.tabMean N t (r t) (A t) (B t) (V₁ t)) ∧
    ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → CloseCov (qsum q t) (A t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
