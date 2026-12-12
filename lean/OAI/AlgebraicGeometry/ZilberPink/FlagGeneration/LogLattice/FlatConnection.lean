module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Vertical
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.AnalyticExponents
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Derivatives
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberDerivations
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Integrability
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Localization

/-!
# Flatness of absolute connection matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

open Filter _root_.Topology PurePeriod
open scoped Matrix.Norms.Operator

namespace Stage

variable {s : P.Strip} {V : Coeff s.total.H n}
  {h : P.A[X]} {δ : n → ℤ} (t : Stage V h δ)

include t in
lemma commutate (a : Option ι) (k : ℕ) {N T : Matrix n n P.A[X]}
    (nEq : N.map s.ringMap = s.ringMap s.poly • conn V none)
    (tEq : T.map s.ringMap = s.ringMap s.poly ^ (k+1) • conn V a) :
    rate (P.lineD none) s.poly (k+1) T + N * T =
      s.poly ^ k • rate (P.lineD a) s.poly 1 N + T * N := by
  have q :
      (conn V a).map (s.total.partialD none) + conn V none * conn V a =
        (conn V none).map (s.total.partialD a) + conn V a * conn V none :=
    t.sound.flat_omega none a (s.total.partialD_comm _ _)
  have nEq' : N.map s.ringMap = s.ringMap s.poly ^ 1 • conn V none := by rw [nEq,pow_one]
  apply act_inj s.ringMap_injective
  dsimp only
  rw [act_add,act_add,Matrix.map_mul,Matrix.map_mul, mat_map_smul,map_pow,
    rate_map_cancel (s.partial_ringMap _) tEq,rate_map_cancel (s.partial_ringMap _) nEq',
    nEq,tEq,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_smul,smul_smul,smul_smul,
    ← pow_succ, ← pow_succ', ← pow_add, ← add_assoc, ← smul_add, ← smul_add,q]
