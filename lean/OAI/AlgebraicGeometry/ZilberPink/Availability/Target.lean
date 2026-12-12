module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ExternalComparison
public import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightDiagonal
public import OAI.AlgebraicGeometry.ZilberPink.Period.TensorConnection
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Growth

/-!
# Target readouts

The expression index, horizontal flag constraint, and comparison and
arithmetic readouts for calls to availability.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Period Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

section

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
variable (u : EmbeddingReturn H) (V : ArithmeticSystem 2 H n)

open scoped Classical in
def EmbeddingReturn.moveZ : GL n ℤ_[2] :=
  if h : V.Integral then h.trZ u.x u.y u.route else 1

lemma EmbeddingReturn.map_moveZ (h : V.Integral) :
    GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (u.moveZ V) = u.move V := by
  rw [moveZ, dite_eq_left h, h.up_trZ]
  rfl

end

variable [M : World] [Arith M]

/-- √k as a unit for large k. -/
def rootK (k : ★ℝ) : (★ℝ)ˣ := Units.mk0 (max 1 (sSqrt k)) (by positivity)

lemma rootK_ge_one (k : ★ℝ) : 1 ≤ (rootK k).val := le_max_left ..

lemma rootK_eq {k : ★ℝ} (h : 1 ≤ k) : (rootK k).val = sSqrt k := by
  have t := RealAPI.sq_sqrt (zero_le_one.trans h)
  have := RealAPI.sqrt_nonneg k
  exact max_eq_right (by nlinarith)

/-- Weight gauge (input w is the actual weight). -/
def weightGauge {i : Type} [DecidableEq i] [Fintype i] (k : ★ℝ) (w : i → ℤ) : GL i (★ℝ) :=
  weightDiag (-w) (rootK k)

variable (X : InternalSystem) (e : ★TensorExpr)

abbrev Head : Type := ★X.X.H.Mark
abbrev Jump : Type := ★(EmbeddingReturn X.X.H)

abbrev tplace (x : Head X) : X.Place := ✧(X.X.place x)

def LowJump (k : ★ℝ) (u : Jump X) : Prop :=
  Subpower k ☆(Real.log (2 + ‖X.X.place u.y‖))

def RightJump (x : Head X) (φ : ★(ℂ ≃+* ℂ)) (u : Jump X) : Prop :=
  ☆(u.x = x ∧ u.φ = φ.toRingHom ∧ X.X.Here u.y)

/-- Rendering gradings. -/
structure MarkGrades (d w : (X.track e).E → ℤ) : Prop where
  grade : (fun a => (d a : ★ℤ)) = asVec ℤ (X.track e).E ✧(wt e X.X.grade)
  weight : (fun a => (w a : ★ℤ)) = asVec ℤ (X.track e).E ✧(wt e X.X.weight)

variable [Finite (X.track e).E]

/-- Constraint on an admissible high active flag. -/
structure High {K : Type} [Field K] [CharZero K] (f : K →+* ★ℂ) (x : X.Place)
    (d : (X.track e).E → ℤ) (F : ModuleFlag K (X.track e).E) : Prop where
  good : F.Good
  high : FlagInterpolation.std d ≤ F
  griff (A) : TensorConnection f X e x A → ∀ D, F.Griff (covK A D)

/-- de Rham to Betti comparison at marking y. -/
def comparison (y : Head X) : GL (X.track e).E (★ℂ) :=
  asGL ℂ (X.track e).E ✧((pan X.X.V e).P y)

/-- First Hodge cocharacter at 2. -/
def chroma (y : Head X) : GL (X.track e).E (★ℂ) :=
  asGL ℂ (X.track e).E ✧(((pan X.X.V e).fiber y).mu twoU)

/-- Dormant target flag. -/
def asleep (d : (X.track e).E → ℤ) (y : Head X) : ModuleFlag (★ℂ) (X.track e).E :=
  push (comparison X e y).val (FlagInterpolation.std d)

/-- Active target flag. -/
def awake {K : Type} [Field K] (σ : K →+* ★ℂ)
    (F : ModuleFlag K (X.track e).E) (y : Head X) : ModuleFlag (★ℂ) (X.track e).E :=
  push (comparison X e y).val (F.vecScale σ)

abbrev landing (u : Jump X) : Head X := ✧u.y

variable [TwoAdic M]

/-- Arithmetic translation (from reference to landing). -/
def jumpMove (u : Jump X) : GL (X.track e).E (★ℤ_[2]) :=
  asGL ℤ_[2] (X.track e).E ✧(u.moveZ (pan X.X.V e).toArithmeticSystem)

/-- Target snapshot. -/
def target {K Pick : Type} [Field K] (σ : Pick → K →+* ★ℂ)
    (j : Pick → Jump X) : ComparisonFamily (.ofIn σ) (X.track e).E :=
  ComparisonFamily.fromPointComparison σ (X.track e).E fun p => ✧((⬡(j p)).shot (pan X.X.V e))

end OAI.AlgebraicGeometry.ZilberPink.Availability
