module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ScalarQuotient
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.MatchedFactors
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# The trace quotient of two matched factors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec Tangent Coefficients Filter _root_.Topology

variable [Current] {S D U : Hall} {e : Edge D.A U.A} {j : Hom S D}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]

open scoped Kronecker

section
variable {R : Type} [CommRing R]

omit [Current]

def traceRow (A : Matrix n n R) : Matrix Unit (n × n) R :=
  replicateRow Unit A.vec

lemma trace_tensor (A : Matrix n n R) (g h : GL n R) :
    traceRow A * (glTens (g, glDual h)).val =
      traceRow ((h⁻¹).val * A * g.val) := by
  ext i j
  have e := vec_vecMul_kronecker (h⁻¹).valᵀ A g.val
  rw [transpose_transpose] at e
  exact congrFun e j

omit [Fintype n] [DecidableEq n] in
lemma map_traceRow {R' : Type} [CommRing R'] (f : R →+* R') (A : Matrix n n R) :
    (traceRow A).map f = traceRow (A.map f) := rfl

lemma trace_tensor_gl (A g h : GL n R) :
    traceRow A.val * (glTens (g, glDual h)).val = traceRow (h⁻¹ * A * g).val :=
  trace_tensor ..

omit [Fintype n] [DecidableEq n] in
lemma trace_cont : Continuous (traceRow (R := ℂ) (n := n)) :=
  continuous_matrix fun _ _ => continuous_id.matrix_elem _ _

end

def MatchedFactors.trace [Nonempty n] {L R : Coeff U n} (T : MatchedFactors e L R j)
    (grade : L.grade = R.grade) :
    ScalarLimit e j (L.tensor R.dual) where
  dR := traceRow 1
  filt := by
    rintro ⟨i,y⟩ p
    change 0 < L.grade i + - R.grade y at p
    rw [grade] at p
    exact Matrix.one_apply_ne (show y ≠ i by rintro rfl; simp at p)
  β s a := traceRow (T.match_ s a).val
  nonzero s a h := (T.match_ s a).ne_zero
    (Matrix.ext fun i y => congrFun (congrFun h ()) (y,i))
  ar s t a b r := by
    rw [map_traceRow,map_traceRow]
    let p := a.up b (j.send rfl rfl r)
    change traceRow (GeneralLinearGroup.map ρ (T.match_ t b)).val *
      (glTens (L.tr _ _ p, glDual (R.tr _ _ p))).val = _
    rw [trace_tensor_gl, mul_assoc, ← T.ar s t a b r, inv_mul_cancel_left]
    rfl
  cmp s a := by
    rw [map_traceRow (S.eval s),Matrix.map_one]
    · refine ((trace_cont.comp Units.continuous_val).tendsto (1 : GL n ℂ) |>.comp
        (T.cmp s a)).congr fun i => ?_
      exact (trace_tensor_gl (GeneralLinearGroup.map η (T.match_ s a))
        (L.P (a.lift i)) (R.P (a.lift i))).symm
    · exact map_zero _
    · exact map_one _
  turn s a := by
    change (_ : Matrix Unit _ _) *
        (glTens (L.tr _ _ a.inertia, glDual (R.tr _ _ a.inertia))).val = _
    rw [(T.turn s a).1,(T.turn s a).2,map_one]
    rw [show glTens (1,1) = _ from map_one _, Units.val_one, Matrix.mul_one]
