module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TraceQuotient
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients

/-!
# Tensor quotient from matched boundary factors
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

open BinarySym

def MatchedFactors.sym {L R : Coeff U (Fin 2)} (T : MatchedFactors e L R j) (w : ℕ) :
    MatchedFactors e (L.sym w) (R.sym w) j where
  match_ s a := gl w (T.match_ s a)
  ar s t a b r := by
    rw [L.sym_tr,R.sym_tr,← gl_map, ← gl_map, ← map_mul, ← map_mul,T.ar s t a b r]
  cmp s a := by
    simp only [Coeff.sym_P, ← gl_map, ← map_inv, ← map_mul]
    simpa only [Function.comp_def,map_one] using (continuous_gl (m := w)).tendsto _ |>.comp (T.cmp s a)
  turn s a := by
    rw [L.sym_tr,R.sym_tr,(T.turn s a).1,(T.turn s a).2,map_one]
    exact ⟨rfl,rfl⟩

namespace CoefficientConstruction

variable {V : Panel 2 S k} {L : Coeff U n} {B : Bool → Coeff U (Fin 2)}
  (H : Link e L j V) (T : MatchedFactors e (B false) (B true) j)
  (g : (B false).grade = (B true).grade) (r : ℕ)

def tensorVariationLink : Link e (warp L B r) j V :=
  H.pre (((T.sym r).trace (congrArg (grade r) g)).pulse L)

omit [Current] [DecidableEq k] [Fintype k] [DecidableEq m] [Fintype m] in
lemma mul_cut {R : Type} [CommRing R] (G : Matrix k n R) (A : Matrix Unit m R) (i y) :
    (G * cutMatrix n A) i y = G i y.1 * A () y.2 := by
  simp [Matrix.mul_apply,cut_apply]

open Modularity.Pat

lemma tensorVariation_dR (i y) :
    (tensorVariationLink H T g r).dR i y =
      H.dR i y.1 * (if y.2.2 = y.2.1 then 1 else 0) :=
  mul_cut _ (traceRow 1) i y

lemma tensorVariation_beta (s a i y) :
    (tensorVariationLink H T g r).β s a i y =
      H.β s a i y.1 * DP.mat r (T.match_ s a).val y.2.2 y.2.1 :=
  mul_cut _ (traceRow (DP.mat r (T.match_ s a).val)) i y
