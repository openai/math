module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberData
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.Evaluation

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Functions and forms

Interpret the page in Betti coordinates.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

namespace Line
variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

variable (y : Y)

/-- Function in Betti coordinates at y. -/
def bell : Col n ℂ →ₗ[ℂ] n → ℂ :=
  ((L.fiberVariation V).P y).val.mulVecLin.comp (evalColumn (V.z y))

/-- Differential coefficient (for dz). -/
def note : Col n ℂ →ₗ[ℂ] n → ℂ :=
  ((G.eval p).eval (V.z y))⁻¹ • L.bell V y

lemma bell_eq (x) : L.bell V y x = ((L.fiberVariation V).P y).val *ᵥ evalColumn (V.z y) x := rfl
lemma note_eq (x) : L.note V y x = ((G.eval p).eval (V.z y))⁻¹ • L.bell V y x := rfl

lemma bell_agrees (x) : (L.fiberVariation V).Agrees fun t => L.bell V t x := by
  intro s t e
  dsimp only
  change V.z s = V.z t at e
  rw [bell_eq,bell_eq,e,FiberVariation.change, mulVec_mulVec, ← Units.val_mul,
    inv_mul_cancel_right]

lemma note_agrees (x) : (L.fiberVariation V).Agrees fun t => L.note V t x := by
  intro s t e
  dsimp only
  change V.z s = V.z t at e
  rw [note_eq,note_eq,e,mulVec_smul, ← bell_agrees L V x s t e]

lemma laurentEval_g :
    laurentEval (V.z y) (L.page p).g = (G.eval p).eval (V.z y) :=
  laurentEval_poly (V.nz y) _

lemma laurentEval_N :
    (L.page p).N.map (laurentEval (V.z y)) = (L.num p).map (·.eval (V.z y)) :=
  Matrix.ext fun _ _ => laurentEval_poly (V.nz y) _

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma diff_bell {y : ℂ → Y} {t v} (c : ContinuousAt y t)
    (a : AnalyticAt ℂ (V.z ∘ y) t) (d : HasDerivAt (V.z ∘ y) v t)
    (x : Col n ℂ) :
    HasDerivAt (fun s => L.bell V (y s) x)
      (v • L.note V (y t) ((L.page p).D x)) t := by
  have dp : HasDerivAt (fun s => evalColumn (V.z (y s)) x) (v • evalColumn (V.z (y t)) (dzCol x)) t :=
    hasDerivAt_pi.mpr fun i =>
      ((laurentEval_der (show (V.z ∘ y) t ≠ 0 from V.nz (y t)) (x i)).comp t d).congr_deriv (mul_comm _ _)
  apply (der_mulVec (h.cloud_der V (V.glow c a d)) dp).congr_deriv
  rw [note_eq,bell_eq,LaurentComplex.D_eq,map_add,evalColumn_smul,laurentEval_g,evalColumn_mat,laurentEval_N,
    mulVec_add,mulVec_smul,mulVec_mulVec, mulVec_smul, smul_add, inv_smul_smul₀ (V.mem _),
    smul_add, smul_mulVec, smul_mulVec, add_comm]

lemma der_bell {y : ℂ → Y} {t} (e : FiberVariation.Branch V.z y t) (x : Col n ℂ) :
    HasDerivAt (fun s => L.bell V (y s) x) (L.note V (y t) ((L.page p).D x)) t :=
  (h.diff_bell V e.1 (analyticAt_id.congr e.2.symm)
    ((hasDerivAt_id t).congr_of_eventuallyEq e.2) x).congr_deriv (one_smul ..)

lemma hol_note {y : ℂ → Y} {t} (e : FiberVariation.Branch V.z y t) (x : Col n ℂ) :
    DifferentiableAt ℂ (fun s => L.note V (y s) x) t :=
  ((((analytic_poly (G.eval p) _).comp (analyticAt_id.congr e.2.symm)).inv
    (V.mem (y t))).differentiableAt).smul (h.der_bell V e x).differentiableAt
