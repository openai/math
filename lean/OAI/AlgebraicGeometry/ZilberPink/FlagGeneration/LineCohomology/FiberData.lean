module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.SplitPeriods
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.FiberCover
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# Filling the fiberVariation

The analytic data on a single line.
-/
open _root_.Topology Filter
open scoped Matrix.Norms.Operator
open Matrix LaurentPolynomial
open Polynomial hiding C eval₂
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {G : Geometry B} {n : Type} [DecidableEq n] [Fintype n]

variable (L : Line G n)
variable {p : B.H.Pt} {Y : Type} [TopologicalSpace Y] (V : View G p Y)

namespace View

lemma glow {y : ℂ → Y} {t v} (c : ContinuousAt y t)
    (a : AnalyticAt ℂ (V.z ∘ y) t) (d : HasDerivAt (V.z ∘ y) v t) :
    CoordinateMotion G.total (V.see ∘ y) t none v := by
  let f := V.see ∘ y
  have z : (fun s => G.H.eval (f s) (G.total.X none)) = V.z ∘ y :=
    funext fun s => V.coord (y s)
  have k (i) : (fun s => G.H.eval (f s) (G.total.X (some i))) =
      fun _ => p (B.X i) := by
    rw [← G.base_X]; exact funext fun s => congrArg (fun q => q (B.X i)) (V.base (y s))
  exact {
    cont := V.see.continuous.continuousAt.comp c
    hol := G.total.analyticAt (f := fun s => G.H.loc (f s)) (by
      intro i; change AnalyticAt ℂ (fun s => G.H.eval (f s) (G.total.X i)) t
      cases i
      · rwa [z]
      · rw [k]; exact analyticAt_const)
    here := z.symm ▸ d
    there := by
      rintro (_|i) e
      · exact (e rfl).elim
      · rw [k]; exact hasDerivAt_const _ _ }

lemma branch_glow {y : ℂ → Y} {t} (e : FiberVariation.Branch V.z y t) :
    CoordinateMotion G.total (V.see ∘ y) t none 1 :=
  V.glow e.1 (analyticAt_id.congr e.2.symm) ((hasDerivAt_id t).congr_of_eventuallyEq e.2)

end View

namespace Line

def fiberVariation : FiberVariation n Y where
  z := V.z
  nz := V.nz
  w := L.V.w
  P := L.split.P ∘ V.see
  δ := L.K.δ
  B := L.V.B
  F := L.V.flag ∘ V.see

namespace Setup
variable {L} {M : G.Choice} (h : L.Setup M)
include h

lemma cloud_der {y : ℂ → Y} {t v} (g : CoordinateMotion G.total (V.see ∘ y) t none v) :
    HasDerivAt (fun s => ((L.fiberVariation V).P (y s)).val)
      (v • ((G.eval p).eval (V.z (y t)))⁻¹ •
        (((L.fiberVariation V).P (y t)).val * (L.num p).map (·.eval (V.z (y t))))) t :=
  h.split_der g (V.base (y t)) (V.coord (y t))

lemma change_eq {x y} (e : V.z x = V.z y) :
    (L.fiberVariation V).change x y =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) (L.V.shift _ _ (V.loc_eq e)) := by
  change L.split.P (V.see y) * _ = _
  rw [h.split_sound.P_eq _ _ (V.loc_eq e)]
  exact mul_inv_cancel_right _ _

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma cloud_flag {x y} (e : V.z x = V.z y) :
    (L.fiberVariation V).F y = push ((L.fiberVariation V).change x y).val ((L.fiberVariation V).F x) := by
  rw [h.change_eq V e]
  change L.V.flag (V.see y) = _
  rw [Coefficients.Coeff.flag, h.coeff.P_eq _ _ (V.loc_eq e), Units.val_mul, push_mul]; rfl

lemma cloud_integral {x y} (e : V.z x = V.z y) :
    ∃ A : Matrix n n ℤ, ((L.fiberVariation V).change x y).val = A.map (Int.castRingHom ℂ) := by
  obtain ⟨A,hA⟩ := h.coeff.bettiIntegral _ _ (V.loc_eq e)
  rw [h.change_eq V e, ← hA]
  exact ⟨A.val, Matrix.ext fun i j => RingHom.congr_fun
    (Subsingleton.elim ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)) (A.val i j)⟩

lemma cloud_isom {x y} (e : V.z x = V.z y) :
    L.V.B.Isom ((L.fiberVariation V).change x y).val := by
  let A := (L.fiberVariation V).change x y
  let P := L.V.P (V.see x)
  have re : A.valᴴ = A.valᵀ := by
    obtain ⟨_,b⟩ := h.cloud_integral V e
    rw [b]; ext; simp
  have m : A.val * P.val = (L.V.P (V.see y)).val := by
    rw [h.coeff.P_eq _ _ (V.loc_eq e), ← h.change_eq V e]; rfl
  rw [Pairing.Isom,re]
  have u : IsUnit P.valᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]; exact P.isUnit
  rw [← u.mul_right_inj, ← P.mul_left_inj, ← mul_assoc, ← mul_assoc, ← transpose_mul,
    mul_assoc _ A.val P.val, m, h.coeff.pol]
  unfold P
  rw [h.coeff.pol]
  congr 1
  ext i j
  exact congrArg (fun q => q (L.V.J.val i j)) (V.loc_eq e).symm
