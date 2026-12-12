module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameFamily
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Rescaling
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Horizontal transport of a filtration along a formal arc
-/

open PowerSeries Matrix
open scoped LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

variable {K : Type} [Field K] [CharZero K] {n : Type} [DecidableEq n] [Fintype n]

variable {L : Type} [Field L] {Y : Type*} {I : Type} [Fintype I]

namespace FrameFamily.ArcFrame

variable {w : ArcCoordinates K L Y I} {r : FrameFamily w n} {a : I → K} (W : r.ArcFrame a)

private def response (D : Derivation ℚ K⟦X⟧ K⟦X⟧) : Sq n K⟦X⟧ :=
  ∑ i, D (w.path a i) • W.ω i

private lemma response_ds : W.response dsA = W.weave.ω :=
  Finset.sum_congr rfl fun _ _ => congrArg (· • _) (w.path_D ..)

private lemma lower (h : w.Wide) (D) :
    (framed W.weave.G W.weave.e).Griff (cov D (W.response D)) :=
  (W.legal h).lowers D _ (W.g_yarn.chain D)

private lemma curvature (h : w.Wide) (D : Derivation ℚ K K) :
    W.weave.ω.map (baseA D) + W.response (baseA D) * W.weave.ω =
      (W.response (baseA D)).map dsA + W.weave.ω * W.response (baseA D) := by
  rw [← W.response_ds]
  exact (W.legal h).mixed (baseA D) dsA _ _
    (fun i => (W.ω_yarn i).chain _) (fun i => (W.ω_yarn i).chain _)
    (fun _ => (dsA_baseA D _).symm)

private lemma response_center (D : Derivation ℚ K K) :
    (W.response (baseA D)).map constantCoeff = r.A D := by
  simp only [A,response,← W.ω₀]
  ext
  simp only [Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.smul_apply,
    smul_eq_mul,map_mul,constantCoeff_baseA]
  simp [ArcCoordinates.path]

theorem griff (h : w.Wide) (d) :
    W.weave.F.Griff (covL r.A d) := by
  cases d with
  | none =>
    refine W.weave.arc W.ready ?_
    rw [← W.response_ds]
    exact W.lower h _
  | some D =>
    rw [covL,← W.response_center]
    exact W.weave.base W.ready _ _ (W.lower h _) (W.curvature h D)

theorem sp : W.weave.F.sp = r.flag := by
  rw [W.ready.sp,flag,← W.g₀]; rfl

theorem flag_griff (h : w.Wide) (D : Derivation ℚ K K) : r.flag.Griff (covK r.A D) := by
  rw [← (r.arcFrame 0).sp]; exact ((r.arcFrame 0).griff h (some D)).sp

theorem zero (W : r.ArcFrame 0) :
    W.weave.F = r.flag.vecScale (algebraMap _ _) :=
  W.weave.idle (by simp [weave]) (W.g_yarn.zero r.g_home)

theorem resize (h : w.Wide) {b : I → K} (t : Kˣ) (hb : b = (t : K) • a) (V : r.ArcFrame b)
    (i : ℤ) (v : n → K⸨X⸩) :
    LaurentSeries.rescale t ∘ v ∈ V.weave.F i ↔ v ∈ W.weave.F i := by
  apply W.weave.resize_mem V.weave t _
    (W.g_yarn.resize h hb V.g_yarn).symm rfl
  have eq i := ((W.ω_yarn i).resize h hb (V.ω_yarn i)).symm
  have re (x) : PowerSeries.rescale (t : K) (C x) = C x := by
    ext j; cases j <;> simp [coeff_rescale,coeff_C]
  simp_rw [weave,eq]
  ext k l : 1
  simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.sum_apply,smul_eq_mul,
    map_sum,map_mul,Finset.mul_sum,re]
  exact Finset.sum_congr rfl fun j _ => by rw [hb]; simp [mul_assoc]
