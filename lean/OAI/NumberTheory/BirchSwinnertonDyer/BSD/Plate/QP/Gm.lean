module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Winding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Multiplicative-group winding class

Marked via the unit circle. Logarithm formulas and power pullback.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
open BSD.Common Sing
open scoped Analytic

variable {R : Type} [CommRing R] (b : R →+* ℂ)
  {M A : Type} [AddCommGroup M] [CommRing A]

@[expose] def gmMark : CircleMark ((gm R).space.pt b) :=
  CircleMark.units.map (GS.Gm.homeo b).symm

lemma gmMark_run (z) : ((gmMark b).run z).toMul.val = z := rfl


def gmExp (z : ℂ) : (gm R).space.pt b :=
  Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero z))

lemma gmExp_val (z) : (gmExp b z).toMul.val = Complex.exp z := by rfl

lemma continuous_gmExp : Continuous (gmExp b) :=
  (GS.Gm.isOpenEmbedding_val b).isInducing.continuous_iff.mpr Complex.continuous_exp

open unitInterval Real

lemma gmPow_turn (n t) :
    (gmPow R n).hom.app b ((gmMark b).turnPath 1 t) =
      (gmMark b).turnPath n t := by
  apply Additive.toMul.injective
  change Circle.toUnits (CircleMark.turn 1 t) ^ n = Circle.toUnits (CircleMark.turn n t)
  rw [← map_zpow, ← CircleMark.turn_zpow]

lemma bPull_gmPow_winding (n) :
    bPull ((gmPow R n).hom.continuous_app b) A ((gmMark b).winding A) =
      n • (gmMark b).winding A :=
  (gmMark b).bPull_winding_of_turn _ _ n (gmPow_turn b n)

lemma turnPath_val (n t) :
    ((gmMark b).turnPath n t).toMul.val =
      Complex.exp ((t:ℝ) * (n * (2*π*Complex.I))) := by
  change Complex.exp (((n * (2 * π) * (t:ℝ) : ℝ) : ℂ) * Complex.I) = _
  congr 1
  push_cast
  ring


lemma exists_gm_log (u : I → (gm R).space.pt b) (hu : Continuous u) :
    ∃ z : I → ℂ, Continuous z ∧ ∀ t, Complex.exp (z t) = (u t).toMul.val := by
  let f : C(I, ℂ) := ⟨_, (GS.Gm.isOpenEmbedding_val b).continuous.comp hu⟩
  have h (t) : f t ≠ 0 := (u t).toMul.ne_zero
  have : LocallyPathConnectedSpace I :=
    (isQuotientMap_projIcc (h := (zero_le_one' ℝ))).locallyPathConnectedSpace
  obtain ⟨z,-,hz⟩ := (Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (Complex.exp_log (h 0)) h).exists
  exact ⟨z,z.continuous,congrFun hz⟩

variable {b} {x : (gm R).space.pt b}

lemma evalLoop_of_gm_log (p : Path x x) (z : I → ℂ) (cz : Continuous z)
    (hz : ∀ t, Complex.exp (z t) = (p t).toMul.val)
    (n : ℤ) (hn : z 1 - z 0 = n * (2*π*Complex.I))
    (a : Betti ((gm R).space.pt b) M) :
    evalLoop (.mk p) a = n • evalLoop (gmMark b).loop a := by
  let g (v : ℂ) := v + n * (2*π*Complex.I)
  have hg (v) : gmExp b (g v) = gmExp b v :=
    (GS.Gm.isOpenEmbedding_val b).injective
      (Complex.exp_eq_exp_iff_exists_int.mpr ⟨n,rfl⟩)
  let p' : Path (z 0) (g (z 0)) :=
    { toFun := z, continuous_toFun := cz, source' := rfl
      target' := sub_eq_iff_eq_add'.mp hn }
  let q' : Path 0 (g 0) :=
    { toFun := fun t ↦ (t:ℝ) * (n * (2*π*Complex.I))
      source' := by simp
      target' := by simp [g] }
  rw [← evalLoop_zpow, CircleMark.loop_zpow]
  exact evalLoop_lifts (continuous_gmExp b) (continuous_id'.add continuous_const) hg p _
    p' (fun t ↦ (GS.Gm.isOpenEmbedding_val b).injective (hz t))
    q' (fun t ↦ (GS.Gm.isOpenEmbedding_val b).injective (turnPath_val b n t).symm) a

lemma evalLoop_gm_winding (p : Path x x) (z : I → ℂ) (cz : Continuous z)
    (hz : ∀ t, Complex.exp (z t) = (p t).toMul.val)
    (n : ℤ) (hn : z 1 - z 0 = n * (2*π*Complex.I)) :
    evalLoop (.mk p) ((gmMark b).winding A) = n := by
  rw [evalLoop_of_gm_log p z cz hz n hn, CircleMark.evalLoop_winding, zsmul_eq_mul, mul_one]

lemma gm_log_diff (p : Path x x) (z : I → ℂ) (cz : Continuous z)
    (hz : ∀ t, Complex.exp (z t) = (p t).toMul.val) :
    z 1 - z 0 = ((evalLoop (.mk p) ((gmMark b).winding ℤ) : ℤ) : ℂ) * (2*π*Complex.I) := by
  have h : Complex.exp (z 1) = Complex.exp (z 0) := by rw [hz,hz,p.target,p.source]
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  rw [← sub_eq_iff_eq_add'] at hn
  rw [evalLoop_gm_winding p z cz hz n hn, Int.cast_id]
  exact hn


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
