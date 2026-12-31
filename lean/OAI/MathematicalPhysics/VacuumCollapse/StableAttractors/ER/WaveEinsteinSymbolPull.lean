module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# Covariance of symbol operations

Frame changes over ℝ for packed tensors: pullback of both the tensorial
arguments and the covector corresponds to pushforward of `u` (the
contravariant metric). Hence invariance when `u` transforms too (`_frame`);
in particular if `u` is tied to a metric `g` transformed covariantly (`_pull`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped TensRing

open Raw

lemma symC_pullSym (A : Mat 4) (u h : Ten ℝ) (q : X 4) :
    symC u (A.tp.mv q) (pullSym A h) = A.tp.mv (symC (pullSym A.tp u) q h) := /-impl-/ by
  funext i
  simp only [symC, mv, tr, unpack_pullSym, Mat.mv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  unfold Mat.pull Mat.tp Mat.mm
  tens_ring

lemma deWitt_pullSym (A : Mat 4) (u h z : Ten ℝ) :
    deWitt u (pullSym A h) (pullSym A z) = deWitt (pullSym A.tp u) h z := /-impl-/ by
  simp only [deWitt, pair, raiseBoth, tr, unpack_pack, unpack_pullSym]
  unfold Mat.pull Mat.tp Mat.mm
  tens_ring

variable {A : Mat 4}

-- begin internal

private lemma cancel_dual (hA : A.det ≠ 0) (u : Ten ℝ) :
    pullSym A.tp (pullSym A.inv.tp u) = u := by
  rw [← pullSym_mm, ← Mat.tp_mm, Mat.mm_inv hA, Mat.tp_one, pullSym_one]

-- end internal

lemma symC_frame (hA : A.det ≠ 0) (u : Ten ℝ) (ξ : X 4) (h : Ten ℝ) :
    symC (pullSym A.inv.tp u) (A.tp.mv ξ) (pullSym A h) =
      A.tp.mv (symC u ξ h) := /-impl-/ by
  rw [symC_pullSym, cancel_dual hA]

lemma deWitt_frame (hA : A.det ≠ 0) (u h z : Ten ℝ) :
    deWitt (pullSym A.inv.tp u) (pullSym A h) (pullSym A z) = deWitt u h z := /-impl-/ by
  rw [deWitt_pullSym, cancel_dual hA]

lemma symC_pull (hA : A.det ≠ 0) (g h : Ten ℝ) (ξ : X 4) :
    symC (invTen (pullSym A g)) (A.tp.mv ξ) (pullSym A h) =
      A.tp.mv (symC (invTen g) ξ h) := /-impl-/ by
  rw [invTen_pullSym, symC_frame hA]

lemma deWitt_pull (hA : A.det ≠ 0) (g h z : Ten ℝ) :
    deWitt (invTen (pullSym A g)) (pullSym A h) (pullSym A z) =
      deWitt (invTen g) h z := /-impl-/ by
  rw [invTen_pullSym, deWitt_frame hA]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
