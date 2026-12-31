module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Full arithmetic and slope law under rescaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac NNReal
open MeasureTheory

variable {R : Arith} (c : {x : ℝ // 0 < x}) (A B : R.Bundle)

private theorem complete {X Y : Type} [MetricSpace X] [MetricSpace Y] (h : CompleteSpace X)
    (e : X ≃ Y) (he : ∀ x y, dist (e x) (e y) = (c : ℝ) * dist x y) :
    CompleteSpace Y := by
  have f : LipschitzWith (scaleNN c) e := LipschitzWith.of_dist_le_mul fun x y => (he x y).le
  have g : LipschitzWith (scaleNN c)⁻¹ e.symm := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    erw [NNReal.coe_inv, le_inv_mul_iff₀ c.property, ← he, e.apply_symm_apply, e.apply_symm_apply]
  exact (UniformEquiv.completeSpace_iff ⟨e, f.uniformContinuous, g.uniformContinuous⟩).mp h

instance [Complete R] : Complete (R.scale c) where
  complete_torsion X h := by
    let X' : R.C := X
    have : IsTorsion X' := ⟨h.zero⟩
    let e : Sb X' ≃ Sb X := Equiv.refl _
    refine complete c (Complete.complete_torsion X') e fun x y => ?_
    change rdist (e x) (e y) = (c : ℝ) * rdist x y
    rw [rdist_eq, rdist_eq, mul_sub]
    rfl

theorem scale_law {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (F : Score L) :
    (F.scale c).law = F.law.map ((c : ℝ) * ·) := by
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  have : ((c : ℝ) * ·) ⁻¹' Set.Ici t = Set.Ici (t / c) :=
    Set.ext fun _ => (div_le_iff₀' c.property).symm
  rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ici, this,
    Score.ge_scale _ c.property]
  exact F.law_real_Ici _

theorem scale_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (μ ∗ ν).map ((c : ℝ) * ·) = μ.map ((c : ℝ) * ·) ∗ ν.map ((c : ℝ) * ·) :=
  Measure.map_conv_addMonoidHom (AddMonoidHom.mulLeft (c : ℝ))
    (show Measurable ((c : ℝ) * ·) from by fun_prop)

theorem Bundle.scale_hn [Coherent R] : (A.scale c).hn = A.hn.scale c := by
  -- rewrite across defeq score lattices
  unfold Bundle.hn
  rw [Bundle.scale_degree]
  exact A.degree.hn_smul (scaleNN c)

theorem Bundle.scale_slope [Coherent R] :
    (A.scale c).slope = A.slope.map ((c : ℝ) * ·) := by
  unfold Bundle.slope
  rw [Bundle.scale_hn]
  exact scale_law ..

instance [Compatible R] : Compatible (R.scale c) where
  convolution A B := by
    cases A using Bundle.scale_induct
    cases B using Bundle.scale_induct
    rw [← Bundle.scale_tensor, Bundle.scale_slope, Bundle.scale_slope, Bundle.scale_slope,
      Compatible.convolution, scale_conv]

instance [Full R] : Full (R.scale c) where

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
