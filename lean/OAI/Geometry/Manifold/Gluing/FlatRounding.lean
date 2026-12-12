import OAI.Geometry.Manifold.Gluing.CollarGluing

/-!
Away from the vertex, the standard rounding map agrees uniformly with product coordinates near
either axis.
-/

namespace OAI.Geometry.Manifold.Gluing.Rounding

open Function Filter Set _root_.Topology TopologicalSpace _root_.Manifold Real
open scoped ContDiff
noncomputable section

def UniformlyFlat (S : CornerMap) := ∀ ε : Half, ε ≠ 0 →
 ∀ᶠ y : Half in 𝓝 0, ∀ x, ε ≤ x →
    S.map (x, y) = (Band.neg x, y) ∧ S.map (y, x) = (Band.pos x, y)

theorem standard_uniformlyFlat : UniformlyFlat standard := by
  intro ε h
  have e : Continuous fun y : Half => exp 1*((halfEquiv y) : ℝ) :=
    continuous_const.mul (NNReal.continuous_coe.comp halfEquiv.continuous)
  have L : exp 1 * ((halfEquiv 0) : ℝ) < ↑(halfEquiv ε) := by
    rw [halfEquiv_zero, NNReal.coe_zero, mul_zero]; simpa using (halfEquiv_pos_iff ε).2 h
  filter_upwards [e.continuousAt (x := 0) (eventually_lt_nhds L)] with y l x hx
  have f :=
    lt_of_lt_of_le (show exp 1*(halfEquiv y : ℝ) < _ from l) (show ((halfEquiv ε) : ℝ) ≤
        ((halfEquiv x) : ℝ) from monotone_halfEquiv hx)
  exact ⟨roundSquare_left x y f.le, roundSquare_right y x f.le⟩

end

end OAI.Geometry.Manifold.Gluing.Rounding
