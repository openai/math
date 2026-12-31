module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.CutTilt.TiltStep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
public import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NetCutTilt
import OAI.NumberTheory.Langlands.Degree.HNMatch
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Old tilts in a strong extension

`amb:oldcuts` optimizer clause: `Strong.hn_tilt` on all score tilts
(and thus on cut tilts by `CutTilt.sum_scores`). Compare the other
clauses in `StrongCuts`, `Faithful`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Map

variable {R S : Arith} (m : Map R S) (A : R.Bundle)

def cutRank : RankHom A.Cut (m.bundle A).Cut where
  toFun := m.g.sub
  map_top' := by simp
  map_bot' := by simp
  map_sup' := m.exactG.sub_sup
  map_inf' := m.exactG.sub_inf
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (m.rk_g_sub x).trans (one_mul _).symm

variable [Coherent R] [Coherent S]

theorem expand_tilt {fs : List (Score A.Cut)} (hf : ∀ F ∈ fs, F.FiniteStep) :
    ∃ (J : CutTilt A.Cut) (c : ℝ),
      A.tilt fs = A.degree + J.degree + Degree.flat c ∧
      (m.bundle A).tilt (fs.map (m.cutRank A).mapScore) =
        (m.bundle A).degree + (J.refMap m.g.sub).degree + Degree.flat c := by
  obtain ⟨J,c,h⟩ := CutTilt.expand_scores hf
  refine ⟨J,c,?_,?_⟩
  · rw [Bundle.tilt, add_assoc]; congr 1
    simpa [CutTilt.refMap, Function.comp_def, RankHom.id_mapScore] using h (RankHom.id _)
  · rw [Bundle.tilt, h, ← add_assoc]
    rfl

namespace Strong

variable {m} (h : m.Strong)
include h

theorem profit_cutTilt (J : CutTilt A.Cut) :
    ((m.bundle A).degree + (J.refMap m.g.sub).degree).profit = (A.degree + J.degree).profit := by
  funext x
  rw [Bundle.profit_cutTilt, Bundle.profit_cutTilt]
  exact congrArg _ (h A J x)

variable {fs : List (Score A.Cut)} (hf : ∀ F ∈ fs, F.FiniteStep)
include hf

theorem profit_tilt :
    ((m.bundle A).tilt (fs.map (m.cutRank A).mapScore)).profit = (A.tilt fs).profit := by
  obtain ⟨J,c,e,g⟩ := m.expand_tilt A hf
  funext x
  rw [e,g,Degree.profit_add_flat,Degree.profit_add_flat,h.profit_cutTilt]

theorem tilt_apply (y : A.Cut) :
    (m.bundle A).tilt (fs.map (m.cutRank A).mapScore) (m.g.sub y) = A.tilt fs y := by
  obtain ⟨J,c,e,g⟩ := m.expand_tilt A hf
  have b : (J.refMap m.g.sub).bonus (m.g.sub y) = J.bonus y := by
    simp only [CutTilt.refMap, CutTilt.bonus, List.map_map, Function.comp_def,
      ← m.exactG.sub_inf, m.rk_g_sub]
  simp only [e,g,Degree.add_apply,Degree.flat_apply,CutTilt.degree_apply,
    Bundle.degree_apply,h.d,b,m.rk_g_sub]

theorem hn_tilt :
    ((m.bundle A).tilt (fs.map (m.cutRank A).mapScore)).hn =
      (m.cutRank A).mapScore (A.tilt fs).hn := by
  ext t : 2
  exact Degree.match_ge (h.profit_tilt A hf) (m.rk_g_sub _) (h.tilt_apply A hf _).ge

end Strong
theorem strong_iff_profit_tilt :
    m.Strong ↔ ∀ (A : R.Bundle) (fs : List (Score A.Cut)), (∀ F ∈ fs, F.FiniteStep) →
      ((m.bundle A).tilt (fs.map (m.cutRank A).mapScore)).profit = (A.tilt fs).profit := by
  refine ⟨fun h A _ => h.profit_tilt A, fun h A J x => ?_⟩
  change (m.bundle A).tiltSup (CutTilt.refMap J (m.cutRank A)) x = _
  have e := h A _ (CutTilt.scores_finite J)
  rw [CutTilt.map_scores, Bundle.tilt, Bundle.tilt, CutTilt.sum_scores, CutTilt.sum_scores] at e
  simp only [Bundle.tiltSup_eq_iSup_net, ← Degree.coe_profit, e]

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
