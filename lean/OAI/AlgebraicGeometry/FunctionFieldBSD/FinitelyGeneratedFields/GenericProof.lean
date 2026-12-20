module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Generic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FinitelyGeneratedFields.Kernel
import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Mu OAI.NumberTheory.Transcendence.PeriodRelations

public instance instGeneric [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}]
    [CycleClass.EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}] :
    Generic where
  br {k} _ _ X _ _ {K} _ η _ _ {n} hn x killed e := by
    obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed hn
    let w := z.sp.pull X.π
    have h : Good n X.X := .of_root w
    obtain ⟨a, rfl⟩ := (range_toBr h x).mp killed
    obtain ⟨a, rfl⟩ := (exp w 2).surjective a
    refine generic_kernel X η z ((toBr n X.X).comp (exp w 2).toAddMonoidHom).ker
      ?_ a ?_
    · intro L
      change toBr n X.X (exp w 2 (w.c1 L)) = 0
      rw [exp_c1, toBr_c1]
    · apply (exp (w.pull η) 2).injective
      apply toBr_injective (h.pull η)
      rw [map_zero, map_zero, ← pull_exp, toBr_pull, e]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Fld
