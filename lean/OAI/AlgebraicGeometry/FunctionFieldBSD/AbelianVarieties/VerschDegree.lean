module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.VerschSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.FrobSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.AdjDegree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim
import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Cart

/-!
# Degree of Verschiebung by adjunction
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

instance [RigidTheory] [DualTheory] [FVAdjunction] : VerschDegree where
  degree {k _ p _ h n A _} hA a := by
    let := DualExistence.of_full
    obtain ⟨D, P, hP⟩ := DualTheory.exists_dual hA
    let d := D.cart ((Sp k).iterateFrobenius p h n)
    have := hP.right.smooth
    have adj : PairAdj P.swap (P.swap.base d a) d.fr a.versch :=
      PairAdj.iff_pull.mpr <| FVAdjunction.fr hP.right hA hP.swap.bi d a
    obtain ⟨ig, e⟩ := PairAdj.isogeny_degree hP.swap (hP.swap.base d a) adj
      (by constructor <;> infer_instance)
    refine ⟨ig, e.trans ?_⟩
    rw [Hom.degree, d.fr_finrank, hP.right.rdim_eq, hP.dim]

end OAI.NumberTheory.Transcendence.AGp
