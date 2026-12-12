import OAI.Geometry.Skein.GaugeShifts
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
Phase forgetting satisfies full faithfulness and orthogonality conditions on chamber fibers.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhasePair.Reflection

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle

variable {S : PhasePair} (R : S.Reflection) (l : S.PhaseDecomposition) (s : PhasedSite .lifted)

include l

lemma forgetfulTransport_ff (h : Subsingleton (Topology.HermitianLine.Hc s.piece.inside.X 0))
    (k : Subsingleton (Topology.HermitianLine.Hc s.piece.inside.X 1)) :
    (R.forgetfulTransport.forgetPhase s).FullyFaithful := by
  refine (DGCat.qff_iff_quasiFunctor (S.down s)).mp ?_
  refine DGCat.QuasiFullyFaithful.left ?_ ((DGCat.qff_iff_quasiFunctor _).mpr
    (fieldGraph_ff (enterPhasedFiber (S.globalDiagram .bare) s.forget)))
  rw [S.down_enter]
  exact DGCat.QuasiFullyFaithful.comp ((DGCat.qff_iff_quasiFunctor _).mpr (fieldGraph_ff _))
    (l.ff (noCompactInteriorComponent_iff.mpr h) (site s))

lemma forgetfulTransport_orthogonal (x y : EnhancedSewing.PhasedTangle s.forget)
    (h : ¬ ((∃ z : EnhancedSewing.PhasedTangle s, z.forget = x) ↔ ∃ z :
          EnhancedSewing.PhasedTangle s, z.forget = y)) :
    Subsingleton ((R.diskAction.C s.forget).cohomHom x y) := by
  refine l.orthogonal (site s) (decoratedTangle x) (decoratedTangle y) ?_
  have e (w : EnhancedSewing.PhasedTangle s.forget) :
      decoratedTangle w ∈ lifts (site s) ↔ ∃ z : EnhancedSewing.PhasedTangle s, z.forget = w := by
    constructor
    · rintro ⟨a, ha⟩; exact ⟨basedTangle s a, (basedTangleEquiv _).injective ha⟩
    · rintro ⟨z, rfl⟩; exact ⟨decoratedTangle z, rfl⟩
  rwa [e, e]

end

end OAI.Geometry.Skein.SpatialAlgebra.PhasePair.Reflection
