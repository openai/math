module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalValid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalCanonicalClosedRelation
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Attachment.PhysicalNormalization
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPushProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Limit.LorGlobalLimit

/-!
# Which null infinity does VI.A measure?

In the conformal attachment convention of Paper VI (lines 1049–1076),
use divergence-free gauge, compare with competing attachments, and test
causality in the entire maximal development. The result below applies
to every solution in every experiment of the headline theorems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution

set_option autoImplicit false

open SmoothBranching
open Set
open scoped SmoothBranching.Assembly.Main

/-- Normalizing preserves the observations, including which events are
visible and the time and direction of the first light received. -/
public theorem roundEnd {s : Solution} {j f b B C}
    (v : s.Valid j f b B C) :
    ∃ r, s.sky.Gauge r ∧
      let a := s.sky.normalize r
      a.Valid s.g s.R (b < C) ∧ a.ZeroHessian ∧ a.DivergenceFree ∧
      a.visible = s.sky.visible ∧ a.sendsChron = s.sky.sendsChron ∧
      a.light = s.sky.light ∧ a.first = s.sky.first ∧ a.last = s.sky.last ∧
      a.ClosedRelation s.g s.R ∧
      (∀ K ⊆ s.R, IsCompact K → ∃ y ∈ a.scri, ∀ x ∈ K, ¬a.toCollarPoint s.g s.R x y) ∧
      ∀ {X : Mfd 4} (d : Bridge s.M X), d.End s.g s.R →
        (b < C ∨ d.Closed) → d.DivergenceFree →
        ∃ T e i z, a.toBridge.Match d T e i z ∧ a.Affine T z := by
  have vac : s.g.RicciFlat 2 s.R := v.mg.toRicciFlat.of_le (by decide)
  have reg := vac.toRegular
  obtain ⟨r, gauge, valid, visible, sends, chron, hess, div⟩ :=
    v.attachment.normalize vac v.chart3
  let a := s.sky.normalize r
  have full : a.Global s.g s.R s.R :=
    ⟨valid.toGood, Tail.self .., reg, v.mg.cauchy.gh reg.toGoodOn reg.isOpen,
      valid.separated⟩
  refine ⟨r, gauge, valid, hess, div, visible, chron, rfl, ?_, rfl,
    full.closedRelation, full.represents_full, valid.comparison_divergenceFree vac⟩
  funext x θ u
  unfold Attachment.first
  rw [sends]

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution
