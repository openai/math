module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.BoundaryInput
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.Constant
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.MixedReduction

/-!
# Availability from the boundary calculation

Here we give the reduction to a unified setting as in `JacobiPresentation`.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator

open Period DegreeEstimates

variable [DomainLaws] [PureDomainLaws]

def Tunable (Q : Qualification) : Prop :=
  ∀ {s} {J} {S B : Flank s} (sng : JacobiPresentation s J S B) {k : GeometricPeriods B},
  Passage sng k →
  ∃ (i : FI) (X : AffineSystem i),
    X.Good ∧ (sng.n ≠ 1 → X.HasTate) ∧ Q X ∧ Purity X ∧ ∃ e, PeriodChartLaws sng.π X e

theorem toAtoms [PureDescent] (supply : Boundary.Supply)
    {Q} (ready : Tunable Q) : Atoms Q where
  prime s m hp := by
    obtain ⟨d⟩ := dress s hp (crisp_blue m hp.centerless) le_rfl
    obtain ⟨_,⟨l⟩⟩ := still_passage d.flank rfl
    obtain ⟨i,X,g,-,q,p,e⟩ := ready _ l
    exact ⟨blue m,i,X,g,q,p,e⟩
  jac s A := by
    obtain ⟨J,S,B,r,hJ,hS,hB,h⟩ := supply s A
    obtain ⟨KJ,KB,-,le,⟨c⟩⟩ := h _ _ _ (crisp_blue J hJ)
      (crisp_blue S hS.centerless) (crisp_blue B hB.centerless)
    obtain ⟨a⟩ := dress s hS c.crispS le_rfl
    obtain ⟨b⟩ := dress s hB c.crispB le
    obtain ⟨_,⟨l⟩⟩ := mixed_passage c a b rfl
    obtain ⟨i,X,g,t,q,p,e⟩ := ready _ l
    exact ⟨J,r,KJ,i,X,g,t (n_ne c),q,p,e⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
