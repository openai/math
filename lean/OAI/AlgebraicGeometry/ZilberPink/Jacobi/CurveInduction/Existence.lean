module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Induction
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Descent
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.SignFactor
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction.Regularity

/-!
# InductionAvailable
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems FlagGeneration.CurveDetection Coefficients Tangent Transport
open Filter _root_.Topology
open scoped unitInterval Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}

namespace EtaleChart

variable {h : b.Y.A} (c : b.EtaleChart h)

namespace Spin

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {V : Panel 2 S m} {c}
variable [Current]

lemma harbor {s : c.Spin} {L : Coeff b.star.U.H n} (hL : AtProjection V b L) {W}
    (D : Induced c.down c.bar (s.flare L) W) :
    DegenerationData V c.B W where
  inhabited := c.row_nonempty.map2 Prod.mk hL.inhabited
  good := D.good
  wt := D.w.trans hL.wt
  rich := rich_induced D hL.rich
  gentle := gentle hL D
  link f hf := by
    obtain ⟨d,nd,v⟩ := c.visit f hf
    refine ⟨d,nd,fun T g u => ?_⟩
    obtain ⟨k,j,gx,comm,z,vf⟩ := v T g.toHom u
    let p : c.Station T := ⟨k,j,comm,z⟩
    obtain ⟨l⟩ := p.light s hL g gx
    exact ⟨j,vf,p.relay D l⟩

end Spin

end EtaleChart

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.CurveInduction

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open FlagGeneration.CurveDetection

public theorem inductionAvailable [Tangent.Current] [Coefficients.EtaleInduction] : InductionAvailable where
  anchor _ _ _ _ _ i fl b _ _ _ L h := by
    obtain ⟨_,⟨c⟩⟩ := b.has_clip
    obtain ⟨_,⟨s⟩⟩ := c.obtain_spin i
    obtain ⟨W,⟨D⟩⟩ := s.induce L h.good
    exact ⟨i,fl,_,inferInstance,_,_,inferInstance,inferInstance,W,CurveInduction.EtaleChart.Spin.harbor h D⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
