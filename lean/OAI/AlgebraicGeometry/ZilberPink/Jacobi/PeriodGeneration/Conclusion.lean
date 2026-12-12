module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.BoundaryPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthCriterion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Injections
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.TateSummand
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Criterion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.Pullback
import OAI.AlgebraicGeometry.ZilberPink.Period.PlusTateGood
import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Finishing a BoundaryPeriods
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open PeriodGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems Matrix Set Filter _root_.Topology

open Pink AG PurePeriod Period
open scoped Matrix.Norms.Operator

variable [DomainLaws] [PureDomainLaws] [HodgeRealization]
  {s : System} {J : PointedDomain} {S B : Flank s}
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
  {r : Scene E sng k} {c : IntegralCoordinates sng.toScore} {t : Tune r c}

open DegreeEstimates FlagGeneration.CurveDetection

private lemma certify {a} {i : FI} (X : AffineSystem i) (g : X.Good)
    {f : Pass X.H r.X.H} (D : TateExtension (r := r) (t := t) a f X.V)
    (op : OpenImm f.pt) :
    Purity X ∧ ∃ e, PeriodChartLaws sng.π X e := by
  refine ⟨⟨_,_,_,D.clear⟩, cert X g (r.j ∘ f.pt) (r.op.comp op) ?_ D.R D.faith ?_⟩
  · intro p x e tor
    have q := r.cm (f.pt p) ⟨x,e,tor⟩
    -- As Scene/Write.reflect_qpt
    exact fun σ => op.imm.injective
      (((qmorph_hall_hom f.toHom).qconj_apply σ p).symm.trans (q σ))
  · intro x
    refine ⟨_,?_,D.acts x⟩
    rw [a.loc,f.loc_lift]
    rfl

theorem finish [Tangent.Current] [GrowthCriterion] : Finish := by
  constructor
  intro Q start s J S B E _ sng k r c t a anchor
  obtain ⟨D,shrink,get⟩ := start
  obtain ⟨d,nz,h⟩ := shrink _ _ a.V anchor
  obtain ⟨w⟩ := AffineChart.away nz
  obtain ⟨f,hf⟩ := w.loc.exists_pass
  have op : OpenImm f.pt := hf.symm ▸ w.openImm
  obtain ⟨i,b,g⟩ := wrap_pull a f
  obtain ⟨u,mono⟩ : ∃ u : (Panel.tate _ _ 0).Map (a.V.pull f), u.Mono := by
    rw [Panel.tate, ← Panel.pull_powers f]
    obtain ⟨u,m⟩ := PeriodGeneration.unit a
    exact ⟨u.pull f,m⟩
  obtain ⟨q,qt⟩ := get i b.X (h _ f (hf.symm ▸ w.inlet.unit)) g u mono
  by_cases ne : sng.n ≠ 1
  · have g' := g.plusTate r.i_mem
    obtain ⟨τ,mono⟩ : ∃ τ : (Panel.tate _ _ 1).Map ((a.V.pull f).tensor (a.V.pull f).dual),
        τ.Mono := by
      rw [Panel.tate,← Panel.pull_powers f,← Panel.pull_dual,← Panel.pull_tensor]
      obtain ⟨τ,m⟩ := PeriodGeneration.encore a ne
      exact ⟨τ.pull f,m⟩
    exact ⟨i,b.X.plusTate,g',fun _ => b.X.plusTate_hasTate,qt τ mono,
      certify _ g' ((basic a f).plus ne) op⟩
  · exact ⟨i,b.X,g,fun h => (ne h).elim,q,certify _ g (basic a f) op⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
