module

import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Realization
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coefficients.Interior
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Tensor
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Dual
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy

/-!
# Product coefficient on the bank

We get full spanning by the open embedding of the bank interior in a
product with the two interiors, hence independent loops. Uses CurveDetection
MonodromySpan (adaptation of PeriodBounds Polarizations).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : Pink.System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)
variable {E sng k}
open Tangent Jacobi.Dyadic Period
open FlagGeneration.CurveDetection Coefficients

namespace Scene

variable (r : Scene E sng k) (b : OpenThickening r.D r.σ)

variable {n : ℕ}

def pass (p : ThickeningBase r.D r.σ b.toCurveInduction n) : Pass b.star.U.H r.L.V.H :=
  let a := p.tap r.L.openPart
  { toHom := a
    lift := a.exists_pass.choose.lift
    loc_lift z := (a.exists_pass.choose.loc_lift z).trans
      (congrArg (fun f => Hom.pt f (b.star.U.H.loc z)) a.exists_pass.choose_spec) }

abbrev α := r.pass b b.l
abbrev β := r.pass b b.r

def duet : Coeff b.star.U.H (space B.toPointedDomain) :=
  ((r.L.brass.pull (r.β b)).dual).tensor (r.L.brass.pull (r.α b))

lemma duet_good [GrowthCriterion] : (r.duet b).Good :=
  (r.L.good.pull _).dual.tensor (r.L.good.pull _)

lemma duet_P (x) :
    (r.duet b).P x = boat (r.L.bell ((r.α b).lift x),r.L.bell ((r.β b).lift x)) := rfl

lemma brass_rich (L : Leaf E k) : Rich L.brass.toArithmeticSystem := by
  apply top_unique
  rw [← (B.hp.bright s B.dress.crisp).span]
  apply Submodule.span_mono
  rintro _ ⟨g,m,rfl⟩
  have := B.venue.smooth
  have : SimplyConnectedSpace B.dom := B.hp.stage.simply
  let x := L.V.H.zero
  have z : B.π (L.mast x) = B.π (B.act g.val (L.mast x)) :=
    (B.venue.fiber ..).mpr ⟨g,m,rfl⟩
  obtain ⟨y,e,h⟩ := reach B.venue.cover L.ob L.mast L.mast_loc _ _ (z.symm.trans (L.mast_loc x))
  exact ⟨_,_,_,congrArg Units.val (L.shift_complex e.symm m h.symm)⟩

lemma spread : OpenImm (fun x : b.star.U.Pt =>
    let y := b.star.loc.pt x
    ((b.x.pt y,y b.t), ((r.α b).pt x,(r.β b).pt x))) := by
  apply open_cancel (OpenImm.id.prodMap (r.L.openPart.openImm.prodMap r.L.openPart.openImm))
  convert b.exterior using 1
  funext x
  exact Prod.ext rfl (Prod.ext
    (congrArg (fun f => f.pt x) (b.l.tap_eq r.L.openPart))
    (congrArg (fun f => f.pt x) (b.r.tap_eq r.L.openPart)))

lemma duet_rich : Rich (r.duet b).toArithmeticSystem := by
  let x := b.star.U.H.zero
  rw [rich_betti_iff _ x]
  obtain ⟨R,t,s⟩ := ((brass_rich r.L).dual.response (r.β b) x).tensor
    ((brass_rich r.L).response (r.α b) x)
  refine top_unique (t.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨p,rfl⟩
  have : _root_.AlgebraicGeometry.Smooth (model ((r.X.Pt × ℂ) × r.L.V.Pt × r.L.V.Pt)).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_prod inferInstance inferInstance)
  obtain ⟨⟨q⟩,e⟩ := (r.spread b).paths_surjective (b.star.U.H.loc x) (b.star.U.H.loc x)
    (.mk ((Path.refl _).prod (p.map continuous_swap)))
  have h := (Path.Homotopic.Quotient.eq.mp e).map
    ⟨_,continuous_swap.comp continuous_snd⟩
  exact ⟨.mk q,s _ _ h⟩

end Scene
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
