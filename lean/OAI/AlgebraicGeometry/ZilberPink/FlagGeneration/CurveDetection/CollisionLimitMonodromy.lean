module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitConfigurations
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionSocle
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import Mathlib.GroupTheory.Finiteness

/-!
# Monodromy of a convolved variation

 For finite generation use Curves.FreeLine, as
in LineCohomology.ThermalInput and CocycleExtension.Free.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CollisionLimit

open LineCohomology Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι} {G : Geometry B} {D : CollisionGeometry G}

open HodgeMetric
variable {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)}

variable {b : NearbyMark B}

open Filter _root_.Topology NormedSpace
open scoped Real Matrix.Norms.Elementwise

local notation "θ" => (2 * π * Complex.I : ℂ)
local notation "σ" => (algebraMap ℚ ℂ)

open MiddleConvolution

def medal (V : PeriodVariation B n) : GL n ℂ :=
  V.pairing.isUnit.unit

lemma medal_keeps {V : PeriodVariation B n} (h : V.Good) (u v e) :
    Keeps (medal V) (GeneralLinearGroup.map σ (V.shift u v e)) := by
  have k := h.isom u v e
  let g := (V.shift u v e).val.map σ
  change gᵀ * V.pairing.Q * g = V.pairing.Q
  rw [← show gᴴ = gᵀ by ext; simp [g]]
  exact k

lemma ConvolvedVariation.smooth_span [CocycleExtension] (f : ConvolvedVariation D T W)
    {s} (d : ConfigFamily G.open s) (h : CalibratedFamily D d)
    (o : PuncturedPlane s) (u : B.U.Mark) (e : B.U.loc u = d.param o) :
    Submodule.span ℂ (Set.range fun p => (rep W.toArithmeticSystem d.param u e p).val) = ⊤ := by
  have a : Verticals G.open T.L ⊥ := by
    intro x w
    rw [Submodule.mem_bot]
    constructor
    · rintro rfl
      exact ⟨0, map_zero _, fun _ _ => mulVec_zero _⟩
    rintro ⟨v,rfl,k⟩
    rw [f.carries.noVerticalInvariants x v k, map_zero]
  have convolution := d.convolution (pilot G).openBase rfl ((CocycleExtension.crisp (crisp f.geo.core)).2 _ rfl)
    f.tandem (h f) a o u e
  have pol : ∀ g ∈ d.band W.toArithmeticSystem o u e, Keeps (medal W) g := by
    rintro _ ⟨p,rfl⟩
    let mv := B.U.covering.monodromy (FundamentalGroup.mapOfEq d.param e.symm p) ⟨u,rfl⟩
    exact medal_keeps f.good mv.val u mv.property
  apply span_irreducible
  · exact ⟨1,by rw [map_one,Units.val_one]⟩
  · exact fun i j => ⟨i*j,by rw [map_mul,Units.val_mul]⟩
  · intro S k
    apply convolution.simple f.big pol
    rintro _ ⟨p,rfl⟩ v hv
    exact k p _ hv

open Curves in
lemma garden [CocycleExtension] (h : D.Good) :
    ∃ R : VariationBase B, R.center none = 1 ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n] {T : LineCohomology.Line G n} {W : PeriodVariation B (G.Index n)},
        ConvolvedVariation D T W → R.Generates W.toArithmeticSystem := by
  classical
  obtain ⟨x,hx,norm⟩ := h.center
  obtain ⟨u,hu⟩ := B.U.surjective (B.open.point _ hx)
  obtain ⟨s,d,o,e,clear⟩ := clear_dial h (B.U.loc u)
  have fg : Group.FG (GroupAt o) := by
    have : Finite s := d.finite
    let : FreeLine := Bipartite.assemblyStepFreeLine
    let i : s ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨M,_⟩ := FreeLine.positive (PuncturedPlane s) i
      (congrArg compl (Subtype.range_val (s := s)).symm)
    exact Group.fg_of_surjective (f := (M.loops o).symm.toMonoidHom) (M.loops o).symm.surjective
  obtain ⟨F,hF⟩ := Monoid.fg_def.mp (Group.fg_iff_monoid_fg.mp fg)
  let send : GroupAt o → Path.Homotopic.Quotient (B.U.loc u) (B.U.loc u) :=
    fun p => FundamentalGroup.mapOfEq d.param e p
  let R : VariationBase B := ⟨u,x,by rw [hu,B.open.coord_point], F.image send⟩
  refine ⟨R,norm,?_⟩
  intro n _ _ T W f
  let A := Algebra.adjoin ℂ {M | ∃ p ∈ R.loops,
    (W.betti R.cp R.cp p).val.map σ = M}
  change A = ⊤
  let ρ : GroupAt o →* Matrix _ _ ℂ :=
    (Units.coeHom _).comp (rep W.toArithmeticSystem d.param u e.symm)
  have vl : ⊤ ≤ A.toSubmonoid.comap ρ := by
    rw [← hF, Submonoid.closure_le]
    intro p hp
    change ρ p ∈ A
    exact Algebra.subset_adjoin ⟨send p, Finset.mem_image_of_mem send hp,rfl⟩
  apply top_unique
  change ⊤ ≤ A.toSubmodule
  rw [← f.smooth_span d clear o u e.symm, Submodule.span_le]
  rintro _ ⟨p,rfl⟩
  exact vl (show p ∈ (⊤ : Submonoid _) from trivial)
