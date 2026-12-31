module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Dictionary
public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Whole
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Actual.GlobalFinal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.BlochKato.Poly.Common
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Laws
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Anchor
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Healthy
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Reduction
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shapes
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Classic
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Focus
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Printing
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spine
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.AlgebraicGeometry.Langlands.Betti.AssemblyClosure
import OAI.NumberTheory.Langlands.BlochKato.Poly.Closure
import OAI.NumberTheory.Langlands.BlochKato.OrdersOfVanishing
import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.NormalizationClosure

/-!
# Paper IX, field descent for algebraic projectors

`art:common`.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open AlgebraicGeometry.Langlands

open EtaleTheory HTheory

set_option autoImplicit false

open scoped Period.Canonical LocalWD.Canonical
open scoped ArithmeticGeometry.Langlands.FF.Canonical ArithmeticGeometry.Langlands.Geo.Canonical

attribute [local instance] concrete etaleCohomology Actual.finiteDimensionality

attribute [local instance] Actual.globalGeometric Actual.globalPure Actual.geometricBC

attribute [local instance]
  Spine.wheelLaws Spine.properBC Spine.grassAPI AG.ampleAPI AG.embeddingAPI
  Spine.concert Spine.affineSpreadLaw Spine.spreadProper
  Spine.cartierAPI Spine.testChartAPI
  projectiveFacts cycleAPI

local instance : FrontAPI := ⟨fun _ _ _ => hasFronts, fun _ _ _ => hasFronts⟩
local instance : FilmAPI := filmAPI FrontAPI.zero
local instance : NumbersAPI :=
  numbersAPI (fun K _ _ => (Spine.geoAPI K).toGeometry)

variable {F : Type} [Field F] [NumberField F] (ζ : Normalization F)

theorem facts : ζ.setup.Facts := by
  have hr : HRAPI := fun _ _ _ => Betti.etaleHR
  exact setup_facts DR.API.resolutions (fun _ _ => projectiveFacts) hr ζ

public theorem dictionary : Dictionary ζ := by
  exact Dictionary.of_num (fun a => (facts a).numerical) ζ

theorem laws : ζ.rule.Laws := by
  exact (facts ζ).laws (FrontAPI.closed _)

/-- Correspondence operations are Galois equivariant. -/
public theorem commutes : ζ.rule.Commutes := by
  exact (laws ζ).commutes


/-- Field descent for image systems. `M` gives projector and action as matrices
of correspondences, evaluated in the roots bases ζ, with the condition that
the projector is idempotent and that there is the indicated action of H on
its image, at all places. `Common` states (in particular) existence, uniqueness
and multiplicity for the common tower over E. -/
public theorem common
    {E H : Type} [Field E] [NumberField E]
    [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
    {ι : Type} [Finite ι] {x : ι → Piece F}
    (M : SystemData E H x) (hp : ζ.rule.Projector M) :
    (Rule.family (commutes ζ) hp).Common := by
  exact Poly.commonTheorem _ (Rule.healthy (laws ζ) hp)

/-- It suffices to check the projector/action predicate in a single realization. -/
public theorem certification
    {E H : Type} [Field E] [NumberField E] [Group H]
    {ι : Type} [Finite ι] {x : ι → Piece F}
    {M : SystemData E H x} (v : FinPlace E)
    (hp : (ζ.rule.cut v M).Projector) :
    ζ.rule.Projector M := by
  obtain ⟨c,h⟩ := Betti.adicUniform
  have u : Anchor.Available ℂ := by
    refine ⟨⟨fun {X} _ => Betti.Bt.theory.H X, fun _ _ => Betti.Bt.theory.pull, fun a => c a⟩, ?_⟩
    intro p _ _ w
    obtain ⟨η,e,b⟩ := h p w
    obtain ⟨t,d,m⟩ := b.scale
    exact ⟨⟨fun a => η a, fun a => b.bijective a, fun a b g _ z => e.natural a b g z,
      t, d, fun a => m a⟩⟩
  exact (ζ.conjugate (FrontAPI.closed _) u (facts ζ)).projector hp

/-- Order formula for odd cohomology (`bk:odd`). -/
public theorem oddOrder : OddOrder := by
  have := AnalyticOrders.proved
  intro K _ _ Y j hj p _ ι X h
  exact odd_of_central @scalarBasics @centralOrder Y hj ι X h

/-- Direct version of `common` for whole cohomology. -/
public theorem wholeCommon (x : Piece F)
    (E H : Type) [Field E] [NumberField E]
    [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H] :
    (x.whole E H).Common := by
  have := Actual.globalTrace
  obtain ⟨a⟩ := normalization (F := F)
  exact Poly.commonTheorem _ (x.whole_healthy E H (laws a).polarized)

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
