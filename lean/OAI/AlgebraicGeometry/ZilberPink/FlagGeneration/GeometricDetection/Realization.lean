module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorCriterion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalFamilies
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalDetector
import OAI.AlgebraicGeometry.ZilberPink.Period.RealizeDirection
import OAI.AlgebraicGeometry.ZilberPink.Period.AlgebraicCoefficients
import OAI.AlgebraicGeometry.ZilberPink.Period.ConnectionEvaluation
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Field

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Realizations from detector families
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

open FlagRealization

private lemma height_and_depth (X : SystemData) (h : X.X.Good)
    {n : Type} [Fintype n] (A : Matrix n Unit ℚ) (B : Matrix n Unit X.X.H.A) :
    ∃ a b : ℕ, GrowthBounds.HeightBound.withinBound .two a A ∧ ∀ i j, B i j ∈ coordinateStage X.X b := by
  obtain ⟨a,ha⟩ := GrowthBounds.HeightBound.exists_height A
  obtain ⟨b,hb⟩ := finite_program_depth X.X h (Function.uncurry B)
  exact ⟨a,b,ha,fun i j => hb (i,j)⟩

private abbrev internalUnitMap [M : World] (X : InternalSystem) := ★(Starts X)
private abbrev internalTateMap [M : World] (X : InternalSystem) := ★(TateEndoMap X)

private lemma unit_injection (X : SystemData) (hx : X.X.Good) (u : Starts X) (hu : u.Mono) :
    ∀ᵂ M, ∀ {S s v g}, TangentStage S ☆X s v g → Begin s g := by
  obtain ⟨a,b,ha,hb⟩ := height_and_depth X hx u.β u.dR
  eventually M =>
  intro S s v g c
  obtain ⟨u',e⟩ : ∃ u' : internalUnitMap ☆X, ☆(u'=u) := by transfer; exact ⟨_, rfl⟩
  refine ⟨u',by transfer [e]; exact e.symm ▸ hu, fun i j => ⟨?_,?_⟩⟩
  · apply ‡GrowthBounds.HeightBound.standard_rat (‡(standard_fixed a))
    transfer [e]; rw [e]
    exact ha i j
  · apply ‡accepted c (‡(standard_fixed b))
    transfer [e]; rw [e]
    exact hb i j

private lemma adj (X : SystemData) (hx : X.X.Good) (t : Prop) (ht : t → ∃ u : TateEndoMap X, u.Mono) :
    ∀ᵂ M, ∀ {S s v g}, TangentStage S ☆X s v g → t → Adjoin s g := by
  by_cases yes : t
  · obtain ⟨u,hu⟩ := ht yes
    obtain ⟨a,b,ha,hb⟩ := height_and_depth X hx u.β u.dR
    eventually M =>
    intro S s v g c _
    obtain ⟨u',e⟩ : ∃ u' : internalTateMap ☆X, ☆(u'=u) := by transfer; exact ⟨_, rfl⟩
    refine ⟨u',by transfer [e]; exact e.symm ▸ hu, fun i j => ⟨?_,?_⟩⟩
    · apply ‡GrowthBounds.HeightBound.standard_rat (‡(standard_fixed a))
      transfer [e]; rw [e]
      exact ha i j
    · apply ‡accepted c (‡(standard_fixed b))
      transfer [e]; rw [e]
      exact hb i j
  · eventually M =>
    intro _ _ _ _ _ h
    exact (yes h).elim

lemma costCriterion : ∀ᵂ M, CostCriterion := by
  eventually M =>
  rintro k z ⟨n,rfl⟩ h
  have := ‡ReturnEstimates.book
  have sm := ‡ReturnEstimates.small_iff (x:=z)
  refine sm.mp (ReturnEstimates.smallCost_of_fits ?_ (.natCast n) (.natCast n))
  transfer [h]
  simpa using h

private lemma tangentStage : ∀ᵂ M, ∀ {X : InternalSystem}, LimitedSize X → ☆X.X.Good →
    ∀ {S s v}, Availability.Stage S X s v → ∃ g, TangentStage S X s v g := by
  eventually M =>
  intro X l hx S s v h
  have := h.closed
  have cr := ‡costCriterion
  have pin (i : ★X.i) : ☆(X.X.place s i) ∈ S.K := by
    obtain ⟨x,hx⟩ := h.place i
    exact InternalDetector.via_eq x.prop (hx.trans (by transfer; rfl))
  have plots (δ : Derivation ℚ (★ℂ) (★ℂ)) :
      ∃ g : ★(Plot X.X.H), ☆(g.pt 0 = s) ∧
        ∀ i : ★X.i, δ ☆(X.X.place s i) = ☆(hear g (X.X.coord i)) := by
    obtain ⟨g,p,e⟩ := ‡plot_deriv X l hx s δ
    exact ⟨g,p,fun i => (e i).symm.trans (by transfer; rfl)⟩
  obtain ⟨g,hg⟩ := ‡tangentPlots cr X s S.K pin plots
  exact ⟨g,h,hg⟩

theorem DetectorFamily.hasDetectors [Tangent.Current] [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good)
    (gw : DetectorFamily X.X.V) (u : Starts X) (hu : u.Mono)
    (t : Prop) (ht : t → ∃ u : TateEndoMap X, u.Mono) :
    ∀ᵂ M, ∀ [AutWorld M], HasDetectors ☆X t := by
  have : Nonempty X.X.n := by
    by_contra! h
    exact zero_ne_one (congrFun (hu (a₁:=0) (a₂:=fun _ => 1) (Subsingleton.elim ..)) ())
  eventually M =>
  intro _
  obtain ⟨d,p⟩ := ‡(DetectorFamily.internalFamily X hx gw)
  refine ⟨d 0, fun S s v h => ?_⟩
  have := h.closed
  have l := ‡(limitedSize_fixed X hx)
  obtain ⟨g,c⟩ := ‡tangentStage l (by transfer; exact hx) h
  refine ⟨‡exists_baseConnection l (‡formIn_of_isAlgClosed _ l) h.place,
    g, ‡through c, ‡(unit_injection X hx u hu) c, ‡(adj X hx t ht) c, ?_⟩
  intro m
  obtain ⟨n,Y,w,q⟩ := p m s
  have cr := ‡costCriterion
  exact ‡InternalDetector.packet cr q c (by rintro rfl; exact le_rfl)
