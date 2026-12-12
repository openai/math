module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.IntegralComparison
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.Geometry.Continuation

/-!
# Legendre branches of the integral comparison
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter _root_.Topology OAI.NumberTheory.Transcendence.IteratedPeriods Legendre

open MvPolynomial in
lemma has_map (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ d : Geometry.R →+* (line E).H.A, d Geometry.t = (line E).X () ^ 2 := by
  let x : (line E).H.A := (line E).X ()
  let g := (aeval (R := ℚ) (fun _ : Unit => x ^ 2)).toRingHom
  have h : IsUnit (x * (x^2-1)) := by
    change IsUnit ((line E).alg (X ()) * (_ - _))
    have := (line E).unit
    change IsUnit ((line E).alg (X () * (X ()^2-1))) at this
    rw [map_mul, map_sub, map_pow, map_one] at this
    exact this
  have u : IsUnit (g Geometry.line.poly) := by
    simpa [g, Geometry.line] using h
  refine ⟨IsLocalization.Away.lift _ u, (IsLocalization.Away.lift_eq _ _ (X ())).trans ?_⟩
  exact aeval_X ..

open Geometry in
lemma match_sheet {T : Type} [TopologicalSpace T] [LocallyPathConnectedSpace T]
    {u : C(T,Geometry.line.domain)} (s : F.Sheet Ix u)
    (e : F.Frame Ix) (h : ChartModel e) (x : T) :
    ∃ B : ComparisonBranch, (u x).val () ∈ B.dom ∧
      ∀ᶠ y in 𝓝 x, (F.comparison e (s.b y)).val = B.comparisonMatrix ((u y).val ()) := by
  obtain ⟨U,hx,p,-,he⟩ := F.exists_patch (u x) (s.b x)
  obtain ⟨B,d,c⟩ := h.branch p
  refine ⟨B,d.symm ▸ hx,?_⟩
  filter_upwards [agree s x p hx he] with y hy
  obtain ⟨hy,he⟩ := hy
  rw [← he, ← p.comparisonFamily_comparison, c]

open GeometricFamilies Cell

@[expose] public def BettiBranches
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (X : Panel 2 (line E).H Ix) : Prop :=
  ∀ s, ∃ B : ComparisonBranch, coord s ^ 2 ∈ B.dom ∧
    ∀ᶠ t in 𝓝 s, ((X.P t)⁻¹).val = B.comparisonMatrix (coord t ^ 2)

public lemma has_panel
    [BettiMarkingLaws] [MarkedGeneratorLaws] [GriffithsVariation] [Frames.PeriodBC] [HBFinite]
    (cal : Geometry.CalibrationDictionary)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ X : Panel 2 (line E).H Ix, X.Sound ∧ X.Integral ∧ X.BettiIntegral ∧ BettiBranches X := by
  obtain ⟨e,h⟩ := cal.frame
  obtain ⟨d,hd⟩ := has_map E
  obtain ⟨X,u,b,hu,hs,⟨hi,hb⟩,hp⟩ := panel Geometry.F cal.cal e d
  refine ⟨X,hs,hi,hb,fun s => ?_⟩
  have par t : (u t).val () = coord t ^ 2 := by
    rw [hu, hd, map_pow]
  simp_rw [← par, hp]
  exact match_sheet b e h s

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily
