module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.InternalDetector
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Standard

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Internal families from geometric detectors
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

private lemma internalFamilyAux : ∀ᵂ M, ∀ (X : InternalSystem),
    (∀ m : ℕ, ∃ (d : ℕ) (k : ★ℕ), Standard k ∧ ☆(BoundedFamily X ⬡((m:★ℕ)) ⬡((d:★ℕ)) k)) →
    InternalFamily X := by
  eventually M =>
  intro X f
  choose d k std offer using f
  refine ⟨d,fun m s => ?_⟩
  obtain ⟨n,Y,w,h⟩ : ∃ (n : Ix) (Y : EstimateFamily n) (w : InternalDetector X Y),
      ☆(w.SatisfiesBounds ⬡((m:★ℕ)) ⬡((d m:★ℕ)) ⬡(k m) s) := by
    have t := offer m
    transfer [t]
    exact t s
  exact ⟨n,Y,w,(k m),std m,h⟩

theorem DetectorFamily.internalFamily [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good) [Nonempty X.X.n]
    (gw : DetectorFamily X.X.V) : ∀ᵂ M, InternalFamily ☆X := by
  obtain ⟨t,k,offer⟩ := bounded_detectors X hx gw
  eventually M =>
  refine ‡internalFamilyAux ☆X ?_
  intro m
  obtain ⟨d,hd⟩ := ‡(t.std) (standard_natCast m)
  refine ⟨d,☆k,‡(standard_fixed k),?_⟩
  transfer [hd]
  rw [hd]
  exact offer _
