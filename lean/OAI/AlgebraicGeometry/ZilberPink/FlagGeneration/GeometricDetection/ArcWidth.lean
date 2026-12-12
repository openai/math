module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameExpansion
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFrames
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Vector

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Infinitely many points on a coordinate arc
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

abbrev readSlope [M : World] {n : Ix} (Y : EstimateFamily n) (a : Y.Slope) (i : Ax Y) : ★ℂ :=
  ☆(a i)

lemma slopes : ∀ᵂ M, ∀ {n : Ix} (Y : EstimateFamily n) [Finite (Ax Y)],
    Function.Surjective (readSlope Y) := by
  eventually M =>
  intro n Y _ f
  obtain ⟨a,rfl⟩ := ‡(asVec_surjective ℂ) (Ax Y) f
  refine ⟨✧a, ?_⟩
  funext i
  simp only [asVec, idIx]
  transfer
  rfl

omit [Tangent.Current] in
private lemma infinite [M : World] [Arith M] {U : Set (★ℂ)}
    (h : ∀ z : ★ℂ, z ≠ 0 → ∃ w ∈ U, w ≠ 0 ∧ cnorm w < cnorm z) :
    U.Infinite := by
  intro hu
  obtain ⟨x,hx,hx',-⟩ := h 1 one_ne_zero
  obtain ⟨z,⟨-,hz⟩,min⟩ := Set.exists_min_image (U \ {0}) cnorm hu.sdiff ⟨x,hx,hx'⟩
  obtain ⟨w,hw,hw',le⟩ := h z hz
  exact le.not_ge (min w ⟨hw,hw'⟩)

lemma CompatibleFrame.wide : ∀ᵂ M,
    ∀ [AutWorld M] {n : Ix} [Finite n.E] {Y : EstimateFamily n} [Finite (Ax Y)] {S : Scale}
    {y} (r : CompatibleFrame Y S y), r.restrictedCoordinates.Wide := by
  eventually M =>
  intro _ n _ Y _ S y r a
  obtain ⟨b,hb⟩ := ‡slopes Y (fun i => (a i : ★ℂ))
  apply infinite
  intro z hz
  change ¬ z = 0 at hz
  obtain ⟨w,hw,le,p,hp,h⟩ :
      ∃ w, ¬ w = 0 ∧ cnorm w < cnorm z ∧ ∃ p, RegularCenter Y p ∧
        ∀ i, loc Y p i = loc Y y i + w * readSlope Y b i := by
    have f := r.fresh
    transfer [f,hz]
    obtain ⟨w,hw,le,p,hp,h⟩ := step_face y (G:=sheet Y.g) f b hz
    exact ⟨w,hw,le,p,hp,fun i => congrFun h i⟩
  refine ⟨w,⟨⟨w,⟨p,hp⟩,?_⟩,rfl⟩,hw,le⟩
  intro i
  change loc Y p i = _
  rw [h, r.here,hb]
  rfl
