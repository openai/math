module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FrameDescent
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Determinant
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundaryFrames

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Matrix inversion and descent of flatness
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

namespace InternalDetector

omit [Tangent.Current] in
private lemma kinv {R n : Type} [Field R] [DecidableEq n] [Fintype n]
    (K : Subfield R) (A : Sq n R) (h : ∀ r c, A r c ∈ K) (r c) : A⁻¹ r c ∈ K := by
  let B : Sq n K := of fun r c => ⟨_, h r c⟩
  change (K.subtype.mapMatrix B)⁻¹ r c ∈ K
  rw [inv_mapMatrix]
  exact (B⁻¹ r c).prop

omit [Tangent.Current] in
lemma inverseClosedWorld : ∀ᵂ M, InverseClosed := by
  eventually M =>
  intro n _ K A h r c
  exact via_eq (kinv K (asMat ℂ n.E n.E A)
    (fun i j => via_eq (h i j) (by lin_transfer; rfl)) r c)
    (by lin_transfer; rfl)

lemma frameDescentWorld : ∀ᵂ M, FrameDescent := by
  eventually M =>
  intro n _ Y e d hy he z hz
  unfold EstimateFamily.frame frameGradient formGradient formAt
  constructor
  case unit =>
    lin_transfer [hz]
    exact id
  case flat =>
    intro i j
    lin_transfer [hy,hz]
    intro h u
    exact (face_legal h.periodVariation Y.c h.adapts z u).flat i j
  case lower =>
    intro i r s l
    have l' : asVec ℤ n.E ✧Y.e r < asVec ℤ n.E ✧Y.e s - 1 := by
      unfold Labels at he
      rw [← he]
      dsimp only
      exact_mod_cast l
    lin_transfer [hy,hz,l']
    intro h u l
    exact (face_legal h.periodVariation Y.c h.adapts z u).lower i r s l
