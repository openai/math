module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ComparisonMaps
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneBound
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExponentialCost
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExternalMatrices
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.OrbitApproximation
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-! Spin cost, ordinary gauge cost and using the NearOrbit settlement for the casts. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

open FlagGeneration.GrowthBounds (HeightBound)

lemma Cert.price : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → Limited X.price := by
  eventually M =>
  intro _ _ n _ X S d x j c
  have k := c.good
  apply (Limited.natCast d).of_le
  · transfer; positivity
  · transfer [k]
    exact_mod_cast k.K_le

lemma Cert.gauge_cost : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
      ∀ p, Both (Cost S.k d) (X.gauge S j p) := by
  eventually M =>
  intro _ _ n _ X S d x j c h p
  have := h.giant
  obtain ⟨u,r⟩ := ‡Cert.pitch c h p
  have a : Cost S.k d ((S.C*S.k)^d) := by
    simpa using h.Ck_cost.pow h.Ck.nonneg d h.k
  apply ‡(asGL_bound ℝ) ‡readsReal a
  have k := c.good
  have w := r.ready
  transfer [k,w,r.le.trans h.le_Ck,h.Ck.one_le]
  exact (k.cuspEstimate.gauge_bound _ w.mem u _ w.one_le w.bulk ‹_›).trans
    (pow_le_pow_right₀ ‹_› (by simpa using k.K_le))

lemma Cert.spin : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ p (τ : ★ℂ), Holds (Poly S.k) τ → Both (Poly S.k) ((X.snap S j).spin p τ) := by
  eventually M =>
  intro _ _ n _ X S d x j c h p τ t
  have := h.giant
  rw [(‡shotEq X S j p).spin]
  have k := c.good
  obtain ⟨B,e⟩ := ‡price_mat n.E n.E ✧X.c.N (standard_natCast d) (by
    transfer [k]
    exact HeightBound.extend k.cuspEstimate.light le_rfl k.K_le)
  let A : iMat ℂ n.E n.E := ✧(τ • X.c.nc)
  have eq : asMat ℂ n.E n.E A = τ • B.map (Rat.castHom (★ℂ)) := by
    have cast : Rat.castHom (★ℂ) = (algebraMap (★ℚ) (★ℂ)).comp (Rat.castHom _) :=
      Subsingleton.elim ..
    rw [cast,RingHom.coe_comp, ← Matrix.map_map, ← e]
    lin_transfer +zeta
    rfl
  have g := ‡nilExp_cost (p := Poly S.k) n.E A
    (by transfer +zeta; exact (X.c.nil.map (algebraMap ℚ ℂ).mapMatrix).smul τ)
    (by rw [eq]; exact (max_rat (p := Poly S.k) _).smul t)
  convert g using 1
  apply congrArg (asGL ℂ _)
  transfer +zeta
  rfl

variable [Rules]

lemma Cert.H (nearOrbit : DeligneBound) : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S d x j}, X.Cert S d x j → S.Good →
    ∀ p, Both (Poly S.k) ((X.snap S j).H p) := by
  eventually M =>
  intro _ _ n _ X S d x j c h p
  have := ‡indexWorld
  have := h.giant
  obtain ⟨u,r⟩ := ‡Cert.pitch c h p
  have cd := (n.finite_iff.mp inferInstance).max (standard_natCast d)
  have t := ‡nearOrbit n _ (X.fiber (X.landing (j p))) _ cd h.k (by
    have k := c.good
    have w := r.ready
    have l := r.le
    transfer [k,w,l]
    obtain ⟨-,i,s⟩ := (max_le_iff.trans (and_congr_right' max_le_iff)).mp w.room
    exact k.cuspEstimate.nearOrbit k.periodVariation (le_max_left ..)
      (k.w_le.trans (le_max_right ..)) (k.L_le.trans (le_max_right ..))
      (k.K_le.trans (le_max_right ..)) _ _ k.adapts k.withinBound _ w.mem
      u w.one_le w.bulk w.unit i s l)
  rw [(‡shotEq X S j p).H]
  apply ‡(asGL_bound ℂ) readsComplex t
  transfer
  exact le_rfl

end OAI.AlgebraicGeometry.ZilberPink.Availability.EstimateFamily
