module

public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.ArithmeticGeometry.Langlands.CpUnram
public import OAI.NumberTheory.Langlands.Witt.Laurent.PAdic
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlacesBasic
public import OAI.NumberTheory.Langlands.PlacesFrobenius
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Place.Map
import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.ArithmeticGeometry.Langlands.PeriodInertia
import OAI.ArithmeticGeometry.Langlands.CpUnram.LiftWitt

/-!
# Witt lift of embeddings at an unramified prime
-/

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.CpUnram

open NumberTheory.Langlands

open NumberTheory.Langlands.Witt
open scoped Witt.Laurent.PAdic

variable {E : Type} [Field E] [NumberField E]
variable {p : Nat.Primes} (v : AbovePrime E p) (τ : E →ₐ[ℚ] QpBar p.val)
  (hτ : ∀ x, ‖τ x‖ = v.1.toPlace.abv x) (hr : v.1.ramIdx ℚ = 1)

open WithZero WithZeroMulInt

private lemma gap {z : WithZero (Multiplicative ℤ)} (h : z < 1) :
    z ≤ exp (-1) := by
  cases z with
  | zero => exact zero_le
  | coe z =>
    have : z.toAdd < 0 := coe_lt_coe.mp h
    apply coe_le_coe.mpr
    change z.toAdd ≤ -1
    omega

open _root_.NumberField

private lemma gap_abv (w : FinPlace E) (hw : w.ramIdx ℚ = 1) (x : E)
    (h : w.toPlace.abv x < 1) : w.toPlace.abv x ≤ (w.p.val : ℝ)⁻¹ := by
  rw [w.ramIdx_rat] at hw
  rw [w.abv_eq] at h
  rw [← w.abv_p, w.abv_eq, w.abv_eq, ← map_natCast (algebraMap (𝓞 E) E),
    w.valuation_of_algebraMap, w.intValuation_p, hw, Nat.cast_one]
  exact (toNNReal_strictMono w.one_lt_scale).monotone
    (gap ((toNNReal_lt_one_iff w.one_lt_scale).mp h))

include hτ hr

private theorem τ_mem (x : E) : τ x ∈ periodUnram p.val := by
  refine periodUnram.mem_of_gap p.val τ.fieldRange.toSubfield ?_ ⟨x, rfl⟩
  rintro _ ⟨y, rfl⟩ h
  change ‖τ y‖ < 1 at h
  change ‖τ y‖ ≤ _
  rw [hτ] at h ⊢
  simpa only [v.property] using gap_abv _ hr _ h

private def unramEmb : E →+* periodUnram p.val :=
  τ.toRingHom.codRestrict _ (τ_mem v τ hτ hr)

private theorem exists_lift :
    ∃ f : v.1.Comp →ₐ[ℚ_[p.val]] CpUnram p.val,
      Isometry f ∧ ∀ x : E, f (algebraMap E _ x) = lift _ (unramEmb v τ hτ hr x) := by
  let t := (lift p.val).toRingHom.comp (unramEmb v τ hτ hr)
  have ht (x) : ‖t x‖ = v.1.toPlace.abv x := by
    change ‖lift _ (unramEmb v τ hτ hr x)‖ = _
    rw [norm_lift]
    exact hτ x
  let f : v.1.Comp →+* CpUnram p.val := v.1.toPlace.extend t ht
  have hf : Isometry f := v.1.toPlace.isometry_extend t ht
  have comm (x : ℚ_[p.val]) : f (algebraMap _ _ x) = algebraMap _ _ x := by
    induction x using (Padic.denseRange_ratCast _).induction_on with
    | hp => exact isClosed_eq (hf.continuous.comp (continuous_algebraMap _ _))
                 (continuous_algebraMap _ _)
    | ih => rw [map_ratCast, map_ratCast, map_ratCast]
  exact ⟨⟨f, comm⟩, hf, v.1.toPlace.extend_algebraMap t ht⟩

/-- The Witt lift of the embedding at the unramified place. -/
public def tauNR : v.1.Comp →ₐ[ℚ_[p.val]] CpUnram p.val :=
  (exists_lift v τ hτ hr).choose

public theorem isometry_tauNR : Isometry (tauNR v τ hτ hr) :=
  (exists_lift v τ hτ hr).choose_spec.1

private theorem tauNR_map (x : E) :
    tauNR v τ hτ hr (algebraMap E _ x) = lift _ (unramEmb v τ hτ hr x) :=
  (exists_lift v τ hτ hr).choose_spec.2 x

public theorem theta_tauNR (x : E) :
    theta p.val (tauNR v τ hτ hr (algebraMap E _ x)) =
      algebraMap (QpBar p.val) (Cp p.val) (τ x) := by
  rw [tauNR_map, theta_lift]
  rfl

variable [IsGalois ℚ E]

public theorem frob_tauNR (x : E) :
    Laurent.frob (tauNR v τ hτ hr (algebraMap E _ x)) =
      tauNR v τ hτ hr (algebraMap E _ (v.1.arFrob ℚ x)) := by
  rw [tauNR_map, tauNR_map, frob_lift _ (periodUnram.isFrob_aFrob _)]
  congr 1
  have h : v.1.Induces (algebraMap ℚ ℚ_[p.val]) τ.toRingHom := by
    refine ⟨Padic.denseRange_ratCast _, fun y => ?_, hτ⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact τ.commutes y
  exact Subtype.ext ((periodUnram.coe_restrict _ _).trans (h.aFrob_apply hr x))

end OAI.ArithmeticGeometry.Langlands.CpUnram
