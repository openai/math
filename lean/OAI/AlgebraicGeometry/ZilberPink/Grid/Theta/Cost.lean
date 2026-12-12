module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Theta.Bounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.TensorPowers
import all OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Comparison
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrectionsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelThreeCurveResults
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.FieldTransportProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon.BandCoordinatesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ClassicalReadingsProofs

/-!
Coupons on a given compact with an absolute constant.
Proof adapted from PeriodBounds.CuspComparison.Comparison and PeriodBounds.CuspComparison.TensorPowers, and a line from PeriodBounds.CuspComparison.BandIdentification.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
open OAI.NumberTheory.Transcendence.PeriodBounds

open CuspComparison CuspComparison.Noon Filter ThetaGates SurfaceMetric Lamp
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped UpperHalfPlane MatrixGroups Alphabet
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp.CuspTransport.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Noon.Pipes.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.TorusGridLaws.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Triad.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeExcursions.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Postmark.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Stamp.Press.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TensorFacts.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.ArenaPricing.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateCosts.holds

variable (I : Type) [Finite I] [Nonempty I]

theorem coupons (R : LevelThreeModel) (hc : Coast R.g R.p) (K : Set ℍ) (hK : IsCompact K) :
    ∃ J E : ℝ, 0 < J ∧ 0 < E ∧ ∀ᶠ k in atTop,
      ∀ e : Engine, e.k = k →
      ∀ᶠ n in atTop, ∃ p : CuspComparison.JointEstimates R hc e.arena I n,
        p.cost ≤ J / k ∧ ∀ z ∈ K,
          dist (p.enter ((CuspComparison.constellation I (activation e) z).rho n))
            (p.field z)^2 ≤ E * (√(Real.log k) + 1) := by
  obtain ⟨H,core,high⟩ := ((Triad.core_exhaust hK).and (eventually_ge_atTop 1)).exists
  obtain ⟨L,hL,ll⟩ := CuspTransport.supply
  obtain ⟨L',hL',scores⟩ := ll H high
  obtain ⟨β,hβ⟩ := good_beta
  obtain ⟨D,nD,budget⟩ := CuspTransport.rates K hK _ (isCompact_singleton (x := β)) (by simpa using hβ)
  obtain ⟨C,F,tickets⟩ := Postmark.rates K hK _ (isCompact_singleton (x := β)) Digit.val
    (by exact_mod_cast Digit.prime.one_lt.le)
  obtain ⟨U,u⟩ := playbill K hK C (F toll)

  have nc : (0:ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos
  let G := 2 * ((D+1)^2 + |U| + 1)
  refine ⟨Nat.card I * (L + L' + 1), Nat.card I * G, by positivity,
    by unfold G; positivity, ?_⟩
  filter_upwards [budget, LatticeExcursions.exists_voyage K hK β] with k gp avail
  rintro eng rfl
  obtain ⟨P,rd,hp⟩ := Pipes.pitch eng.fuel.k_one
  filter_upwards [u eng, Pipes.reach (.inl rfl) rd] with n on reach
  obtain ⟨l,r⟩ := reach n
  obtain ⟨e,he⟩ := (Pipes.chord r).2.2
  obtain ⟨_,_,_,_⟩ := CuspTransport.alphabets l r.powered
  have := CuspTransport.bit eng.fuel
  have deliver := scores eng.fuel l 0 r.powered
  obtain ⟨⟨r',q,-⟩,h⟩ := deliver.2 R hc ThetaGates.base l.half
  obtain ⟨s,p,-,hp'⟩ := h r' q
  let a := activation eng
  have approx (τ) (hτ : τ ∈ K) :
      dist (psi p τ) (stage eng.fuel l e (plume a τ n)) ^ 2 ≤
        G * (√(Real.log eng.k) + 1) := by
    obtain ⟨Z,g1,g2⟩ := ((tickets l _ P (by rw [r.high]; exact dvd_mul_right ..) hp).and
      (gp l)).exists
    let b := ThetaGates.base
    obtain ⟨V,-⟩ := avail τ hτ (l.starts b τ) Z
    obtain ⟨dst,quiet⟩ := g1 τ hτ β rfl b V eng.arena

    have good := ActivationEstimate.transport (law eng) he V (Postmark.lower V eng.arena).2 dst
      (quiet _ _ (law eng))
    have err := (deliver.1.leeway p).error
      1 τ (core τ hτ) τ (one_smul ..) b (by simp [b]) V D
    have near := (err.2 (fun _ _ => g2 τ hτ β rfl b V _ 0 rfl _)).2
    rw [map_one, map_one] at near
    erw [stage]
    apply le_trans (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (shelf _ V) _) _)
    apply le_trans (add_sq_le ..)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ dist_nonneg near 2)
      (show _ ≤ U * (√(Real.log eng.k)+1) from ?_)) zero_le_two) ?_
    · rw [shelf, deliver.1.switch.isometry.dist_eq, ← dist_run (invG e)]
      erw [run_inv e (plume a τ n)]
      exact on τ hτ _ good
    · unfold G
      linarith only [Real.sqrt_nonneg (Real.log eng.k),
        mul_nonneg (sq_nonneg (D+1)) (Real.sqrt_nonneg (Real.log eng.k)),
        mul_le_mul_of_nonneg_right (le_abs_self U)
          (show 0 ≤ √(Real.log eng.k)+1 by positivity)]
  have wind := Horn.tensorPowers_holds
  obtain ⟨_,pw⟩ := wind.exists_power eng.fuel (SweepEstimates.Wind.single _ l (psi p) e) I
  obtain ⟨⟨_,forms⟩,c,d⟩ := wind.repeat_pack eng.fuel e he deliver.1 hp' approx pw
  refine ⟨forms.chorus, c.trans ?_, fun z hz => (d z hz).trans ?_⟩

  · rw [mul_div_assoc,add_div,add_div]
    have hk : 1 ≤ eng.k := eng.fuel.k_one
    have hk0 : 0 < eng.k := by linarith only [hk]
    gcongr
    exact le_self_pow₀ hk (by decide)
  · rw [← mul_assoc]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
