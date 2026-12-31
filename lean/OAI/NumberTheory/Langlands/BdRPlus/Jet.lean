module

public import OAI.NumberTheory.Langlands.PeriodRealization
import OAI.ArithmeticGeometry.Langlands.DVRHull.DVRJet
import OAI.NumberTheory.Langlands.PeriodAux.BanachQuotient

/-!
# Finite jets of de Rham periods

The jet spaces are ultrametric Banach algebras. Construction by quotient
of the unit circle algebra. We expose the projections from the unit circle
and BdR+.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BdRPlus

open ArithmeticGeometry.Langlands

open FF

variable [FF.Theory] (p : ℕ) [Fact p.Prime] (n : ℕ)

private def ideal : Ideal (Bt p (Cp p) .unit) := Ideal.span {FF.t p (Cp p) .unit ^ n}

private instance : IsClosed (ideal p n : Set (Bt p (Cp p) .unit)) := PeriodAux.closed_span _

public section

/-- The n-th jet space. -/
def Jet : Type := Bt p (Cp p) .unit ⧸ ideal p n

@[no_expose] instance : NormedCommRing (Jet p n) :=
  inferInstanceAs (NormedCommRing (Bt p (Cp p) .unit ⧸ ideal p n))

instance : CompleteSpace (Jet p n) :=
  inferInstanceAs (CompleteSpace (Bt p (Cp p) .unit ⧸ ideal p n))

instance : IsUltrametricDist (Jet p n) := PeriodAux.quotient_ultra (ideal p n)

@[no_expose] instance : NormedAlgebra ℚ_[p] (Jet p n) :=
  inferInstanceAs (NormedAlgebra ℚ_[p] (Bt p (Cp p) .unit ⧸ ideal p n))

/-- Projection from the unit circle. -/
def proj : Bt p (Cp p) .unit →ₐ[ℚ_[p]] Jet p n :=
  Ideal.Quotient.mkₐ _ (ideal p n)

theorem norm_proj_le (x) : ‖proj p n x‖ ≤ ‖x‖ := Ideal.Quotient.norm_mk_le _ _

theorem continuous_proj : Continuous (proj p n) := by
  have : LipschitzWith 1 (proj p n) := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_proj_le _ _ _)
  exact this.continuous

theorem proj_surjective : Function.Surjective (proj p n) := Ideal.Quotient.mk_surjective

theorem proj_eq_zero (x) : proj p n x = 0 ↔ FF.t p (Cp p) .unit ^ n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

variable [FF.Theta] [FF.TLaws] [PeriodRings] [PeriodRingModel] [PeriodRealization]

/-- Projection of de Rham periods to jets. -/
def jet : BdRPlus p →ₐ[ℚ_[p]] Jet p n := (hull p).jet n

theorem jet_ofCircle (x) : jet p n (ofCircle p x) = proj p n x :=
  (hull p).jet_ι n x

theorem jet_surjective : Function.Surjective (jet p n) := (hull p).jet_surjective n

theorem jet_eq_zero (x) : jet p n x = 0 ↔ t p ^ n ∣ x := by
  rw [← ofCircle_t]
  exact (hull p).jet_eq_zero_iff n

theorem jet_eq (x y) : jet p n x = jet p n y ↔ t p ^ n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, jet_eq_zero]

theorem jet_smul_eq (g : Gp p) {x y} (h : jet p n x = jet p n y) :
    jet p n (g • x) = jet p n (g • y) := by
  rw [jet_eq] at h
  rw [jet_eq, ← smul_sub]
  have ht : t p ∣ g • t p := by rw [smul_t, Algebra.smul_def]; exact dvd_mul_left _ _
  apply (pow_dvd_pow_of_dvd ht _).trans
  let f := MulSemiringAction.toRingHom _ (BdRPlus p) g
  change f (t p) ^ n ∣ f _
  rw [← map_pow]
  exact map_dvd f h

theorem continuous_jet_smul (x : BdRPlus p) :
    Continuous (fun g : Gp p => jet p n (g • x)) := by
  obtain ⟨y, hy⟩ := proj_surjective p n (jet p n x)
  have h (g : Gp p) : jet p n (g • x) = proj p n (g • y) := by
    rw [← jet_ofCircle, ← smul_ofCircle]
    exact jet_smul_eq p n g (by rw [jet_ofCircle, hy])
  simp_rw [h]
  exact (continuous_proj p n).comp (continuous_id.smul continuous_const)

end
end OAI.NumberTheory.Langlands.BdRPlus
