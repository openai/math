module

public import OAI.NumberTheory.Langlands.PeriodRealization
public import OAI.ArithmeticGeometry.Langlands.FF.WittTheta
public import OAI.ArithmeticGeometry.Langlands.FF.Divisors

/-!
# The map from Ainf

We use the canonical factorization through the unit-circle FF ring.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands.FF

namespace BdRPlus

variable [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization] [WittData]
variable {p : ℕ} [Fact p.Prime]

/-- Canonical map from Witt vectors. -/
def ofAinf (p : ℕ) [Fact p.Prime] : AinfC p →+* BdRPlus p :=
  (ofCircle p).toRingHom.comp (B.ofWitt p _ _)

theorem ofAinf_apply (x : AinfC p) :
    ofAinf p x = ofCircle p (B.ofWitt p _ _ x) := rfl

theorem ofAinf_injective (p : ℕ) [Fact p.Prime] [TLaws] :
    Function.Injective (ofAinf p) :=
  fun _ _ h => B.ofWitt_injective (ofCircle_injective p h)

@[simp] theorem theta_ofAinf (x : AinfC p) :
    theta p (ofAinf p x) = (Ainf.theta p _ x : Cp p) := by
  rw [ofAinf_apply, theta_ofCircle, theta_ofWitt]

@[simp] theorem ofAinf_algebraMap (x : ℤ_[p]) :
    ofAinf p (algebraMap _ _ x) = algebraMap ℚ_[p] _ x := by
  rw [ofAinf_apply, B.ofWitt_algebraMap, AlgHom.commutes]

set_option backward.isDefEq.respectTransparency.types false in
theorem smul_ofAinf (g : Gp p)
    (h : ∀ x : Cp p, ‖g • x‖ ≤ ‖x‖) (x : AinfC p) :
    g • ofAinf p x =
      ofAinf p (Ainf.map p (MulSemiringAction.toRingHom _ _ g) h x) := by
  rw [ofAinf_apply, smul_ofCircle, ofAinf_apply, ← mapA_ofWitt]
  rfl

variable (p) [Divisors]

theorem associated_ofAinf_xi :
    Associated (ofAinf p (Ainf.xi p)) (t p) := by
  rw [ofAinf_apply, ofWitt_xi, ← ofCircle_t]
  exact Associated.map _ ((associated_xi_xiP _).trans associated_xiP_t_unit)

theorem associated_ofAinf_mu :
    Associated (ofAinf p (WittVector.teichmuller p (Tilt.eps p) - 1)) (t p) := by
  rw [ofAinf_apply, map_sub (B.ofWitt ..), B.ofWitt_teichmuller, map_one, ← ofCircle_t]
  apply Associated.map
  have h : ∀ s ∈ Region.unit, (p : ℝ)⁻¹ < s := fun s hs =>
    Region.mem_unit.mp hs ▸ inv_lt_one_of_one_lt₀ (one_lt_p p)
  have e : eps p (Cp p) = (Tilt.eps p).val := Tilt.ext fun _ => rfl
  rw [← e]
  exact associated_mu_t h

end BdRPlus

end OAI.NumberTheory.Langlands
