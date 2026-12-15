module
public import OAI.NumberTheory.Beal.Cone.Sector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open Cone

/-- If two momenta in sectors `I` and `J` sum to one in `K`, the output
energy is at most the sum of input energies.

We include zero radii (zero energy); slope sectors are closed. -/
def EnergyLe (I J K : Sector) (f g h : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, ∀ r₁ r₂ r : ℝ,
    0 ≤ r₁ → 0 ≤ r₂ → 0 < r → r₁ + r₂ = r → r₁ * x + r₂ * y = r * z →
      r * h r ≤ r₁ * f r₁ + r₂ * g r₂

variable {I J K : Sector} {f g h f' g' h' : ℝ → ℝ}

lemma EnergyLe.swap (e : EnergyLe I J K f g h) : EnergyLe J I K g f h := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [add_comm]
  exact e y hy x hx z hz _ _ _ h₂ h₁ hr ((add_comm ..).trans hadd) ((add_comm ..).trans hs)

lemma weight_mono {r : ℝ} (hr : 0 ≤ r) (h : ∀ r, 0 < r → f r ≤ g r) : r * f r ≤ r * g r := by
  rcases hr.eq_or_lt with rfl|hr
  · simp
  · exact mul_le_mul_of_nonneg_left (h r hr) hr.le

lemma EnergyLe.mono (e : EnergyLe I J K f g h)
    (hf : ∀ r, 0 < r → f r ≤ f' r) (hg : ∀ r, 0 < r → g r ≤ g' r)
    (hh : ∀ r, 0 < r → h' r ≤ h r) : EnergyLe I J K f' g' h' := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  exact (weight_mono hr.le hh).trans ((e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs).trans
    (add_le_add (weight_mono h₁ hf) (weight_mono h₂ hg)))

lemma EnergyLe.sector {I' J' K' : Sector} (e : EnergyLe I J K f g h)
    (hI : I' ≤ I) (hJ : J' ≤ J) (hK : K' ≤ K) : EnergyLe I' J' K' f g h :=
  fun x hx y hy z hz => e x (hI hx) y (hJ hy) z (hK hz)

lemma EnergyLe.const (t : ℝ) : EnergyLe I J K (fun _ => t) (fun _ => t) (fun _ => t) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hadd _
  rw [← add_mul, hadd]

lemma EnergyLe.add (e : EnergyLe I J K f g h) (e' : EnergyLe I J K f' g' h') :
    EnergyLe I J K (fun r => f r + f' r) (fun r => g r + g' r) (fun r => h r + h' r) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  rw [mul_add, mul_add, mul_add, add_add_add_comm]
  exact add_le_add (e x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)
    (e' x hx y hy z hz _ _ _ h₁ h₂ hr hadd hs)

lemma EnergyLe.dilate (e : EnergyLe I J K f g h) {t : ℝ} (ht : 0 < t) :
    EnergyLe I J K (fun r => f (t * r)) (fun r => g (t * r)) (fun r => h (t * r)) := by
  intro x hx y hy z hz r₁ r₂ r h₁ h₂ hr hadd hs
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  apply e x hx y hy z hz _ _ _ (mul_nonneg ht.le h₁) (mul_nonneg ht.le h₂) (mul_pos ht hr)
  · rw [← mul_add, hadd]
  · rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add, hs]

end OAI.NumberTheory.Beal.Profile
