module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Route
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas

/-!
# Gauge and cap operations in depth routes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular

open ED Cap

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U] [Module ℝ U]
variable {B : Budget R U} {M : ℕ}

variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {X : Shape B ℝ} (h : X.Regular)
variable {a e : U} {b b' : ℝ} {x : B.Trunc}

include h

lemma route_le_ear (a : U) (b : ℝ) : X.route a 0 b ≤ (B.ear a).toAddSubgroup := by
  intro x hx
  simp only [mem_route, strip, add_zero] at hx
  exact (Budget.mem_ear h.costs_closed).mpr (h.family_le _ _ _ hx)

lemma cut_ear_route (hx : x ∈ B.ear a) (b : ℝ) :
    B.onTrunc.cut b x ∈ X.route a 0 b := by
  by_cases hb : 0 < b
  · apply h.route_of_strip (I := .upto b hb)
    simp only [strip, add_zero]
    rw [B.val_cut, ← B.slice_upto b hb, h.family_nonpos]
    · exact B.layer.slice_mem_family _ ((Budget.mem_ear h.costs_closed).mp hx)
    · exact fun r hr => by simpa using (show r ≤ b from hr.2)
  · rw [B.onTrunc.cut_nonpos (le_of_not_gt hb)]
    exact zero_mem _

variable [Algebra K0 R]

lemma low_le_route (hb : 0 < b) : B.low a b ≤ X.route a 0 b := by
  intro x hx
  obtain ⟨he, hs⟩ := (Budget.mem_low hb).mp hx
  have : B.onTrunc.cut b x = x := Spectrum.Trunc.ext hs.eq
  exact this ▸ h.cut_ear_route he b

variable [B.Scalar]

lemma scalar_sensor (a : U) (s : ℝ) (x : K0) :
    algebraMap K0 B.Trunc x ∈ X.sensor a s :=
  h.quiet_le_sensor _ _ (B.scalar_quiet x)

lemma scalar_route (he : 0 ≤ e) (hb : 0 ≤ b) (x : K0) :
    algebraMap K0 B.Trunc x ∈ X.route a e b := by
  refine h.route_mono le_rfl he hb ?_
  rw [h.route_zero]
  exact h.scalar_sensor _ _ _

lemma cost_sensor (a : U) (s : ℝ) :
    Cost (fun _ => (X.sensor a s).toAddSubgroup) :=
  Cost.const _ (h.scalar_sensor a s) (fun _ _ hx hy => (X.sensor a s).mul_mem hx hy)

lemma cost_route (a : U) (he : 0 ≤ e) (hb : 0 ≤ b) :
    Cost (fun t => X.route a (t • e) (t * b)) where
  scalar x := h.scalar_route (by rw [zero_smul]) (by rw [zero_mul]) x
  mono _ htt' := h.route_mono le_rfl
    (smul_le_smul_of_nonneg_right htt' he) (mul_le_mul_of_nonneg_right htt' hb)
  mul ht ht' _ _ hx hy := by
    rw [add_smul, add_mul]
    exact h.mul_mem_route (mul_nonneg ht hb) (mul_nonneg ht' hb) hx hy

lemma cost_route_zero (a : U) : Cost (X.route a 0) := by
  simpa using h.cost_route a (le_refl 0) zero_le_one

variable [Quartic] [Package] [NeZero M]
variable {ℓ : Label B.Trunc (J M)} {s : ℝ}

lemma reference_sensor (hℓ : Color.of B.quiet ℓ ∈ X.pulse (J M) a s) :
    In (X.sensor a s).toAddSubgroup (J.reference ℓ) :=
  (h.cost_sensor a s).reference le_rfl (h.fits.mp (h.of_mem_pulse.mp hℓ))

lemma reference_route (hb : 0 ≤ b)
    (hℓ : Color.of B.quiet ℓ ∈ X.pulse (J M) a (1 - b)) :
    In (X.route a 0 b) (J.reference ℓ) :=
  (h.reference_sensor hℓ).mono (h.sensor_le_route hb)

end OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Regular
