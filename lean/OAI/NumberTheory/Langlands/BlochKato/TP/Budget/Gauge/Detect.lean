module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.GaugeLemmas
public import OAI.NumberTheory.Langlands.BlochKato.TP.Principle

/-!
# Gauge detection via spectral gap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open ED Cap

variable {R : Type} [CommRing R] [Algebra K0 R] [IsReduced R]
variable {U : Type} [AddCommGroup U] [Lattice U] [Module ℝ U]
variable [IsOrderedAddMonoid U] [PosSMulMono ℝ U]
variable {B : Budget R U}
variable [B.Scalar]
variable {E : Point} [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [Quartic] [Package] [RadAPI]
variable {M : ℕ} [NeZero M]

lemma Gauge.detect {n : ℕ} {y : Pulse B (J M)} {d : U} {r : ℝ}
    (hy : B.Gauge d r (n • y)) (h : B.Radial E) (hd : n ∣ M) (hr : 0 < r)
    (bound : 8 * r ≤ n) : n • y = 0 := by
  refine Color.Gauge.detect (ready_low h.closed _) ?_ hr hd hy bound
  intro e he hm
  obtain ⟨hm, hl⟩ := (mem_low (by norm_num)).mp hm
  refine (h.day.gap he ⟨_, (mem_ear h.closed).mp hm⟩ Band.high_pos le_rfl
    (by norm_num [Band.high])).mpr ?_
  rw [Spectrum.slice_apply]
  exact sub_eq_zero.mpr (e.below.trans hl.symm)

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
