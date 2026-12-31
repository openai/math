module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Hyperfinite sum estimates

The index type is fixed (allows empty); the summation set can vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E]
  {I : Type*} {s : ℋ (Finset I)} {f : ℋ (I → E)}

namespace Gauge.Dom

variable {G : Gauge}

/-- Sum bounds with a summand-specific weight. -/
theorem hsum {w : ℋ (I → ℝ)}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → G.Dom (f i) (w i)) :
    G.Dom (∑ i ∈ s, f i) (∑ i ∈ s, |w i|) := by
  cases isEmpty_or_nonempty I
  · exact zero.congr (Ev.all (Finset.sum_of_isEmpty _).symm)
  obtain ⟨c, hc, hu⟩ := uniform (x := f) (a := w) (p := fun i => i ∈ s) h
  apply hc.apply
  evt [hu]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _), Finset.mul_sum]
  exact norm_sum_le_of_le _ hu.2

/-- Sum bounds with a common weight. -/
theorem hsum_card {w : ℋ ℝ}
    (h : ∀ i : ℋ I, Ev (i ∈ s) → G.Dom (f i) w) :
    G.Dom (∑ i ∈ s, f i) (s.card * w) := by
  apply (hsum (w := fun _ => w) h).mono
  evt []
  rw [Finset.sum_const, nsmul_eq_mul, abs_mul, abs_mul, abs_abs]

end Gauge.Dom

namespace Scale

variable {K : Scale} {a b : ℝ}

theorem Bd.hsum (hs : K.Bd a (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Bd b (f i)) :
    K.Bd (a + b) (∑ i ∈ s, f i) :=
  of_dom_bd (.hsum_card fun i hi => (h i hi).dom) (hs.mul (K.pow_mag b).bd)

theorem Bd.hsum_zero (hs : K.Bd 0 (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Bd b (f i)) :
    K.Bd b (∑ i ∈ s, f i) :=
  (hs.hsum h).mono (zero_add _).le

theorem Negl.hsum (hs : K.Modt (s.card : ℋ ℝ))
    (h : ∀ i : ℋ I, Ev (i ∈ s) → K.Negl (f i)) :
    K.Negl (∑ i ∈ s, f i) := by
  obtain ⟨a, hs⟩ := hs
  intro b
  exact (hs.hsum fun i hi => h i hi (b - a)).mono (add_sub_cancel ..).le

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
