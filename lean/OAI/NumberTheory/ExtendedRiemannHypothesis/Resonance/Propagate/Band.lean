module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Tactic

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

/-- A closed interval in [B⁻², q], used for normalized horizontal momentum. -/
structure Window (p : Params q) where
  left : ℝ
  right : ℝ
  left_bound : p.eta ≤ left
  right_bound : right ≤ q

namespace Window

variable {p : Params q}

def trims (w : Window p) (h : ℕ) : Set ℝ :=
  Set.Icc (w.left + h * (p.B ^ 8)⁻¹) (w.right - h * (p.B ^ 8)⁻¹)

/-- The band of a node of degree `i` and height `h`. -/
def band (w : Window p) (i h : ℕ) : Set Plane :=
  {P | P 0 / i ∈ w.trims h}

@[simp] lemma trims_zero (w : Window p) : w.trims 0 = Set.Icc w.left w.right := by
  simp [trims]

variable (w : Window p) {h h' i : ℕ} {P : Plane}

lemma trims_antitone : Antitone w.trims := by
  intro h h' hle
  have ht : (h : ℝ) * (p.B ^ 8)⁻¹ ≤ h' * (p.B ^ 8)⁻¹ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by have := p.B_pos; positivity)
  exact Set.Icc_subset_Icc (add_le_add le_rfl ht) (sub_le_sub le_rfl ht)

lemma band_antitone : Antitone (w.band i) :=
  fun _ _ h _ hP => w.trims_antitone h hP

lemma band_bounds (hP : P ∈ w.band i h) :
    w.left ≤ P 0 / i ∧ P 0 / i ≤ w.right := by
  change P 0 / i ∈ Set.Icc _ _
  rw [← trims_zero]
  exact w.trims_antitone (Nat.zero_le h) hP

lemma div_le (hP : P ∈ w.band i h) : P 0 / i ≤ q :=
  (w.band_bounds hP).2.trans w.right_bound

lemma eta_le (hi : 0 < i) (hP : P ∈ w.band i h) : p.eta ≤ P 0 := by
  have a := w.left_bound.trans (w.band_bounds hP).1
  have b : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact le_trans (le_mul_of_one_le_right p.eta_pos.le b) ((le_div_iff₀ (by positivity)).mp a)

lemma backstep {s t : ℝ} (ht : t ∈ w.trims (h + 1))
    (hst : |s - t| ≤ (p.B ^ 8)⁻¹) : s ∈ w.trims h := by
  simp only [trims, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at ht ⊢
  obtain ⟨l, u⟩ := abs_le.mp hst
  constructor <;> linarith

lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  pulse_bound p [hi, hctrl]

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
