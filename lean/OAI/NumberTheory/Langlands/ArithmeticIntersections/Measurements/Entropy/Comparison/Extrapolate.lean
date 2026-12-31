module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Comparison.Scores

/-!
# Price increment bound using short-seam MGFs

A single measured sample; an arbitrary environment whose cost
is sandwiched to bounded overhead when comparing with the
stripped short seam.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Comparison

open PF Meters Filter
open scoped RealInnerProductSpace ENNReal Topology
open Real (exp log)

variable {g : Show} {s : ℕ}

/-- Erroneous part of the score-increment bound, given a stripping overhead
with quadratic growth. -/
def overhead (g : Show) (s : ℕ) (C K : ℝ) :=
  g.θ s * (2 * C * scale s + K * scale s ^ 2)

lemma overhead_limit (g : Show) (C K : ℝ) :
    Tendsto (fun s => overhead g s C K / scale s) atTop (𝓝 0) := by
  have h := (g.θ_zero.const_mul (2*C)).add (g.θ_scaled.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h
  apply h.congr
  intro s
  rw [overhead]
  have := scale_pos s
  field_simp

variable {N X : Type} [Finite X] {B : Samples N}

def tag (B : Samples N) (g : Show) (s : ℕ) (f : X → ℝ) :=
  B.score (0,-g.h s) (Prod.fst : X × X → X) f


def extraCost (g : Show) (s : ℕ) (C K : ℝ) (f : X → ℝ) :=
  mgf (g.h s) f - mgf (g.h s) (0 : X → ℝ) + 2 * C * scale s + K * scale s ^ 2

namespace Wire

variable {w : Wire B X} {p : Nat.Primes} {i : B.sample p}
variable {M : PF.Market B} {C K : ℝ}

lemma Valid.tipped (hw : w.Valid M g s C) (hp : p ∈ g.E)
    {Z : Probe (B.loc p i).D.data (X × X)}
    (lo : w.stripped (g.h s) 0 p i ≤ Z)
    (hi : Z ≤ (w.stripped (g.h s) 0 p i).shift ((K * scale s ^ 2 : ℝ) : EReal))
    {c : ℝ} (hc : Z.price ≤ c) (f : X → ℝ) :
    (Z * tag B g s f p i).price ≤
      ((c + extraCost g s C K f : ℝ) : EReal) := by
  have hlow : mgf (g.h s) (0 : X → ℝ) - C * scale s ≤ c :=
    EReal.coe_le_coe_iff.mp <|
      (hw.mgf_lower p hp i).trans ((Probe.price_mono lo).trans hc)
  have hhigh : (Z * tag B g s f p i).price ≤
      ((mgf (g.h s) f + C * scale s + K * scale s ^ 2 : ℝ) : EReal) := by
    apply (Probe.price_mono (mul_le_mul_left hi _)).trans
    rw [Probe.shift_mul, Probe.price_shift, EReal.coe_add]
    apply add_le_add_left
    apply le_trans _ (hw.mgf_upper p hp i f)
    apply le_of_eq
    congr 1
    unfold stripped tag Samples.score
    simp only [Pi.mul_apply]
    rw [mul_right_comm, mul_assoc _ _ ((B.loc p i).D.score _ _ f)]
    congr 2
    exact (B.loc p i).D.record_mul_score ..
  apply hhigh.trans
  rw [EReal.coe_le_coe_iff]
  unfold extraCost
  linarith

end Wire

end Comparison

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
