module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FloquetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cx

/-!
# Frame twist equation: API

We give twisted solvability and kernel criteria in terms of the mode
multipliers. At a simple (nonneutral) multiplier, we use a single
metric control as in H4. For multiplier 1, see instead
`FloquetAPI.solve_periodic` (real and with rate knobs).

Complex-valued here means `Cx`; we evaluate on probes `z : ℂ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Set Filter Bichar
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

class TwistAPI : Prop where
  /-- A nonzero twisted kernel requires resonance. -/
  twist_ker {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {c : ℂ} {w : Cx (ℝ → Slot a)} (hw : w ≠ 0)
      (hb : ∀ z, w z P = w (z * c) 0)
      (he : ∀ z t, HasDerivAt (w z) (lin g r t (s t) 0 0 (w z t)) t) :
      ∃ i : Mode a, c = (i.mult r P : ℂ)
  solve_nonresonant {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {c : ℂ} (hn : ∀ i : Mode a, c ≠ (i.mult r P : ℂ))
      {f : Cx (ℝ → Slot a)} (hc : ∀ z, Continuous (f z)) (ht : f.Twist P c) :
      ∃ w : Cx (ℝ → Slot a), w.Twist P c ∧
        ∀ z t, HasDerivAt (w z) (lin g r t (s t) 0 0 (w z t) + f z t) t
  solve_resonant {a : ℕ} {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}
      (h : Aligned P g r s) {c : ℂ} {i : Mode a} (hi : ¬i.neutral)
      (he : c = (i.mult r P : ℂ))
      {f : Cx (ℝ → Slot a)} (hc : ∀ z, Continuous (f z)) (ht : f.Twist P c)
      {k : Met} (hk : Control P g r s i k) :
      ∃ (α : ℂ) (w : Cx (ℝ → Slot a)), w.Twist P c ∧
        ∀ z t, HasDerivAt (w z)
          (lin g r t (s t) ((α • Cx.single k) z) 0 (w z t) + f z t) t

export TwistAPI (twist_ker solve_nonresonant solve_resonant)

lemma Mode.mult_pos {a : ℕ} (i : Mode a) (r : Rates) (P : ℝ) :
    0 < i.mult r P := Real.exp_pos _

lemma Mode.mult_eq_one {a : ℕ} {i : Mode a} {r : Rates} (hr : r.Valid a)
    {P : ℝ} (hp : 0 < P) :
    i.mult r P = 1 ↔ i.neutral := by
  simp [mult, hp.ne', hr.rate_zero_iff]

lemma unit_nonresonant {c : ℂ} (hc : ‖c‖ = 1) (hne : c ≠ 1)
    {a : ℕ} {r : Rates} {P : ℝ} (i : Mode a) :
    c ≠ (i.mult r P : ℂ) := by
  rintro rfl
  rw [Complex.norm_real, Real.norm_of_nonneg (i.mult_pos _ _).le] at hc
  exact hne (by rw [hc, Complex.ofReal_one])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
