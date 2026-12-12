module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Packed
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

/-- Number of Newton rounds used to construct the formula. -/
private def rounds : ℕ := p.B ^ 2

private theorem covers : 2 * p.k < 2 ^ rounds p := by
  scl unfold [Params.k, rounds] only [p.bounds]

private def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩

private theorem base_bound : (p.base : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 8) := by
  unfold Setup.base
  simp only [Nat.cast_max]
  apply max_le
  · apply max_le
    · scl only [p.lower]
    · scl only [p.lower, p.cells]
  · scl unfold [Params.k] only [p.bounds]

private theorem capacity :
    ((p.base ^ (7 * rounds p + 13) : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 16) := by
  scl unfold [rounds] only [p.lower, p.base_ge, base_bound p]

private theorem leaves_bound :
    ((p.base ^ (7 * rounds p + 13) * (total p).deg : ℕ) : ℝ) ≤ Real.exp ((p.B : ℝ) ^ 30) := by
  change ((p.base ^ (7 * rounds p + 13) * (2 * p.k) : ℕ) : ℝ) ≤ _
  scl unfold [Params.k] only [p.bounds, p.base_ge, capacity p]

private theorem mass_bound :
    (((p.base ^ (7 * rounds p + 13)) ^ (total p).deg : ℕ) : ℝ) ≤
      Real.exp (p.m * (p.B : ℝ) ^ 30) := by
  change ((((p.base ^ (7 * rounds p + 13)) ^ (2 * p.k)) : ℕ) : ℝ) ≤ _
  scl unfold [Params.k] only [p.bounds, p.base_ge, capacity p]

private theorem tail (extra : Bool) :
    Rep (p := p) 1 ⟨1, 0, 0, False⟩ (fun τ => if extra then τ.T .bit else 1) := by
  cases extra
  · exact Rep.one.weaken (by simp) (by simp) rfl id
  · exact Rep.letter .bit

private theorem rep_term (e : Term p.B) (h : Term.Bounds p.m p.k e) :
    Rep (7 * rounds p + 11) (total p) (fun τ => e.eval p.t p.a p.b τ.T) := by
  obtain ⟨deg, scaled, cost⟩ := h
  let bits := Multiset.replicate e.high (Letter.bit (B := p.B))
  have hbits : charge bits = ⟨e.high, 0, 0, False⟩ := by
    ext <;> simp [bits, charge]
  have ins := Packed.insert (covers p) e.pad e.slots (by omega)
  have high := (Packed.factors (covers p) p.b).1 bits (by simp [bits]; omega)
  rw [hbits, zero_add] at high
  have core := ins.mul (high.mono (by omega))
  refine (core.mul ((tail p e.extra).mono (by omega))).weaken ?_ ?_ ?_ ?_
  · simp [total]; omega
  · simpa [charge, total, Params.d] using cost
  · simpa [charge, total, Params.d, add_comm] using scaled
  · simp

private theorem solve
    (ht : HasTemplate.{0, 0} p.t p.B p.a p.b p.m p.k) :
    ∃ f, IsCorrection p.toParams p.t f := by
  obtain ⟨s, c, hcard, hb, hc, hcand⟩ := ht
  have hd : 0 < (total p).deg := by
    change 0 < 2 * p.k
    scl unfold [Params.k] only [p.lower]
  have hr : Rep (p := p) (7 * rounds p + 13) (total p)
      (∑ e ∈ s, c e • (fun τ => e.eval p.t p.a p.b τ.T)) := by
    apply Rep.sum hd (hcard.trans (le_max_right ..))
    intro e he
    apply (rep_term p e (hb _ he)).zsmul
    apply (hc e).trans
    change 2 ^ (12 * p.k) ≤ p.base ^ (2 * p.k)
    rw [show 12 * p.k = 6 * (2 * p.k) from by omega, pow_mul]
    exact Nat.pow_le_pow_left (le_trans (by decide) p.base_ge) _
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, {
    deg := hf.deg
    cost := hf.cost
    homogeneous := hf.homogeneous
    leaves := (Nat.cast_le.mpr hf.leaves).trans (leaves_bound p)
    mass := (Nat.cast_le.mpr hf.mass).trans (mass_bound p)
    forces := hf.forces trivial
    criterion := ?_
  }⟩
  intro R _ T
  have he := hf.eq { R, T }
  simp only [Finset.sum_apply, Pi.smul_apply] at he
  rw [he]
  exact hcand T

/-- Formula theorem from the template theorem. -/
public theorem of_template
    (template : ∀ {C : Type} [Fintype C] [DecidableEq C] {t : C → ℝ} {a b : ℝ}
      {B m k : ℕ},
      0 < m → 0 < B → k = 4 * m * B → 0 < a → a ≤ b →
      (∀ i j, t i - t j < 2 * (m : ℝ) * B * b) →
      HasTemplate.{0, 0} t B a b m k) :
    FormulaThm := by
  intro p C _ _ t cells span
  apply solve { p with C, t, cells, span }
  change HasTemplate t p.B p.a p.b p.m p.k
  apply template
  · scl only [p.lower]
  · scl only [p.lower]
  · rfl
  · scl unfold [Params.a, Params.k] only [p.lower]
  · scl unfold [Params.a, Params.b, Params.k] only [p.lower]
  · intro i j
    refine (span _ _).trans_lt ?_
    scl unfold [Params.b, Params.k] only [p.lower]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
