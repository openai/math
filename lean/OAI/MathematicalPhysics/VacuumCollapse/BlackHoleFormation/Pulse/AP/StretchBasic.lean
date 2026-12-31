module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations

/-!
# Short pulse stretch and spatial zoom

There is a useful non-negative grading of the AP system giving a degeneration
to plane symmetry. Stretching by `r` (roughly, the square root of the pulse width)
replaces advanced time by `(v - v₀) / r²`, angular derivative scale `e` by `r*e`,
and metric by `r⁻²` times the metric. The AP fields transform by non-negative
powers of `r`. This lets us pass through the thin pulse at ordinary scales.

We also collect the closely related scaling symmetry of changing the physical length
unit (both radius and advanced time scale linearly).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

@[expose] public section

/-- New point → old point. -/
def Stretch.time (r v₀ : ℝ) (p : Pt) : Pt :=
  ((v₀ + r ^ 2 * p.v, p.w), p.u)

/-- Weight for a lower coordinate index under stretching. -/
def Stretch.wt : Fin 4 → ℕ := quad 2 1 1 0

def State.stretch (r : ℝ) (s : State) : State :=
  have a : Row := fun i => (r : ℂ) ^ Stretch.wt i * s.a i
  have b : Row := fun i => (r : ℂ) ^ (Stretch.wt i - 1) * s.b i
  have c : Row := fun i => (r : ℂ) ^ (Stretch.wt i + 1) * s.c i
  have t : Row := fun i => (r : ℂ) ^ (Stretch.wt i - 1) * s.t i
  have q : Row := fun i => (r : ℂ) ^ Stretch.wt i * s.q i
  .mk a b c t q (fun j => (r : ℂ) ^ (4 - j.val) * s.psi j)

/-- Change physical length unit by a factor `r`: new point → old point. -/
def Pt.zoom (r : ℝ) (p : Pt) : Pt :=
  ((r * p.v, r⁻¹ * p.w), p.u)

/-- Weight for a lower coordinate index under zoom. -/
def Zoom.wt : Fin 4 → ℤ := quad 1 0 0 (-1)

def State.zoom (r : ℝ) (s : State) : State :=
  have a : Row := fun i => (r : ℂ) ^ Zoom.wt i * s.a i
  have b : Row := fun i => (r : ℂ) ^ Zoom.wt i * s.b i
  have c : Row := fun i => (r : ℂ) ^ Zoom.wt i * s.c i
  have t : Row := fun i => (r : ℂ) ^ (Zoom.wt i - 1) * s.t i
  have q : Row := fun i => (r : ℂ) ^ (Zoom.wt i - 1) * s.q i
  .mk a b c t q (fun j => (r : ℂ) ^ (1 - (j.val : ℤ)) * s.psi j)

end

public section
namespace State
variable (r : ℝ) (s : State) (i : Fin 4)

lemma stretch_a :
    (s.stretch r).a i = (r : ℂ) ^ Stretch.wt i * s.a i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma stretch_b :
    (s.stretch r).b i = (r : ℂ) ^ (Stretch.wt i - 1) * s.b i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma stretch_c :
    (s.stretch r).c i = (r : ℂ) ^ (Stretch.wt i + 1) * s.c i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma stretch_t :
    (s.stretch r).t i = (r : ℂ) ^ (Stretch.wt i - 1) * s.t i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma stretch_q :
    (s.stretch r).q i = (r : ℂ) ^ Stretch.wt i * s.q i := by
  fin_cases i
  · change Complex.ofReal ((r : ℂ) ^ 2 * Complex.ofReal _).re = (r : ℂ) ^ 2 * Complex.ofReal _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rfl
  · change conj ((r : ℂ) ^ 1 * _) = (r : ℂ) ^ 1 * conj _
    rw [map_mul, map_pow, Complex.conj_ofReal]
    rfl
  · exact (mul_zero _).symm

lemma stretch_ψ (j : ℕ) :
    (s.stretch r).ψ j = (r : ℂ) ^ (4 - j) * s.ψ j := by
  unfold ψ
  split
  · rfl
  · rw [mul_zero]

lemma zoom_a :
    (s.zoom r).a i = (r : ℂ) ^ Zoom.wt i * s.a i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma zoom_b :
    (s.zoom r).b i = (r : ℂ) ^ Zoom.wt i * s.b i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma zoom_c :
    (s.zoom r).c i = (r : ℂ) ^ Zoom.wt i * s.c i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma zoom_t :
    (s.zoom r).t i = (r : ℂ) ^ (Zoom.wt i - 1) * s.t i := by
  fin_cases i <;> [rfl; rfl; rfl; exact (mul_zero _).symm]

lemma zoom_q :
    (s.zoom r).q i = (r : ℂ) ^ (Zoom.wt i - 1) * s.q i := by
  fin_cases i
  · change Complex.ofReal ((r : ℂ) ^ (0 : ℤ) * Complex.ofReal _).re =
      (r : ℂ) ^ (0 : ℤ) * Complex.ofReal _
    rw [zpow_zero, one_mul, Complex.ofReal_re]
  · rfl
  · change conj ((r : ℂ) ^ (-1 : ℤ) * _) = (r : ℂ) ^ (-1 : ℤ) * conj _
    rw [map_mul, map_zpow₀, Complex.conj_ofReal]
    rfl
  · exact (mul_zero _).symm

lemma zoom_ψ (j : ℕ) :
    (s.zoom r).ψ j = (r : ℂ) ^ (1 - (j : ℤ)) * s.ψ j := by
  unfold ψ
  split
  · rfl
  · rw [mul_zero]

end State
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
