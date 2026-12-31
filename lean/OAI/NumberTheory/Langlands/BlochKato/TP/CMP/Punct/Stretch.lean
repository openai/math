module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Radial

/-!
# Relifting data

Common support after scaling both coordinates of a pair. Other edges
disjoint from the pair are also identified; overlapping edges change.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section

variable {ι : Type} {α ζ : ι}

/-- Scale both coordinates. -/
def stretch (α ζ : ι) (m : ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  by classical exact if i = α ∨ i = ζ then m * p i else p i

theorem stretch_here {i} (h : i = α ∨ i = ζ) (m p) :
    stretch α ζ m p i = m * p i := by simp [stretch,h]

theorem stretch_away {i} (h : i ≠ α ∧ i ≠ ζ) (m p) :
    stretch α ζ m p i = p i := by simp [stretch,h]

theorem cont_stretch (α ζ : ι) (m) : Continuous (stretch α ζ m) := by
  refine continuous_pi (fun i => ?_)
  by_cases h : i = α ∨ i = ζ
  · simp only [stretch_here h]
    exact continuous_const.mul (continuous_apply i)
  · simp only [stretch_away (not_or.mp h)]
    exact continuous_apply i

theorem total_stretch [Fintype ι] (h : α ≠ ζ) (m p) :
    total (stretch α ζ m p) = m * total p - (m-1) * rest α ζ p := by
  have hr : rest α ζ (stretch α ζ m p) = rest α ζ p := by
    simp only [rest, subtotal_apply]
    exact Finset.sum_congr rfl fun i hi => stretch_away
      ⟨(mem_aside.mp hi).1, (mem_aside.mp hi).2.1⟩ m p
  rw [total_pair h, total_pair h p, hr, stretch_here (.inl rfl), stretch_here (.inr rfl)]
  ring

end

/-- Relifted radial system. -/
structure Stretch {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι) (α ζ : ι) (m : ℝ) where
  sys : Radial E X ι
  large : 1 ≤ m
  cut (s) : sys.cut s = D.cut (stretch α ζ m ⁻¹' s)
  here (r) : sys.K α ζ (m*r) = D.K α ζ r
  away {i j} (hi : i ≠ α ∧ i ≠ ζ) (hj : j ≠ α ∧ j ≠ ζ) (r) : sys.K i j r = D.K i j r

namespace Stretch

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] {D : Radial E X ι} {α ζ : ι} {m : ℝ}
  (T : Stretch D α ζ m) {i : ι} {x : X}

theorem pos (T : Stretch D α ζ m) : 0 < m := zero_lt_one.trans_le T.large

theorem on (x s) : T.sys.On x s ↔ D.On x (stretch α ζ m ⁻¹' s) := by
  unfold Screen.On; rw [T.cut]

theorem gate_away (hi : i ≠ α ∧ i ≠ ζ) {a w} :
    T.sys.On x (gate i a w) ↔ D.On x (gate i a w) := by
  rw [T.on]
  apply iff_of_eq; congr 1
  ext
  simp [gate,window,strip, stretch_away hi]

theorem gate_here (hi : i = α ∨ i = ζ) {a w} :
    T.sys.On x (gate i (m*a) (m*w)) ↔ D.On x (gate i a w) := by
  rw [T.on]
  apply iff_of_eq; congr 1
  ext
  simp [gate,window,strip, stretch_here hi, ← mul_add,
    mul_le_mul_iff_right₀ T.pos, mul_lt_mul_iff_right₀ T.pos]

end Stretch

/-- Step sizes for the rigidity argument. -/
structure Step {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι) (n : ℕ) : Prop where
  many : 6 ≤ Fintype.card ι
  odd : Odd n
  inj : Function.Injective (fun x : X => n • x)
  stretch {α ζ} (h : α ≠ ζ) : Nonempty (Stretch D α ζ (n : ℝ))

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)

/-- Arbitrarily large steps. -/
def Broad : Prop := ∀ u : ℝ, ∃ n : ℕ, u ≤ n ∧ Step D n

end Radial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
