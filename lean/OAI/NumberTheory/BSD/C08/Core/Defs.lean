module

public import OAI.NumberTheory.BSD.C08.RotGerm
public import OAI.NumberTheory.BSD.C03.Strong.Visible

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.BSD.Rot

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes}
  {V : PlaceEnv A pr} {G : PhaseGroup} (R : Rot V G)

variable (B : A.Bundle)

/-- Matching on short intervals at every germ. Uniform threshold
relative to frequency; sample errors may vanish separately per germ. -/
def Matches (f : Z G → B.Cut) : Prop :=
  ∀ ε > 0, ∃ d > 0, ∀ (g : R.Germ) (z : Z G), ∀ b > 0, b ≤ d * z.freq →
    ∀ᶠ (s : V.Sample) in g.u, s.d1 B b
      (s.red B b (f z))
      (s.red B b (f (z * g.θ⁻¹ * τ s.n))) ≤ b * ε

/-- A core family. -/
structure CoreFamily (f : Z G → B.Cut) : Prop where
  neutral : B.Neutral
  visible (z) : B.Visible (f z)
  continuous : Continuous f
  cheap (u) : B.Cheap fun n => f (u * τ n)
  aligns : R.Matches B f

/-- A core cut. -/
def Core (X : B.Cut) : Prop := ∃ f, R.CoreFamily B f ∧ f 1 = X

open Classical in
/-- Translation. Use on core cuts. -/
def tr (X : B.Cut) : Z G → B.Cut :=
  if h : R.Core B X then h.choose else fun _ => X

/-- A code. -/
structure Code (X : B.Cut) : Prop where
  good : B.Good X
  core : R.Core B X

@[simp] theorem tr_one (X : B.Cut) : R.tr B X 1 = X := by
  by_cases h : R.Core B X
  · rw [tr, dite_eq_left h]
    exact h.choose_spec.2
  · rw [tr, dite_eq_right h]

variable {R B} {f : Z G → B.Cut} {X : B.Cut}

theorem Core.family (h : R.Core B X) : R.CoreFamily B (R.tr B X) := by
  rw [tr, dite_eq_left h]
  exact h.choose_spec.1

theorem Core.neutral (h : R.Core B X) : B.Neutral := h.family.neutral
theorem Code.neutral (h : R.Code B X) : B.Neutral := h.core.neutral

theorem Core.visible (h : R.Core B X) : B.Visible X := by
  simpa only [tr_one] using h.family.visible 1

theorem Core.continuous (h : R.Core B X) : Continuous (R.tr B X) :=
  h.family.continuous

theorem Core.cheap (h : R.Core B X) (u) : B.Cheap fun n => R.tr B X (u * τ n) :=
  h.family.cheap u

theorem Matches.shift (h : R.Matches B f) (u : Z G) : R.Matches B (fun z => f (u*z)) := by
  intro ε hε
  obtain ⟨d, hd, hd'⟩ := h ε hε
  refine ⟨d * u.freq, mul_pos hd u.freq_pos, fun g z b hb hbz => ?_⟩
  simpa only [mul_assoc] using hd' g (u*z) b hb (by rwa [Z.freq_mul, ← mul_assoc])

theorem CoreFamily.shift (h : R.CoreFamily B f) (u : Z G) :
    R.CoreFamily B (fun z => f (u*z)) where
  neutral := h.neutral
  visible _ := h.visible _
  continuous := h.continuous.comp (continuous_const.mul continuous_id')
  cheap y := by simpa only [mul_assoc] using h.cheap (u*y)
  aligns := h.aligns.shift u

theorem CoreFamily.core (h : R.CoreFamily B f) (z : Z G) : R.Core B (f z) :=
  ⟨_, h.shift z, by simp⟩

theorem Core.tr (h : R.Core B X) (z : Z G) : R.Core B (R.tr B X z) :=
  h.family.core z

end OAI.NumberTheory.BSD.Rot
