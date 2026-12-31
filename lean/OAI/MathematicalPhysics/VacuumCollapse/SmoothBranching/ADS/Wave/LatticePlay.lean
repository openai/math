module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom

/-!
# Slow variation on the lattice

Reflecting proof; cf. `ADS`, the slow structure used in `imech`.
We test slowness directly by arcs interpolating the array in a slow
variable (on windows, not globally). This allows internal-looking
manipulations like moving the samples through a fraction of a gap,
without giving up exact lattice identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom] {E : Type}

/-- On the integer window of radius d^(-p) (strict by a power),
`f` is sampled from `g` by the slow clock n ↦ d^p n. -/
def PlaySamples (p : ℝ) (f g : K → E) : Prop :=
  ∀ n : K, IntK n → High (-p) n → g (mon p * n) = f n

variable [Arcs E]

def Plays (p : ℝ) (f : K → E) : Prop :=
  ∃ g : K → E, Arc g ∧ PlaySamples p f g

variable {p : ℝ} {f : K → E}

open Classical in
def playArc (p : ℝ) (f : K → E) : K → E :=
  if h : Plays p f then h.choose else f

theorem Plays.arc (h : Plays p f) : Arc (playArc p f) := by
  rw [playArc, dite_eq_left h]
  exact h.choose_spec.1

theorem Plays.samples (h : Plays p f) : PlaySamples p f (playArc p f) := by
  rw [playArc, dite_eq_left h]
  exact h.choose_spec.2

end

variable [Request] [Design] [Block] [Loom]

open Classical in
def Site.pick (n : K) : Site :=
  if h : IntK n ∧ 0 ≤ n ∧ n ≤ Loom.N then ⟨n, h.1, h.2.1, h.2.2⟩ else 0

def Site.offset (i : Site) (n : K) : Site := Site.pick ((i : K) + n)

theorem Site.pick_val (i : Site) : pick (i : K) = i := by
  rw [pick, dite_eq_left ⟨i.int, i.nonneg, i.le_N⟩]

@[simp] theorem Site.offset_zero (i : Site) : i.offset 0 = i := by
  rw [offset, add_zero, pick_val]

/-- Slow variation around site `i`. Used where the window is internal
to the string. -/
abbrev PlaysAt {E : Type} [Arcs E] (p : ℝ) (i : Site) (f : Site → E) : Prop :=
  Plays p (fun n => f (i.offset n))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
