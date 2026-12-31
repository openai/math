module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow

/-!
# Propagation of bad sets

In applications B is a relatively closed set of points where a wave fails to have some
local property (e.g. being identically zero, or having certain higher regularity). The
`Descends` condition says we cannot have a local minimum of any temporal function; more
precisely the bad set must come from the past, even locally in any finite set of temporal
directions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- A local time function at x. -/
def ClockAt (g : Mat 4) (f : X 4 → ℝ) (x : X 4) : Prop :=
  CAt 1 f x ∧ IsTime g dtCov (fun i => pd i f x)

/-- Locally an intersection of finitely many curved half-spaces, with defining functions
having strictly temporal differential at x. Includes interior points. -/
def PastFace (g : Mat 4) (D : Set (X 4)) (x : X 4) : Prop :=
  ∃ F : Finset (X 4 → ℝ), (∀ f ∈ F, ClockAt g f x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ D ↔ ∀ f ∈ F, f y ≤ 0

/-- No local minimum for any temporal test on the bad set. -/
def NoTop (g : Mat 4) (B : Set (X 4)) (x : X 4) : Prop :=
  ∀ f : X 4 → ℝ, CAt 1 f x → IsTime g dtCov (fun i => pd i f x) → ¬IsLocalMinOn f B x

/-- There are bad points arbitrarily close on the strict past side
of any finite family of temporal tests. -/
def Descends (g : Mat 4) (B : Set (X 4)) (x : X 4) : Prop :=
  ∀ F : Finset (X 4 → ℝ), (∀ f ∈ F, ClockAt g f x) →
    ∃ᶠ y in 𝓝[B] x, y 0 < x 0 ∧ ∀ f ∈ F, f y < f x

variable {g : Mat 4} {B D : Set (X 4)} {x : X 4}

theorem PastFace.of_mem (h : D ∈ 𝓝 x) : PastFace g D x :=
  ⟨∅, by simp, mem_of_superset h fun _ hy => by simp [hy]⟩

theorem Descends.noTop (h : Descends g B x) : NoTop g B x := by
  intro f hf ht hm
  have := h {f} (by simpa using (show ClockAt g f x from ⟨hf, ht⟩))
  exact this ((show ∀ᶠ y in 𝓝[B] x, f x ≤ f y from hm).mono fun _ hy hlt =>
    hy.not_gt (hlt.2 _ (Finset.mem_singleton_self f)))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
