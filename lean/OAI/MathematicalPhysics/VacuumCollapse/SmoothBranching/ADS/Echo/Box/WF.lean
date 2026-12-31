module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs

/-!
# Wavefront in a patch

In local box coordinates we work throughout the whole `tile`, the price-zero
ball (points of at most subpower size). Define the wavefront of a function
on it by testing its Fourier components against cutoffs. We don't ask
a priori for regularity. We'll use it for functions which lift on the tile.
See ADS qecho (box frequencies).

As we work over K, there are no families of test function bounds to track,
no asymptotic nonvanishing quantifiers, no quotient space of frequencies:
a wavefront frequency simply has a cutoff witness with nonzero result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Closed price-zero ball. -/
def tile (A : Type) [Prices A] : Set A := {x | Price 0 x}

variable [Zoom]

section
variable {A R : Type} [Prices A] [Arcs A] [Reps A R]

/-- Regular and liftable throughout the tile. No size bound imposed. -/
structure Quiet {B S : Type} [Arcs B] [Reps B S] (f : A → B) : Prop where
  lifts : LiftsOn f (tile A)
  hol : Hol f (tile A)

/-- Cutoff criterion: supported in a compact subset of the tile,
liftable, regular at unit scale. No size bound imposed. -/
structure Test (χ : A → KC) : Prop where
  lifts : Lifts χ
  hol : Hol χ (tile A)
  support : ∃ s, CompactZ s ∧ s ⊆ tile A ∧ ∀ x, χ x ≠ 0 → x ∈ s

variable {χ f g : A → KC}

theorem Test.mem_of_ne (hχ : Test χ) {x} (hx : χ x ≠ 0) : x ∈ tile A :=
  let ⟨_, _, hs, h⟩ := hχ.support
  hs (h _ hx)

theorem Test.mul_eq (hχ : Test χ) (e : Set.EqOn f g (tile A)) :
    (fun x => χ x * f x) = fun x => χ x * g x := by
  funext x
  by_cases hx : χ x = 0
  · rw [hx, zero_mul, zero_mul]
  rw [e (hχ.mem_of_ne hx)]

end

variable {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]

/-- Frequencies of `f` seen on the tile.

In particular this doesn't detect values off the tile (`WF.congr`).
Even on pathological inputs we can use `fourierZ` in the definition
(the integral is extended by linearity). -/
def WF (f : A → KC) (ξ : A) : Prop :=
  ∃ χ, Test χ ∧ fourierZ (fun x => χ x * f x) ξ ≠ 0

variable {f g : A → KC} {ξ : A}

theorem WF.congr (h : WF f ξ) (e : Set.EqOn f g (tile A)) : WF g ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  exact ⟨χ, hχ, by rw [← hχ.mul_eq e]; exact h⟩

theorem not_wf_zero : ¬ WF (fun _ => 0) ξ := by
  rintro ⟨χ, _, h⟩
  simp only [mul_zero, fourierZ_zero] at h
  exact h rfl

theorem WF.exists_ne (h : WF f ξ) : ∃ x ∈ tile A, f x ≠ 0 := by
  by_contra! hh
  exact not_wf_zero (h.congr hh)

theorem WF.of_add (h : WF (fun x => f x + g x) ξ) : WF f ξ ∨ WF g ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  simp only [mul_add, fourierZ_add] at h
  by_cases hf : fourierZ (fun x => χ x * f x) ξ = 0
  · rw [hf, zero_add] at h
    exact .inr ⟨χ, hχ, h⟩
  exact .inl ⟨χ, hχ, hf⟩

theorem WF.of_neg (h : WF (fun x => -f x) ξ) : WF f ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  simp only [mul_neg, fourierZ_neg, ne_eq, neg_eq_zero] at h
  exact ⟨χ, hχ, h⟩

theorem WF.of_sub (h : WF (fun x => f x - g x) ξ) : WF f ξ ∨ WF g ξ := by
  simp only [sub_eq_add_neg] at h
  exact h.of_add.imp_right WF.of_neg

theorem WF.of_sum {ι : Type*} {s : Finset ι} {f : ι → A → KC}
    (h : WF (fun x => ∑ i ∈ s, f i x) ξ) : ∃ i ∈ s, WF (f i) ξ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty] at h
    exact (not_wf_zero h).elim
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h
    rcases h.of_add with h | h
    · exact ⟨i, Finset.mem_insert_self _ _, h⟩
    obtain ⟨j, hj, hj'⟩ := ih h
    exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩

theorem wf_modulate_iff (η : A) :
    WF (fun x => KC.phase (pairZ η x) * f x) ξ ↔ WF f (ξ - η) := by
  unfold WF
  have e (χ : A → KC) := fourierZ_modulate (fun x => χ x * f x) η ξ
  simp only [smul_eq_mul, mul_left_comm (KC.phase _)] at e
  simp only [e]

theorem WF.of_const_mul {z : KC} (h : WF (fun x => z * f x) ξ) : WF f ξ := by
  obtain ⟨χ, hχ, h⟩ := h
  have e := fourierZ_smul z (fun x => χ x * f x) ξ
  simp only [smul_eq_mul, mul_left_comm z] at e
  refine ⟨χ, hχ, fun h' => h ?_⟩
  rw [e, h', mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
