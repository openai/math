module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Controls.Tracking
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Trial solutions for a local futures experiment

In preparation for the tidal marker argument, one needs a sufficiently flexible
family of exact solutions, agreeing with the ambient on the pre-side. This file
states the input from the *Cauchy solver* in our normalized periodic cylinder.
Compare the manuscript's local chart experiment (An2–An3; cosmological constant
variant ADm2).

* `TrialAPI` gives trial solutions of the reduced Einstein system, constraints
  already prepared for propagation, with the pre-side **initial data** fixed.
  Actual vacuum and agreement in spacetime are deduced separately by propagation.
* It includes the `Tracking` estimate used for marker transversality. Any smooth
  symmetric field supported in a confined closed set is an admissible test.

### Relation to An2–An3

* We likewise perturb cofactor-momentum data, do a directed correction, then solve
  in wave gauge. We allow perturbation also of the zeroth row, instead of freezing
  lapse and shift, and use **generalized** harmonic gauge (fixed target covector
  from the ambient). This simplifies comparing approximate spacetime solutions,
  including geometric-optics packets whose seam lapse/shift variations need not vanish.
* Exact constraint correction only needs to hold in a collar (here output near the
  plane). We include the triangular dependence property needed in the prescription
  result for records.
* Instead of full differentiability in controls, tracking captures that if an
  approximate spacetime variation has small *changes* in residuals and induces
  the prescribed change in data with small errors, then it approximates the actual
  change of solution. In particular one uses trial variations at the **corrected**
  datum and gets a small correction error even at nonzero controls, the key issue in
  An3 "Oscillatory constraint data". Here that error control comes from (i) constraint
  residual control via Gauss–Codazzi on the approximate spacetime solution and (ii)
  a sharp nonlinear estimate for the directed solver via its fixed-point construction
  (`Constraint` code).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

open PDE PDE.Ein

local notation "Spacetime" => V 4 → Mat 4 4

/-- Control value space: perturbations in cofactor and momentum variables and the
zeroth metric row. -/
abbrev Control := (Mat 3 3 × Mat 3 3) × V 4

/-- Properties required of the solution at any one control. -/
structure Valid (τ Λ : ℝ) (m : Spacetime) (P : (Spacetime) → Prop)
    (σ : V 4 → Settings) (g : Spacetime) : Prop where
  wide : Wide g
  sliced : ∀ x ∈ slab (window τ), Sliced (g x)
  pred : P g
  reduced : ∀ x ∈ box 300 τ, FΛ Λ σ g x = 0
  gauge : ∀ x ∈ box 300 τ, x 0 = 0 → C σ g x = 0 ∧ grad (C σ g) x = 0
  pre : ∀ x ∈ box 300 τ, x 0 = 0 → depth x ≤ 0 → g x = m x ∧ grad g x = grad m x

/-- Nested support strips on the initial slice. For small nonnegative b,
near zero they just say `x 0 ≥ b`. -/
def strip (b : ℝ) : Set (V 3) :=
  {x | ∃ n : ℤ, |x 0 - 1/4 - n| ≤ 1/4 - b}

lemma strip_mono {b b' : ℝ} (h : b ≤ b') : strip b' ⊆ strip b := by
  rintro x ⟨n, hn⟩
  exact ⟨n, hn.trans (sub_le_sub le_rfl h)⟩

/-- Inputs supported at a given level of the initial sheet. -/
def raised (b : ℝ) : Submodule ℝ (V 3 → Control) where
  carrier := {v | EqOn v 0 (strip b)ᶜ}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro a c ha hc
    change EqOn a 0 _ at ha
    change EqOn c 0 _ at hc
    intro x hx
    rw [Pi.add_apply, ha hx, hc hx, Pi.zero_apply, add_zero]
  smul_mem' := by
    intro r a ha x hx
    change EqOn a 0 _ at ha
    rw [Pi.smul_apply, ha hx, Pi.zero_apply, smul_zero]

lemma raised_anti : Antitone raised := by
  intro b b' h a ha
  change EqOn a 0 _ at ha
  exact ha.mono (compl_subset_compl.mpr (strip_mono h))

/-- Experiment data passed on to the marker argument. -/
structure Trial (τ Λ : ℝ) (m : Spacetime) (P : (Spacetime) → Prop) where
  u : Controls Control
  a : u.Tracking (slab (window τ)) (Mat 4 4) (Mat 4 4 × V 4)
  σ : V 4 → Settings
  σ_ok : S (window τ) univ σ
  residual : a.R = fun g x => (FΛ Λ σ g x, C σ g x)
  mom : Valid τ Λ m P σ m
  valid {v} : u.Small v → Valid τ Λ m P σ (a.g v)
  test {K h} : Confined τ K → S (window τ) K h →
    (∀ x ∈ slab (window τ), (h x).IsSymm) → a.Test K h
  base : a.g 0 = m
  agree {v w b} : b ∈ Icc (0 : ℝ) (1/8) → u.Small v → u.Small w →
    v - w ∈ raised b →
    ∀ x ∈ box 300 τ, x 0 = 0 → depth x ≤ b →
      a.g v x = a.g w x ∧ grad (a.g v) x = grad (a.g w) x
  support {b K h} : b ∈ Icc (0 : ℝ) (1/8) →
    K ∩ {p | p 0 = 0} ⊆ copies4 {p ∈ box 50 τ | b < depth p} →
    a.Test K h → a.dD m h ∈ raised b

abbrev TrialSet := ∀ (τ Λ : ℝ) (m : Spacetime) (P : (Spacetime) → Prop), Set (Trial τ Λ m P)

/-- On every sufficiently small window one can arrange a trial experiment of the
specified kind `T`, eventually in any mother sequence, with all solutions enjoying
any given property stable at flat. -/
def Supplies (T : TrialSet) : Prop :=
  ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (m : ℕ → Spacetime) (Λ : ℕ → ℝ)
      {P : (Spacetime) → Prop},
    (∀ n, Mother τ (Λ n) (m n)) → TendsCOn ∞ atTop m mink univ →
    Tendsto Λ atTop (𝓝 0) → NearFlat P →
    ∀ᶠ n in atTop, (T τ (Λ n) (m n) P).Nonempty

class TrialAPI : Prop where
  get : ∃ T, Supplies T

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Zone
