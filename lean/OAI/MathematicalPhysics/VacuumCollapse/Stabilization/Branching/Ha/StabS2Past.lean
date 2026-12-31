module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2API
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Compact ancient histories

Also exported from the stability engine (see the stability contracts
in `Stab.S2.API`, `Stab.S2.Low`). Here, `Post` is the periodic regular
reference setting, `Cold` is the input from the ray transport problem,
and `Upper` describes a high-regularity perturbation.

We have spectral compactness all the way to the top level. Under
perturbations of the one-slab maps, we can also take the shadow of a
bounded ancient trajectory; importantly a zero shadow implies **strong**
smallness. We work at standard indices, but there is a uniformity
condition: perturbations must be available on an internal set of indices
(e.g. on an unlimited interval containing the standard indices of interest).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Machine

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

class PastAPI : Prop where
  clean {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s α : ℝ}
      (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s α) :
    Green.Clean (c.state s 0) (c.state s 0) (l.monoMap c P) (α * P)

  /-- Erased-slab well-posedness estimates. -/
  plan {I : Type} [Fintype I]
      {l : Machine I} {c : Shop} {P r s : ℝ}
      {m : Hy (Machine I)}
      (h : l.Post c P r)
      (hu : Upper l c P r s m (Icc 0 P)) :
    Plan .base m c.erase r 0 P

  /-- Compactness of bounded past histories with infinitesimal defects. -/
  shadow {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s α M : ℝ}
      {F : Hy (ℤ → Machine I)} {W : Hy (Set ℤ)}
      {Z : Set ℤ} {x : Hy (ℤ → Phase (I → ℝ))}
      (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s α)
      (hu : ∀ i : Hy ℤ, Ev (i ∈ W) → Upper l c P r s (F i) (Icc 0 P))
      (hm : Ev (∀ i ∈ W, i + 1 ∈ W → He.Match P (F i).w (F (i + 1)).w))
      (hx : ∀ i ∈ Z, Ev (c.state s 0 (x i) (M * Green.weight (α * P) i)))
      (hd : ∀ i ∈ Z, i + 1 ∈ Z →
        Ev (i ∈ W) ∧ x (i + 1) - (F i).monoMap c P (x i) ≺₀g[Phase.gauge s] 1) :
    ∃ y : ℤ → Phase (I → ℝ),
      (∀ i ∈ Z, c.state s 0 (y i) (M * Green.weight (α * P) i)) ∧
      (∀ i ∈ Z, i + 1 ∈ Z → y (i + 1) = l.monoMap c P (y i)) ∧
      (∀ i ∈ Z, x i - y i ≺₀g[c.state (s - 1) 0] 1) ∧
      (Iic 0 ⊆ Z → (∀ i ≤ 0, y i = 0) → ∀ i ≤ 0, x i ≺₀g[c.state s 0] 1)

theorem PastAPI.estimate [PastAPI] {I : Type} [Fintype I]
    {l : Machine I} {c : Shop} {P r s : ℝ}
    {m : Hy (Machine I)}
    (h : l.Post c P r) (hs : 1 ≤ s) (hr : s ≤ r + 1)
    (hu : Upper l c P r s m (Icc 0 P)) :
    ∃ C : ℝ, Ev (m.Estimate c s 0 P C) := by
  obtain ⟨A, ha, he⟩ := (plan h hu).bid s hs (.of_forall (.inl hr))
  obtain ⟨C, hc⟩ := bound_one_iff.mp (Budget.bound_base.mp ha)
  refine ⟨C, ?_⟩
  filter_upwards [he, hc] with _ he hc
  apply Estimate.of_erase
  exact (he.mono (zero_le_one.trans h.period) ((le_abs_self _).trans hc))

/-- Extend a homogeneous history on `i ≤ 0`. -/
theorem extend_past {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Module.End ℝ E} {y : ℤ → E}
    (h : ∀ i < 0, y (i + 1) = A (y i)) :
    ∃ z : ℤ → E, (∀ i ≤ 0, z i = y i) ∧ Green.defect A z = 0 := by
  let z (i : ℤ) := if i ≤ 0 then y i else (A ^ i.toNat) (y 0)
  have past i (hi : i ≤ 0) : z i = y i := ite_eq_left hi
  have future i (hi : 0 ≤ i) : z i = (A ^ i.toNat) (y 0) := by
    rcases hi.eq_or_lt with rfl | hi
    · simp [z]
    · exact ite_eq_right hi.not_ge
  refine ⟨z, past, Green.homogeneous_iff.mpr fun i => ?_⟩
  rcases lt_or_ge i 0 with hi | hi
  · rw [past _ (by omega), past _ hi.le, h i hi]
  · rw [future _ (by omega), future _ hi,
      show (i + 1).toNat = i.toNat + 1 by omega, pow_succ']
    rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
