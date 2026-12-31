module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopGlueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

open scoped Names

open_stabilization_methods

/-!
# Stability engine

Contract for the chamber stability theory in the regular regime (S2), as
used e.g. in Ha. Spectral properties at fixed low levels, and robust
stability (including high levels up through the level of well-posedness).
The latter is stability under high-norm perturbation, but can handle
non-stationary perturbations, and allow motion of the inner chamber or
even just require an inner support condition on the solution being
estimated.

* `Machine.Post`: periodic reference setting.
* `Machine.Zero`: Green past subspace is zero, i.e., there are no ancient
  homogeneous solutions at a certain rate.
* `Machine.Cold`: input from the ray transport problem.
* `Machine.Upper`: high-norm perturbation conditions.
* `Shop.Halo`: support condition, only at grid points.
* `StabilityAPI`.

For results about using the resulting decay bounds, see also `GridAPI`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

abbrev Shop.active (c : Shop) := He.inflate (closure c.out \ c.inner 0)

/-- Only the inner region may vary, still covering the standard
interior on the period grid. -/
structure Shop.Halo (c : Shop) (P : ℝ) (c' : Hy Shop) : Prop where
  fixed : Ev (c'.erase = c.erase)
  inner : ∀ x ∈ c.inner 0, ∀ y : Hy (V 3), ‖y - x‖ ≺ 1 →
    ∀ i : Hy ℤ, Ev (y ∈ c'.inner (i * P))

structure Delay.Closer (d : Delay I) (d' : Hy (Delay I)) (r : ℝ) (T : Hy (Set ℝ)) :
    Prop where
  layout : Ev (d'.count = d.count ∧ (d.count ≠ 0 → d'.span = d.span))
  sensor : ∀ i < d.count, d'.sensor i - d.sensor i ≺₀g[WS 0 0 T] 1
  sender : ∀ i < d.count, d'.sender i - d.sender i ≺₀g[WS r 0 T] 1

namespace Machine

def Bare (l : Machine I) : Prop := l.choice = .actual ∧ l.k = 0

structure Post (l : Machine I) (c : Shop) (P r : ℝ) : Prop where
  period : 1 ≤ P
  bare : l.Bare
  periodic : l.Periodic P
  periodic_shop : c.Periodic P
  ready : l.Ready c r univ
  regular : He.Regular P l.w

abbrev Cold [DecidableEq I] (l : Machine I) (c : Shop) (P s α : ℝ) : Prop :=
  He.Cold P l.w s c.active α

abbrev Zero (l : Machine I) (c : Shop) (P s α : ℝ) : Prop :=
  Green.Past (c.state s 0) (l.monoMap c P) (α * P) = ⊥

structure Change (l : Machine I) (l' : Hy (Machine I)) (r : ℝ) (T : Hy (Set ℝ)) :
    Prop where
  bare : Ev l'.Bare
  delay : l.delay.Closer l'.delay r T
  lc : l'.lc - l.lc ≺₀g[WS r 0 T] 1

/-- High-norm perturbation. Reference hypotheses separate. -/
structure Upper (l : Machine I) (c : Shop) (P r s : ℝ)
    (l' : Hy (Machine I)) (T : Hy (Set ℝ)) : Prop where
  change : Change l l' (s - 1) T
  regular : ∃ C : ℝ, Ev (l'.Regular c.erase r T C)
  medium : ∀ i : Hy ℤ, Ev (Icc (i * P) ((i + 1) * P) ⊆ T) →
    He.Medium .base P l.w (l'.advance (i * P)).w

/-- All-time a priori estimate, stated separately to allow restricting
inner support on the solution without requiring the operator to preserve it. -/
def Grasp (l : Machine I) (c : Shop) (s C : ℝ) : Prop :=
  ∀ ⦃f u⦄, l.Sol c s univ f u →
    ∀ ⦃A⦄, c.erase.force s univ f A → Wave s univ u (C * A)

/-- Spectral conclusions at the reference machine. The projection has
a bound even from a low norm, and there is decay on the stable part
also when measured low. Rates α, β per unit time. -/
structure Spectrum (l : Machine I) (c : Shop) (P α : ℝ) : Prop where
  clean : Green.Clean (c.state 32 0) (c.state 32 0) (l.monoMap c P) (α * P)
  projection : ∀ {β : ℝ}, α < β → Green.Gap (c.state 32 0) (l.monoMap c P) (β * P) →
    ∃ C, ∀ ⦃x : Phase (I → ℝ)⦄ ⦃A⦄, (c.state 32 0).mem x → Phase.gauge 1 x A →
      c.state 32 0 (Green.proj (c.state 32 0) (l.monoMap c P) (β * P) x) (C * A)
  stable : ∀ {β : ℝ}, α < β → Green.Gap (c.state 32 0) (l.monoMap c P) (β * P) →
    ∃ C, ∀ (n : ℕ) ⦃x : Phase (I → ℝ)⦄ ⦃A⦄,
      x ∈ Green.Stable (c.state 32 0) (l.monoMap c P) (β * P) → Phase.gauge 1 x A →
      Phase.gauge 1 ((l.monoMap c P ^ n) x) (C * Real.exp (β * (n * P)) * A)

end Machine

open Machine in
class StabilityAPI : Prop where
  /-- Relate the spectral and PDE formulations of vanishing of ancient
  solutions. No bare or cold assumption. -/
  zero_iff {I : Type} [Fintype I] {l : Machine I} {c : Shop} {P s α : ℝ}
      (h : l.Stationary c P) (hw : l.Can c s univ) (hs : 20 ≤ s) :
    l.Zero c P s α ↔ l.NoTrail c s α

  /-- Finite-dimensional slow space and low bounds at a stationary machine. -/
  spectrum {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P α : ℝ}
      (h : l.Post c P threshold) (hst : ∃ st, c.Accepts st)
      (h₁ : l.Cold c P 1 α) (h₂ : l.Cold c P 32 α) (h₃ : l.Cold c P 40 α) :
    l.Spectrum c P α

  /-- Stability under perturbation if cold and there is no ancient solution. -/
  high {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s α : ℝ}
      (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s α) (hz : l.Zero c P s α)
      {l' : Hy (Machine I)} {c' : Hy Shop} {T : Hy (Set ℝ)}
      (hu : Upper l c P r s l' T) (hh : c.Halo P c')
      (hw : Ev (l'.Ready c' r T)) :
    Brisk l' c' P s T α

  grasp {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s α : ℝ}
      (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s α) (hz : l.Zero c P s α) (hα : α ≤ 0)
      {l' : Hy (Machine I)} {c' : Hy Shop}
      (hu : Upper l c P r s l' univ) (hh : c.Halo P c') :
    ∃ C : ℝ, Ev (l'.Grasp c' s C)

  /-- A converse persistence criterion at rates in a gap of the reference:
  if the perturbed machines do have power bounds (with arbitrary constant),
  then there can be no ancient solutions at the reference rate. -/
  converse {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P r s α : ℝ}
      (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
      (hc : l.Cold c P s α) (hg : Green.Gap (c.state s 0) (l.monoMap c P) (α * P))
      {l' : Hy (Machine I)} (hu : Upper l c P r s l' univ)
      (hw : Ev (l'.Ready c r univ)) (hp : Ev (∃ C, l'.Power c P s univ α C)) :
    l.Zero c P s α

  /-- Cold restoration lemma for a pure paradifferential reference. -/
  upgrade_para {I : Type} [Fintype I] [DecidableEq I]
      {l : Machine I} {c : Shop} {P s t : ℝ}
      (h : l.Stationary c P) (hP : 1 ≤ P)
      (hp : l.Para) (hk : l.k = 0) (hr : He.Regular P l.w)
      (hs : 20 ≤ s) (hst : s ≤ t)
      (h₁ : l.Cold c P s 0) (h₂ : l.Cold c P t 0)
      {u f} (hu : l.Sol c s univ f u) (hf : (c.force t univ).mem f) :
    l.Sol c t univ f u

theorem Shop.Good.halo {c : Shop} {P : ℝ} (h : c.Good) (hp : c.Periodic P) : c.Halo P c where
  fixed := .of_forall rfl
  inner x hx y hy i := by
    obtain ⟨_, hs⟩ := h.inner 0
    obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hs.torOpen.isOpen x hx
    filter_upwards [hy.lt_mul he] with _ hy
    have eq := (hp.int_mul i) (0 : ℝ)
    rw [zero_add] at eq
    rw [eq]
    exact hb (Metric.mem_ball.mpr (by rw [dist_eq_norm]; simpa using hy))

theorem Delay.closer_self (d : Delay I) (r : ℝ) (T : Hy (Set ℝ)) : Closer d d r T where
  layout := .of_forall ⟨rfl, fun _ => rfl⟩
  sensor _ _ := by simp only [sub_self]; exact EvValid.zero (Ev.of_forall WS_valid)
  sender _ _ := by simp only [sub_self]; exact EvValid.zero (Ev.of_forall WS_valid)

namespace Machine

variable {l : Machine I} {c : Shop} {P r s α : ℝ}

theorem Bare.change_self (h : l.Bare) (r : ℝ) (T : Hy (Set ℝ)) :
    Change l l r T :=
  ⟨.of_forall h, Delay.closer_self ..,
    by simp only [sub_self]; exact EvValid.zero (Ev.of_forall WS_valid)⟩

theorem Post.stationary (h : l.Post c P r) : l.Stationary c P :=
  ⟨lt_of_lt_of_le zero_lt_one h.period, h.periodic, h.periodic_shop, h.ready.can20.ready⟩

theorem Post.zero_iff [StabilityAPI] (h : l.Post c P r) (hs : 20 ≤ s) (hr : s ≤ r + 1) :
    l.Zero c P s α ↔ l.NoTrail c s α :=
  StabilityAPI.zero_iff h.stationary (h.ready.can (.inl hr)) hs

theorem Post.basic (h : l.Post c P r) : l.Post c P threshold :=
  { h with ready := h.stationary.basic }

theorem Post.upper_self [He.RenewalAPI] (h : l.Post c P r)
    (s : ℝ) (T : Hy (Set ℝ)) :
    Upper l c P r s l T where
  change := h.bare.change_self ..
  regular :=
    h.ready.erase.imp fun _ hr => Ev.of_forall (hr.mono (subset_univ _))
  medium i _ := by
    have he : (fun [UIdx] => (l.advance (i * P)).w) = fun [UIdx] => l.w := by
      funext _
      rw [(h.periodic.int_mul _).advance]
    rw [he]
    exact He.RenewalAPI.stationary h.regular _

variable [DecidableEq I] [StabilityAPI]

theorem Post.grid [He.RenewalAPI] (h : l.Post c P r)
    (hs : 22 ≤ s) (hr : s ≤ r + 1) (hc : l.Cold c P s α) (hz : l.Zero c P s α) :
    ∃ β < α, ∃ C, l.Grid c P s univ β C := by
  obtain ⟨β, hβ, C, hg⟩ := StabilityAPI.high h hs hr hc hz (h.upper_self s univ)
    (h.ready.shop.halo h.periodic_shop) (Ev.of_forall h.ready)
  exact ⟨β, hβ, C, hg.exists.choose_spec⟩

theorem Upper.wave {l' : Hy (Machine I)} {c' : Hy Shop}
    (hu : Upper l c P r s l' univ)
    (h : l.Post c P r) (hs : 22 ≤ s) (hr : s ≤ r + 1)
    (hc : l.Cold c P s α) (hz : l.Zero c P s α) (hα : α ≤ 0) (hh : c.Halo P c')
    {f u : Hy (Ground (I → ℝ))} {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    {d : Hy ℝ} (hw : Ev (l'.Sol c' s univ f u))
    (hf : GBound R (c'.erase.force s univ) f d) :
    GBound R (Wave s univ) u d := by
  obtain ⟨C, hc⟩ := StabilityAPI.grasp h hs hr hc hz hα hu hh
  obtain ⟨A, hf, hd⟩ := hf
  refine ⟨C * A, ?_, ?_⟩
  · filter_upwards [hc, hw, hf] with _ hc hw hf using hc hw hf
  · simpa only [one_mul] using GRel.mul_right (b.of_bound (.const C)) hd

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
