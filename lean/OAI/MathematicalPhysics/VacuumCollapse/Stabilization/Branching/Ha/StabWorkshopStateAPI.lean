module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Phase spaces and chamber states

`StateAPI`: completeness and compactness, cutting to a chamber, and
properties of the smoothing (`Drum.low`) used at renewal steps.

Statements are for any fixed finite index set `I`. No completion at
low regularity is needed. Instead one can work always at sufficiently
high regularity, even when measuring in norms of lower order.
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

class StateAPI : Prop where
  phase_separated {I : Type} [Fintype I] {s : ℝ} :
    (Phase.gauge (E := I → ℝ) s).Separated
  phase_complete {I : Type} [Fintype I] {s : ℝ} (hs : 20 ≤ s) :
    (Phase.gauge (E := I → ℝ) s).Complete
  state_complete {I : Type} [Fintype I] {c : Shop} {s t : ℝ} (hc : c.Good) (hs : 20 ≤ s) :
    (c.state (E := I → ℝ) s t).Complete
  state_compact {I : Type} [Fintype I] {c : Shop} {s r t A : ℝ}
      (hc : c.Good) (hs : 20 ≤ s) (hrs : r < s) :
    (c.state (E := I → ℝ) r t).Compact {x | c.state s t x A}
  /-- Relative compactness under a changing inner chamber. -/
  state_limit {I : Type} [Fintype I] {c : Shop} {s t A : ℝ} (hc : c.Good) (hs : 20 ≤ s)
      {c' : Hy Shop} {t' : Hy ℝ} (he : Ev (c'.erase = c.erase))
      (hi : ∀ x ∈ c.inner t, Ev (x ∈ c'.inner t'))
      {x : Hy (Phase (I → ℝ))} (hx : Ev (c'.state s t' x A)) :
    ∃ y : Phase (I → ℝ), c.state s t y A ∧
      ∀ r : ℝ, r < s → x - y ≺₀g[Phase.gauge r] 1
  /-- The projection is bounded for any index (testing on regular data). -/
  cut_bound (I : Type) [Fintype I] (st : Stencil 3) (s : ℝ) :
    ∃ C > 0, ∀ {c : Shop} {x : Phase (I → ℝ)} {A : ℝ},
      c.Good → c.st = st → (Phase.gauge 20).mem x → Phase.gauge s x A →
      Phase.gauge s (c.cutPair x) (C * A)
  cut_mem {I : Type} [Fintype I] {c : Shop} {s : ℝ} {x : Phase (I → ℝ)}
      (hc : c.Good) (hs : 20 ≤ s) (hx : (Phase.gauge s).mem x)
      {t : ℝ} (h₁ : c.Safe t x.1) (h₂ : c.Safe t x.2) :
    (c.state s t).mem (c.cutPair x)
  cut_congr {I : Type} [Fintype I] {c : Shop} {x y : Phase (I → ℝ)}
      (hc : c.Good) (hx : (Phase.gauge 20).mem x) (hy : (Phase.gauge 20).mem y) :
    c.cutPair x = c.cutPair y ↔ EqOn x.1 y.1 c.out ∧ EqOn x.2 y.2 c.out
  low_bound (I : Type) [Fintype I] (st S : Stencil 3) {s r : ℝ} (hs : s ≤ r) :
    ∃ C > 0, ∀ {c : Shop} {D : Drum} {x : Phase (I → ℝ)} {A : ℝ},
      c.Good → c.st = st → D.stencil = S → Phase.gauge s x A →
      Phase.gauge r (D.low c x) (C * ((2 : ℝ) ^ (D.n + D.len)) ^ (r - s) * A)
  low_erase_state {I : Type} [Fintype I] {c : Shop} {s : ℝ} {x : Phase (I → ℝ)}
      (hc : c.Good) (hx : (Phase.gauge s).mem x) (D : Drum) (r t : ℝ) :
    (c.erase.state r t).mem (D.low c x)
  /-- State invariance and smoothing at time zero. -/
  low_state {I : Type} [Fintype I] {c : Shop} {D : Drum} {s : ℝ} {x : Phase (I → ℝ)}
      (hc : c.Good) (hd : D.Good c) (hx : (c.state s 0).mem x) (r : ℝ) :
    (c.state r 0).mem (D.low c x)
  /-- Density using a single smoothing scale at a time. -/
  low_tendsto {I : Type} [Fintype I] {c : Shop} {D : Drum} {s : ℝ} {x : Phase (I → ℝ)}
      (hc : c.Good) (hd : D.Good c) (hs : 20 ≤ s) (hx : (c.state s 0).mem x) :
    (c.state s 0).Tendsto (fun n => ({ D with n := n, len := 1 }).low c x) Filter.atTop x

section

variable {c : Shop} {x : Phase (I → ℝ)} {D : Drum} {s t : ℝ}

theorem Shop.cutPair_of_state (hx : (c.state s t).mem x) : c.cutPair x = x :=
  Prod.ext (Shop.state_mem.mp hx).1.1.1 (Shop.state_mem.mp hx).1.2.1

theorem Drum.low_erase : D.low c.erase (E := I → ℝ) = D.low c := rfl

variable [StateAPI]

theorem Shop.state_sep : (c.state (E := I → ℝ) s t).Separated :=
  fun _ h => StateAPI.phase_separated h.2

theorem Shop.Good.cutPair_mem (hc : c.Good) (hs : 20 ≤ s) (hx : (Phase.gauge s).mem x)
    (t : ℝ) : (c.erase.state s t).mem (c.cutPair x) :=
  StateAPI.cut_mem hc.erase hs hx (fun _ h => h.elim) (fun _ h => h.elim)

theorem Drum.low_mem (hc : c.Good) (hx : (Phase.gauge s).mem x)
    (D : Drum) (r : ℝ) : (Phase.gauge r).mem (D.low c x) := by
  obtain ⟨_, _, hb⟩ := StateAPI.low_bound I c.st D.stencil (le_max_left s r)
  obtain ⟨_, hx⟩ := hx
  exact ⟨_, Phase.gauge_of_le (hb hc rfl rfl hx) (le_max_right _ _)⟩

theorem Drum.Good.high_mem (hd : D.Good c) (hc : c.Good) (hx : (c.state s 0).mem x) :
    (c.state s 0).mem (D.high c x) :=
  Shop.state_valid.sub_mem hx (StateAPI.low_state hc hd hx s)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
