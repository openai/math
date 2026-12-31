module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNullDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Observer launches and crossings

See the manuscript's conventions immediately before Theorem A and in
*Causal reduction*. An "observer" is labeled by its launch position and future unit
timelike vector there. We use global launch coordinates since the initial slice is
parametrized by Euclidean space. These coordinates realize the intended topology and
measure class: see `isEmbedding_launch`, `null_image_launch_iff`.
* Coordinates on launch space, naturality under local isometries
* Typical crossings inferred from avoidance of a null set in phase space
* Persistence and continuity of crossings
* Access from every open set
* Typicality persists when removing exceptional generators, creases etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped Matrix

/-- Spatial position and (contravariant) spatial momentum at launch. -/
abbrev Initial := V 3 × V 3

/-- A typical set of observers: open and of full measure in these coordinates. -/
structure Typical (S : Set Initial) : Prop where
  isOpen : IsOpen S
  full : volume Sᶜ = 0

/-- Unit future vector with the prescribed orthogonal projection `A *ᵥ p` on a
spacelike plane parametrized by `A`. -/
def Cone.unitLift (c : Cone 4) (A : Mat 4 3) (p : V 3) : V 4 :=
  A *ᵥ p + Real.sqrt (1 + bil (SmoothBranching.pull c.g A) p p) • c.normal A

namespace Lor
variable {N : Mfd 4} (g : Lor N)

/-- The observer's initial point and future unit velocity.
Use with `σ` parametrizing a spacelike hypersurface. -/
def launch (σ : V 3 → N) (l : Initial) : Tangent N :=
  ⟨σ l.1, (g.cone (σ l.1)).unitLift (jac (flat 3) N σ l.1) l.2⟩

/-- End of the observer's maximal proper-time interval (when bounded above). -/
def endTime (M : Set N) (σ : V 3 → N) (l : Initial) : ℝ :=
  sSup (g.life M (g.launch σ l))

/-- State at `endTime` in a given extension `P` (when defined). -/
def atEnd (P M : Set N) (σ : V 3 → N) (l : Initial) : Tangent N :=
  g.flow P (g.launch σ l) (g.endTime M σ l)

/-- The observer first exits `M` at proper time `t` through a point of `H`, with regular
geodesic continuation in the extension `P`. -/
structure Cross (P M H : Set N) (σ : V 3 → N) (l : Initial) (t : ℝ) : Prop where
  pos : 0 < t
  lives : g.Lives P (g.launch σ l) t
  before : ∀ s ∈ Ico 0 t, g.pos P (g.launch σ l) s ∈ M
  outside : g.pos P (g.launch σ l) t ∉ M
  atH : g.pos P (g.launch σ l) t ∈ H

def crossings (P M H : Set N) (σ : V 3 → N) : Set Initial :=
  {l | ∃ t, g.Cross P M H σ l t}

/-- Every observer is future incomplete, and a typical set crosses through `H`. -/
structure ObserverExit (P M H : Set N) (σ : V 3 → N) : Prop where
  finite : ∀ l, BddAbove (g.life M (g.launch σ l))
  typical : Typical (g.crossings P M H σ)

/-- Exhaustion property of null infinity: every future-complete future null geodesic
converges to a point on null infinity (here `D \ P`, allowing the last cut). -/
def Exhausts (M P D : Set N) : Prop :=
  ∀ p : Tangent N, p.base ∈ M → g.IsCausal p → p.vec ≠ 0 → g.normSq p = 0 →
    Ici 0 ⊆ g.life M p → ∃ q ∈ D \ P, Tendsto (g.pos M p) atTop (𝓝 q)

structure InitialSlice (σ : V 3 → N) : Prop where
  cd : Cd (flat 3) N 2 σ
  spacelike : ∀ x, (pull (g.mat (σ x)) (jac (flat 3) N σ x)).PosDef

/-- Basic hypotheses for the crossing lemmas. For stability we additionally assume
`g.PastSet P M`. -/
structure ObserverCtx (P M : Set N) (σ : V 3 → N) : Prop where
  slice : g.InitialSlice σ
  regular : g.Regular 2 P
  isOpen : IsOpen M
  initial : range σ ⊆ M
  subset : M ⊆ P

end Lor
open Lor

class ObserverAPI : Prop where
  -- Launches
  launch_unit {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} :
    g.InitialSlice σ → g.Regular 2 M → range σ ⊆ M →
    ∀ l, g.UnitTime (g.launch σ l)

  exists_launch {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {p : Tangent N} :
    g.InitialSlice σ → g.Regular 2 M → range σ ⊆ M → p.base ∈ range σ → g.UnitTime p →
    ∃ l, g.launch σ l = p

  injective_launch {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} :
    g.InitialSlice σ → g.Regular 2 M → range σ ⊆ M → Function.Injective σ →
    Function.Injective (g.launch σ)

  cd_launch {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} :
    g.InitialSlice σ → (hg : g.Regular 2 M) → range σ ⊆ M →
    Cd (flat 3 ×ᵐ flat 3) (N.TM hg.reg₂) 1 (g.launch σ)

  isEmbedding_launch {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} :
    g.InitialSlice σ → g.Regular 2 M → range σ ⊆ M → IsEmbedding σ →
    IsEmbedding (g.launch σ)

  null_image_launch_iff {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {S : Set Initial} :
    g.InitialSlice σ → (hg : g.Regular 2 M) → range σ ⊆ M →
    ((N.TM hg.reg₂).Null 6 (g.launch σ '' S) ↔ volume S = 0)

  map_launch {N N' : Mfd 4} {g : Lor N} {g' : Lor N'} {M : Set N} {M' : Set N'}
      {σ : V 3 → N} {σ' : V 3 → N'} {f : N → N'} {l : Initial} :
    g.InitialSlice σ → g.Regular 2 M → g'.Regular 2 M' →
    g.LocalIso g' 2 M M' f → σ l.1 ∈ M → f ∘ σ =ᶠ[𝓝 l.1] σ' →
    tangentMap N N' f (g.launch σ l) = g'.launch σ' l

  /-- Any dense set of launches sweeps out a dense set in a Cauchy development,
  also with launches followed just forward in time (or backward, respectively) to realize a
  point near `x` to the future (resp. past) of the slice. -/
  see {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
      {D : Set Initial} {x : N} {O : Set N} :
    g.InitialSlice σ → g.Regular 2 M → g.Cauchy M (range σ) →
    Dense D → x ∈ M → O ∈ 𝓝 x →
    ∃ l ∈ D, ∃ t, g.Lives M (g.launch σ l) t ∧ g.pos M (g.launch σ l) t ∈ O ∧
      (x ∈ g.future M (range σ) → 0 ≤ t) ∧ (x ∈ g.past M (range σ) → t ≤ 0)

  /-- Null sets in phase space are missed entirely by almost all observers. -/
  avoids_phase {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {S : Set (Tangent N)} :
    g.InitialSlice σ → (hg : g.Regular 2 M) → range σ ⊆ M → (N.TM hg.reg₂).Null 6 S →
    ∀ᵐ l ∂volume, ∀ t, g.Lives M (g.launch σ l) t → g.flow M (g.launch σ l) t ∉ S

  /-- Null sets in spacetime are missed entirely by almost all observers. -/
  avoids {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {S : Set N} :
    g.InitialSlice σ → g.Regular 2 M → range σ ⊆ M → N.Null 3 S →
    ∀ᵐ l ∂volume, ∀ t, g.Lives M (g.launch σ l) t → g.pos M (g.launch σ l) t ∉ S

  -- Crossings
  lives_iff {N : Mfd 4} {g : Lor N} {P M H : Set N} {σ : V 3 → N} {l : Initial} {t s : ℝ} :
    g.Cross P M H σ l t → g.ObserverCtx P M σ → 0 ≤ s →
    (g.Lives M (g.launch σ l) s ↔ s < t)

  endTime_eq {N : Mfd 4} {g : Lor N} {P M H : Set N} {σ : V 3 → N} {l : Initial} {t : ℝ} :
    g.Cross P M H σ l t → g.ObserverCtx P M σ → g.endTime M σ l = t

  transfer {N : Mfd 4} {g g' : Lor N} {P P' M H : Set N} {σ : V 3 → N} {l : Initial} {t : ℝ} :
    g.Cross P M H σ l t → g.ObserverCtx P M σ →
    g'.Regular 2 P' → M ⊆ P' → EqOn g'.cone g.cone M → g.pos P (g.launch σ l) t ∈ P' →
    g'.Cross P' M H σ l t ∧
    (∀ s ∈ Icc 0 t, g'.flow P' (g'.launch σ l) s = g.flow P (g.launch σ l) s) ∧
    g'.endTime M σ l = t ∧ g'.atEnd P' M σ l = g.atEnd P M σ l

  mono {N : Mfd 4} {g : Lor N} {P P' M H H' : Set N} {σ : V 3 → N} {l : Initial} {t : ℝ} :
    g.Cross P M H σ l t → IsOpen P → g.Regular 2 P' → P ⊆ P' → H ⊆ H' →
    g.Cross P' M H' σ l t

  continuousOn_endTime {N : Mfd 4} {g : Lor N} {P M H : Set N} {σ : V 3 → N} :
    g.ObserverCtx P M σ → g.PastSet P M →
    ContinuousOn (g.endTime M σ) (g.crossings P M H σ)

  continuousOn_atEnd {N : Mfd 4} {g : Lor N} {P M H : Set N} {σ : V 3 → N} :
    g.ObserverCtx P M σ → g.PastSet P M →
    ContinuousOn (g.atEnd P M σ) (g.crossings P M H σ)

  /-- Exit dichotomy implies typical crossings. -/
  observerExit {N : Mfd 4} {g : Lor N} {P M : Set N} {σ : V 3 → N} {S : Set (Tangent N)} :
    (ctx : g.ObserverCtx P M σ) → g.PastSet P M → (N.TM ctx.regular.reg₂).Null 6 S →
    (∀ p : Tangent N, p.base ∈ range σ → g.UnitTime p →
      (∃ x ∈ P, Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 x)) ∨
      (BddAbove (g.life M p) ∧ ∃ t, g.Lives M p t ∧ g.flow M p t ∈ S)) →
    g.ObserverExit P M (P ∩ frontier M) σ

  /-- Any event can signal timelike to the horizon. -/
  access {N : Mfd 4} {g : Lor N} {P M H : Set N} {σ : V 3 → N} {x : N} :
    g.ObserverExit P M H σ → g.ObserverCtx P M σ → g.Cauchy M (range σ) → x ∈ M →
    ∃ y ∈ H, g.Chron P x y

  /-- Typical crossings persist on removing an exceptional set and shrinking
  the extension. -/
  restrict {N : Mfd 4} {g : Lor N} {P P' M H H' : Set N} {σ : V 3 → N} :
    g.ObserverExit P M H σ → g.ObserverCtx P M σ → g.PastSet P M →
    IsOpen P' → M ⊆ P' → P' ⊆ P → H' ⊆ H → H' ⊆ P' →
    (∀ x ∈ H', H' ∈ 𝓝[H] x) → N.Null 3 (H \ H') →
    g.ObserverExit P' M H' σ

namespace Lor.InitialSlice
export ObserverAPI (launch_unit exists_launch injective_launch cd_launch isEmbedding_launch
  null_image_launch_iff map_launch see avoids_phase avoids)
end Lor.InitialSlice

namespace Lor.Cross
export ObserverAPI (lives_iff endTime_eq transfer mono)
end Lor.Cross

namespace Lor.ObserverCtx
export ObserverAPI (continuousOn_endTime continuousOn_atEnd observerExit)
end Lor.ObserverCtx

namespace Lor.ObserverExit
export ObserverAPI (access restrict)
end Lor.ObserverExit

/-! ### Convenience lemmas -/

lemma Typical.ae {S : Set Initial} (h : Typical S) : ∀ᵐ l ∂volume, l ∈ S :=
  ae_iff.mpr h.full

lemma Typical.dense {S : Set Initial} (h : Typical S) : Dense S :=
  Measure.dense_of_ae h.ae

lemma Typical.nonempty {S : Set Initial} (h : Typical S) : S.Nonempty := h.dense.nonempty

lemma Typical.inter {S T : Set Initial} (h : Typical S) (h' : Typical T) : Typical (S ∩ T) :=
  ⟨h.isOpen.inter h'.isOpen, ae_iff.mp (h.ae.and h'.ae)⟩

namespace Lor
variable {N : Mfd 4} {g g' : Lor N} {P M H : Set N} {σ : V 3 → N}
  {l : Initial} {t : ℝ}

lemma launch_base (g : Lor N) (σ : V 3 → N) (l : Initial) : (g.launch σ l).base = σ l.1 := rfl

lemma launch_congr (h : g'.cone (σ l.1) = g.cone (σ l.1)) :
    g'.launch σ l = g.launch σ l := by
  rw [launch, launch, h]

lemma InitialSlice.congr (h : g.InitialSlice σ) (he : EqOn g'.cone g.cone (range σ)) :
    g'.InitialSlice σ := by
  refine ⟨h.cd, fun x => ?_⟩
  rw [mat, he (mem_range_self x)]
  exact h.spacelike x

lemma Cross.mem (hc : g.Cross P M H σ l t) : l ∈ g.crossings P M H σ :=
  ⟨_, hc⟩

lemma Cross.unique {H' : Set N} {t' : ℝ} (hc : g.Cross P M H σ l t)
    (hc' : g.Cross P M H' σ l t') : t = t' :=
  le_antisymm
    (le_of_not_gt fun ht => hc'.outside (hc.before _ ⟨hc'.pos.le, ht⟩))
    (le_of_not_gt fun ht => hc.outside (hc'.before _ ⟨hc.pos.le, ht⟩))

lemma ObserverCtx.range_subset (ctx : g.ObserverCtx P M σ) : range σ ⊆ P :=
  ctx.initial.trans ctx.subset

variable [ObserverAPI]

lemma ObserverCtx.unit (ctx : g.ObserverCtx P M σ) (l : Initial) :
    g.UnitTime (g.launch σ l) :=
  ctx.slice.launch_unit ctx.regular ctx.range_subset l

lemma ObserverCtx.cross_endTime (ctx : g.ObserverCtx P M σ)
    (hl : l ∈ g.crossings P M H σ) : g.Cross P M H σ l (g.endTime M σ l) := by
  obtain ⟨t, hc⟩ := hl
  rwa [hc.endTime_eq ctx]

lemma ObserverCtx.atEnd_mem (ctx : g.ObserverCtx P M σ) (hl : l ∈ g.crossings P M H σ) :
    (g.atEnd P M σ l).base ∈ H :=
  (ctx.cross_endTime hl).atH

lemma Cross.atEnd_eq (hc : g.Cross P M H σ l t) (ctx : g.ObserverCtx P M σ) :
    g.atEnd P M σ l = g.flow P (g.launch σ l) t := by
  rw [atEnd, hc.endTime_eq ctx]

end Lor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
