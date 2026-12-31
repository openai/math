module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs

/-!
# Workspace

A workspace is an intermediate spacetime for studying causality. It can be
used on a per-solution basis.

Picture in the asymptotically flat case (`Workspace.Good`):
* Ambient four-manifold `N`, physical `g`, larger-region metric `h` (same cones).
* `W` the whole region of the workspace, including a portion of Scri and
  any temporary boundaries. `D` excludes the temporary boundaries;
  `P` is its physical part (open). We have not yet determined any Cauchy horizon.
* `Past` extends through the data surface; then come chambers `I` and `E`;
  then `Upper`, which includes the far region and Scri.
* We use *sharp* cuts (cf. Za5.1), linear in chamber times near the corner,
  so the chambers are particularly simple. Any region between the sharp and
  rounded cut goes with `Upper`. In the creased construction `Upper` also includes
  the entire second slab of Ie2.2.

In a reflecting-wall problem (`Workspace.Frame`) the ideal face may also
extend over the start cut and interact with its future in either direction.
The start cut need not be the actual data surface.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

/-!
## Cuts and crossings

A cut may have a corner like the sharp upper cut in Za5.1 (before rounding):
locally it is the zero set of a minimum of two temporal functions. The
causal crossing rule is global: a path can hit a cut only once (modulo
pauses), and can traverse the sectors only in one direction. Unlike a global
temporal function this requires no synchronization of clocks between pieces.
-/

section
namespace Lor

open Set

variable {M : Mfd 4}

/-- A continuous test such that there is no return across the zero level,
including between distinct points of the level. -/
structure Crossing (g : Lor M) (U : Set M) (f : M → ℝ) : Prop where
  continuousOn : ContinuousOn f U
  eq : ∀ ⦃x y⦄, g.Causal U x y → 0 ≤ f x → f y ≤ 0 → x = y

variable {g : Lor M} {U V S : Set M} {x y : M} {f : M → ℝ}

private theorem causal_pair {p : ℝ → M} (hp : g.CausalOn p (Icc 0 1))
    (hu : MapsTo p (Icc 0 1) U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g.Causal U (p 0) (p t) ∧ g.Causal U (p t) (p 1) := by
  have hL := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have hR := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
  exact ⟨(hp.mono hL).causal ht.1 (hu.mono_left hL),
    (hp.mono hR).causal ht.2 (hu.mono_left hR)⟩

/-- Causal convexity within region U. -/
def CausallyConvex (g : Lor M) (U S : Set M) : Prop :=
  ∀ ⦃x z y⦄, g.Causal U x z → g.Causal U z y → x ∈ S → y ∈ S → z ∈ S

namespace CausallyConvex

theorem mono (hc : g.CausallyConvex U S) (hV : V ⊆ U) : g.CausallyConvex V S :=
  fun _ _ _ h₁ h₂ => hc (h₁.mono hV) (h₂.mono hV)

theorem inter (hc : g.CausallyConvex U S) (hv : g.CausallyConvex U V) :
    g.CausallyConvex U (S ∩ V) :=
  fun _ _ _ h₁ h₂ hx hy => ⟨hc h₁ h₂ hx.1 hy.1, hv h₁ h₂ hx.2 hy.2⟩

theorem causal_inter (hc : g.CausallyConvex U S)
    (hxy : g.Causal U x y) (hx : x ∈ S) (hy : y ∈ S) : g.Causal (U ∩ S) x y := by
  obtain ⟨p, hp, hu, rfl, rfl⟩ := hxy
  refine ⟨p, hp, ?_, rfl, rfl⟩
  intro t ht
  obtain ⟨h₁, h₂⟩ := causal_pair hp hu ht
  exact ⟨hu ht, hc h₁ h₂ hx hy⟩

theorem causal (hc : g.CausallyConvex U S)
    (hxy : g.Causal U x y) (hx : x ∈ S) (hy : y ∈ S) : g.Causal S x y :=
  (hc.causal_inter hxy hx hy).mono inter_subset_right

end CausallyConvex

namespace Crossing

theorem mono (hf : g.Crossing U f) (hV : V ⊆ U) : g.Crossing V f :=
  ⟨hf.continuousOn.mono hV, fun _ _ hxy => hf.eq (hxy.mono hV)⟩

theorem future_pos (hf : g.Crossing U f) (hxy : g.Causal U x y)
    (hx : 0 < f x) : 0 < f y := by
  refine lt_of_not_ge fun hy => ?_
  obtain rfl := hf.eq hxy hx.le hy
  exact hx.not_ge hy

theorem past_nonpos (hf : g.Crossing U f) (hxy : g.Causal U x y)
    (hy : f y ≤ 0) : f x ≤ 0 :=
  le_of_not_gt fun hx => (hf.future_pos hxy hx).not_ge hy

theorem past_neg (hf : g.Crossing U f) (hxy : g.Causal U x y)
    (hy : f y < 0) : f x < 0 := by
  refine lt_of_not_ge fun hx => ?_
  obtain rfl := hf.eq hxy hx hy.le
  exact hy.not_ge hx

theorem future_nonneg (hf : g.Crossing U f) (hxy : g.Causal U x y)
    (hx : 0 ≤ f x) : 0 ≤ f y :=
  le_of_not_gt fun hy => (hf.past_neg hxy hy).not_ge hx

theorem convex_nonneg (hf : g.Crossing U f) :
    g.CausallyConvex U {x | 0 ≤ f x} :=
  fun _ _ _ h₁ _ hx _ => hf.future_nonneg h₁ hx

theorem convex_nonpos (hf : g.Crossing U f) :
    g.CausallyConvex U {x | f x ≤ 0} :=
  fun _ _ _ _ h₂ _ hy => hf.past_nonpos h₂ hy

theorem split (hf : g.Crossing U f) (hxy : g.Causal U x y)
    (hx : f x ≤ 0) (hy : 0 ≤ f y) :
    ∃ z, f z = 0 ∧ g.Causal U x z ∧ g.Causal U z y := by
  obtain ⟨p, hp, hu, rfl, rfl⟩ := hxy
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one
    (hf.continuousOn.comp hp.continuousOn hu) (show (0 : ℝ) ∈ _ from ⟨hx, hy⟩)
  exact ⟨p t, htz, causal_pair hp hu ht⟩

open scoped Topology in
theorem of_local (hc : ContinuousOn f U)
    (hl : ∀ x ∈ U, f x = 0 → ∃ V ∈ 𝓝 x, g.Crossing (U ∩ V) f) :
    g.Crossing U f := by
  refine ⟨hc, fun _ _ hxy =>
    hxy.of_local (fun x y => 0 ≤ f x → f y ≤ 0 → x = y) ?_ ?_⟩
  · intro x y z l r hx hz
    rcases le_total (f y) 0 with hy | hy
    · obtain rfl := l hx hy
      exact r hx hz
    · obtain rfl := r hy hz
      exact l hx hz
  · intro x hx
    rcases lt_trichotomy (f x) 0 with h | h | h
    · refine ⟨_, eventually_nhdsWithin_iff.mp (hc x hx (Iio_mem_nhds h)), ?_⟩
      intro a b c ha _
      exact (not_lt_of_ge ha (c.left_mem.2 c.left_mem.1)).elim
    · obtain ⟨_, hv, hvf⟩ := hl x hx h
      exact ⟨_, hv, fun _ _ c => hvf.eq c⟩
    · refine ⟨_, eventually_nhdsWithin_iff.mp (hc x hx (Ioi_mem_nhds h)), ?_⟩
      intro a b c _ hb
      exact (not_lt_of_ge hb (c.right_mem.2 c.right_mem.1)).elim

end Crossing

end Lor
end

/-! ## Workspace -/

section
namespace World

open Filter Set
open scoped ContDiff Topology

/-- Workspace layout; data only. -/
structure Workspace where
  N : Mfd 4
  g : Lor N
  h : Lor N
  W : Set N
  D : Set N
  P : Set N
  start : N → ℝ
  ring : N → ℝ
  fold : N → ℝ
  σ : V 3 → N
  I : Set N
  E : Set N
  ann : Set (V 4)
  ic : OpenPartialHomeomorph N (V 4)
  ec : OpenPartialHomeomorph N (V 4)

namespace Workspace

noncomputable section

variable (w : Workspace)

def Past : Set w.N := {x ∈ w.W | w.start x ≤ 0}

def Upper : Set w.N := {x ∈ w.W | 0 ≤ w.fold x}

def leg : Set w.N := w.Past ∩ w.Upper

abbrev τ (x : w.N) : ℝ := w.ic x 0
abbrev t (x : w.N) : ℝ := w.ec x 0

/-- Access to the missing tip through chamber I. -/
def Tip (γ : ℝ → w.N) (l : Filter ℝ) : Prop :=
  (∀ᶠ s in l, γ s ∈ w.I) ∧ Tendsto (w.τ ∘ γ) l atTop

/-- Basic properties of an assembled workspace.

`start`, `ring`, `fold` are defining functions for three nested cuts: respectively
the start surface, the cut through the rim, and the sharp fold.
The rim in the chamber charts runs over spatial directions of radius `World.rim`.

Picture near the corner, with rim `τ+t=0`: take `start=τ`, `ring=min τ (τ+t)`,
`fold=min τ t`. Then the past solution has `τ≤0`, the upper solution `τ,t≥0`.
The leg has `τ=0, t≥0`. Both chambers have `τ≥0, t≤0`, distinguished by
`τ+t≤0` on I and `τ+t≥0` on E.

At the upper and lower ends we use two simple sweep properties: causal paths
confined to `Past` or `Upper` have future endpoints there; those in `Upper` ending
in the physical region `P` have past endpoints in `Upper`. This includes boundaries —
in particular we have **not** required past endpoints from points of Scri.
-/
structure Frame : Prop where
  reg : Reg w.N ∞
  regular : w.g.Regular 2 w.P
  good : w.h.GoodOn univ
  same : w.g.SameCones w.h
  closed_W : IsClosed w.W
  connected_P : IsConnected w.P
  PD : w.P ⊆ w.D
  DW : w.D ⊆ w.W
  open_D : ∀ x ∈ w.D, w.D ∈ 𝓝[w.W] x
  -- placement relative to the physical region
  past_D : w.Past ⊆ w.D
  i_subset : w.I ⊆ w.P
  e_phys : w.E ∩ w.D ⊆ w.P
  -- cuts and their order (both strict sides are nested)
  start_cut : w.h.Crossing w.W w.start
  ring_cut : w.h.Crossing w.W w.ring
  fold_cut : w.h.Crossing w.W w.fold
  start_neg : ∀ ⦃x⦄, x ∈ w.W → w.start x < 0 → w.ring x < 0
  ring_neg : ∀ ⦃x⦄, x ∈ w.W → w.ring x < 0 → w.fold x < 0
  ring_pos : ∀ ⦃x⦄, x ∈ w.W → 0 < w.ring x → 0 < w.start x
  fold_pos : ∀ ⦃x⦄, x ∈ w.W → 0 < w.fold x → 0 < w.ring x
  -- partition, allowing a leg common to all three cuts
  range_σ : range w.σ = {x ∈ w.W | w.start x = 0}
  i_union : w.I ∪ w.leg = {x ∈ w.W | 0 ≤ w.start x ∧ w.ring x ≤ 0}
  e_union : w.E ∪ w.leg = {x ∈ w.W | 0 ≤ w.ring x ∧ w.fold x ≤ 0}
  -- boxes and their temporal coordinates
  ibox : IsBox w.I iCoords w.ic
  ebox : IsBox w.E w.ann w.ec
  ann_sub : w.ann ⊆ eCoords
  temporal_τ : w.h.TemporalOn w.τ w.I
  temporal_t : w.h.TemporalOn w.t w.E
  -- face incidences
  start_i : ∀ ⦃x⦄, x ∈ w.I → (w.start x = 0 ↔ w.τ x = 0)
  ring_i : ∀ ⦃x⦄, x ∈ w.I → (w.ring x = 0 ↔ rad (sp (w.ic x)) = rim)
  ring_e : ∀ ⦃x⦄, x ∈ w.E → (w.ring x = 0 ↔ rad (sp (w.ec x)) = rim)
  fold_e : ∀ ⦃x⦄, x ∈ w.E → (w.fold x = 0 ↔ w.t x = 0)
  rim_eq : ∀ ⦃s : ℝ⦄ ⦃z : V 3⦄, 0 ≤ s → rad z = rim →
    tx (-s) z ∈ w.ann ∧ w.ic.symm (tx s z) = w.ec.symm (tx (-s) z)
  -- sweep
  past_noRay : ∀ γ, ¬ w.h.Ray w.Past γ
  upper_noRay : ∀ γ, ¬ w.h.Ray w.Upper γ
  upper_reverse : ∀ γ, w.h.reverse.Ray w.Upper γ → γ 0 ∉ w.P

/-- Version with outgoing ideal face in the upper portion only. -/
structure Good : Prop extends Frame w where
  past_P : w.h.PastSet w.D w.P
  past_subset : w.Past ⊆ w.P

end

end Workspace

end World
end

/-- For the sequence argument after launch. -/
class Worlds where
  w : ℕ → World.Workspace

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
