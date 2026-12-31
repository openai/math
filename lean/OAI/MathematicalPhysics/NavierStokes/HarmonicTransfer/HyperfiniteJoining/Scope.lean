module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.Thicken

/-!
# Exterior budgets and scopes

Widths are in sharp norm. `sight` is the time width used for exterior
fields on the packing portion of a slot, including winding.
`budget` is a much coarser space/time/parameter jet cost for internal
fields, further enlarged to `deep` in very deep stages of winding.
The collars and final common parameter domain use the global `Slot.tiny`.
The parameter in question is the stress strength multiplying a given
time schedule.

`Exterior` and `Glow` are for sharp exterior estimates (mixed space-time
jets; and analytic dependence in trial inputs). They are used in estimating
harmonic readouts for matching, and in sealing.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric
open scoped Matrix

variable [Scale]

abbrev sight : ℝ := Real.exp (-0.23)

/-- Mixed exterior bound, with full radial width. -/
structure Exterior (I : Set 𝓡) (A : ℝ) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn (Function.uncurry v) (I ×ˢ {x | 1 < ‖x‖})
  jet : ∀ t ∈ I, ∀ x, 1 < ‖x‖ →
    JetBound (closedBall 0 sight ×ˢ closedBall 0 ‖x‖) (Function.uncurry v) (t, x) A

/-- Exterior fields vary analytically on a disc. -/
structure Glow (I : Set 𝓡) (L : 𝓡 → Vortex) : Prop where
  base : ∀ t ∈ I, ∀ x, 1 < ‖x‖ → Disc (fun z => (L z).b (t, 0) x)
  variation : ∀ t ∈ I, ∀ x, 1 < ‖x‖ → Disc (fun z => (L z).b1 t x)

/-- Command, regular in spacetime and harmonic in space everywhere.
In particular no spatial singularity is assumed for the packing pieces. -/
structure Command (I : Set 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn (Function.uncurry H) (I ×ˢ univ)
  div : ∀ t ∈ I, ∀ x, cdiv univ (H t) x = 0
  curl : ∀ t ∈ I, ∀ x, ccurl univ (H t) x = 0

variable [p : Params]

abbrev budget : ℝ := Real.exp (p.B 264)
abbrev deep : ℝ := Real.exp (p.B 3990)
abbrev variationCost : ℝ := Real.exp (p.B 265)
abbrev workspace : ℝ := Real.exp (p.S 219)

/-- A typical stage. -/
def stage (a b : 𝓡) : Set 𝓡 := thicken Slot.tiny (Icc a b)

/-- Stress parameter restricted to the common width for assembly. -/
def scope (I : Set 𝓡) : Set (𝓡 × 𝓡) := I ×ˢ ball 0 Slot.tiny

/-! ## Stage intervals and collars -/

variable {a m b t : 𝓡}

theorem isOpen_stage : IsOpen (stage a b) := isOpen_thicken

theorem Icc_subset_stage : Icc a b ⊆ stage a b := subset_thicken (Real.exp_pos _)

theorem left_mem_stage (h : a ≤ b) : a ∈ stage a b := Icc_subset_stage ⟨le_rfl, h⟩

theorem right_mem_stage (h : a ≤ b) : b ∈ stage a b := Icc_subset_stage ⟨h, le_rfl⟩

theorem stage_subset {c d} (l : c ≤ a) (r : b ≤ d) : stage a b ⊆ stage c d :=
  thicken_set_mono (Icc_subset_Icc l r)

theorem mem_stage_self : t ∈ stage m m ↔ ‖t - m‖ < Slot.tiny := by
  simp [stage, thicken]

theorem stage_inter (l : a ≤ m) (r : m ≤ b) : stage a m ∩ stage m b = stage m m :=
  le_antisymm (fun _ h => mem_stage_self.mpr (thicken_Icc_seam h.1 h.2))
    (subset_inter (stage_subset l le_rfl) (stage_subset le_rfl r))

theorem stage_left (l : a ≤ m) (h : t ∈ stage a b) (k : t ≤ m) : t ∈ stage a m := by
  rcases le_total a t with g | g
  · exact Icc_subset_stage ⟨g, k⟩
  exact ⟨a, ⟨le_rfl, l⟩, thicken_close_left h g⟩

theorem stage_right (r : m ≤ b) (h : t ∈ stage a b) (k : m ≤ t) : t ∈ stage m b := by
  rcases le_total t b with g | g
  · exact Icc_subset_stage ⟨k, g⟩
  exact ⟨b, ⟨r, le_rfl⟩, thicken_close_right h g⟩

theorem stage_union (l : a ≤ m) (r : m ≤ b) : stage a m ∪ stage m b = stage a b :=
  le_antisymm (union_subset (stage_subset le_rfl r) (stage_subset l le_rfl))
    (fun t h => (le_total t m).imp (stage_left l h) (stage_right r h))

theorem isOpen_scope {I} (h : IsOpen I) : IsOpen (scope I) := h.prod Metric.isOpen_ball

theorem scope_mono {I J} (s : I ⊆ J) : scope I ⊆ scope J := prod_mono s (Subset.refl _)

theorem mem_scope {I σ} : (t, σ) ∈ scope I ↔ t ∈ I ∧ ‖σ‖ < Slot.tiny := by simp [scope]

theorem zero_mem_scope {I} (h : t ∈ I) : (t, 0) ∈ scope I :=
  mem_scope.mpr ⟨h, by rw [norm_zero]; exact Real.exp_pos _⟩

end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
