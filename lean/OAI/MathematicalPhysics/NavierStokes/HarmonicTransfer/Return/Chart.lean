module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.Analysis.AsymptoticField.Flow.Definition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot

/-!
# Return diagnostic interface

Paper II, A18.6, in the asymptotic field. The measurement is the inverse return
map itself on a small region; we don't truncate to a jet. We provide the motions
on this return tube. The path labels are the positions at arrival in `TwoRegionControl` units,
in a ball around zero. The paths use slot coordinates (time and space),
in the slot corresponding to the portion in question. Across issue
the current parent frame at time one is the child frame at zero, with a
change of length unit.

The role is analogous to parts of `prop:A18.return`, not using
the full forward/inverse package or a statement of analyticity.
`Diagnoses` is the condition we will supply with slack for the
baseline and propagate in the presence of perturbations.
Fees here are costs for sharp norms; typically `A = fee 269` and
the spatial width is `A⁻¹`.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Return

open Analysis.AsymptoticField TwoRegionControl Set Metric
open scoped FastCol

variable [Scale]

/-! ## Buffers and thickness -/

/-- Tube around a set of positions given by labels. -/
def tube (L : Set AsymptoticVector3) (r : ℝ)
    (f : AsymptoticVector3 → AsymptoticVector3) : Set AsymptoticVector3 :=
  {y | ∃ x ∈ L, y ∈ closedBall (f x) r}

/-- Room for uniform buffers.
For positive `r`, this also gives openness. -/
def Thick (r : ℝ) (d : Set AsymptoticVector3) : Prop :=
  ∀ x ∈ d, closedBall x r ⊆ d

theorem Thick.isOpen {r : ℝ} {d} (h : Thick r d) (hr : 0 < r) : IsOpen d :=
  isOpen_iff_mem_nhds.mpr fun x hx =>
    Filter.mem_of_superset (closedBall_mem_nhds x hr) (h x hx)

theorem Thick.closedBall {r R : ℝ} {x} (h : r ≤ R) :
    Thick r (closedBall x R) := by
  intro x hx
  rw [IsUltrametricDist.closedBall_eq_of_mem hx]
  exact closedBall_subset_closedBall h

lemma Thick.mem {r} {L} (h : Thick r L) {x y} (hx : x ∈ L) (hy : ‖y - x‖ ≤ r) : y ∈ L :=
  h x hx (by rwa [mem_closedBall, dist_eq_norm])

theorem Thick.ball {r R : ℝ} (h : r < R) : Thick r (ball 0 R) := by
  intro x hx
  rw [IsUltrametricDist.ball_eq_of_mem hx]
  exact closedBall_subset_ball h

theorem Thick.tube_sub {r : ℝ} {d L} (h : Thick r d) {f : AsymptoticVector3 → AsymptoticVector3}
    (hf : MapsTo f L d) : tube L r f ⊆ d := by
  rintro _ ⟨x, hx, hy⟩
  exact h _ (hf hx) hy

section
variable {L : Set AsymptoticVector3} {r r' : ℝ} {f : AsymptoticVector3 → AsymptoticVector3}

theorem tube_mono (hr : r ≤ r') : tube L r f ⊆ tube L r' f := by
  rintro y ⟨x, hx, h⟩
  exact ⟨x, hx, closedBall_subset_closedBall hr h⟩

theorem mem_tube (hr : 0 ≤ r) {x} (hx : x ∈ L) : f x ∈ tube L r f :=
  ⟨x, hx, mem_closedBall_self hr⟩

theorem thick_tube : Thick r (tube L r f) := by
  rintro y ⟨x, hx, hy⟩ z hz
  exact ⟨x, hx, Thick.closedBall le_rfl y hy hz⟩

theorem tube_open (hr : 0 < r) : IsOpen (tube L r f) :=
  thick_tube.isOpen hr

theorem tube_norm_le (hr : r ≤ r') (hf : ∀ x ∈ L, ‖f x‖ ≤ r') :
    ∀ y ∈ tube L r f, ‖y‖ ≤ r' := by
  simp_rw [← mem_closedBall_zero_iff] at *
  exact fun _ hy => (Thick.closedBall hr).tube_sub (fun x => hf x) hy

end

/-! ## Diagnostic in two frames -/

/-- Velocity prepared on domains `d t`, through `I`. Spatial width `r`
and amplitude `M`. -/
structure Sound (I : Set 𝓡) (d : 𝓡 → Set AsymptoticVector3) (r M : ℝ)
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry v) {p | p.1 ∈ I ∧ p.2 ∈ d p.1}
  reg : ∀ s ∈ I, RegularOn (v s) (d s)
  div : ∀ s ∈ I, ∀ x ∈ d s, cdiv univ (v s) x = 0
  jet : ∀ s ∈ I, ∀ x ∈ d s, JetBound (closedBall 0 r) (v s) x M

/-- Paths valid in one frame, with speed cost and velocity prepared on buffers.
The map fee also covers spatial derivatives at width `A⁻¹`. -/
structure Rides (I : Set 𝓡) (L : Set AsymptoticVector3) (A : ℝ)
    (v map : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry map) (I ×ˢ L)
  reg : ∀ s ∈ I, RegularOn (map s) L
  jet : ∀ s ∈ I, ∀ x ∈ L, JetBound (closedBall 0 A⁻¹) (map s) x A
  sound : Sound I (fun s => tube L A⁻¹ (map s)) A⁻¹ A v
  traj : ∀ x ∈ L, CTraj v (fun s => map s x) I

/-- Paths in two frames, back to the side patch. -/
structure Chart where
  parent : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  child : 𝓡 → AsymptoticVector3 → AsymptoticVector3

abbrev childTimes : Set 𝓡 := Icc 0 tEnter

theorem child_subset_Icc : childTimes ⊆ Icc 0 Slot.last :=
  Icc_subset_Icc_right (watch.enter_one.trans Slot.one_lt_last).le

variable [p : Params]

abbrev fee (i : ℚ) := Real.exp (p.B i)

abbrev parentTimes : Set 𝓡 := Icc tBack 1

theorem back_mem : tBack ∈ parentTimes :=
  left_mem_Icc.mpr watch.back_one.le

theorem parent_subset_Icc : parentTimes ⊆ Icc 0 Slot.last :=
  Icc_subset_Icc watch.back_pos.le Slot.one_lt_last.le

/-- The measured map, in side units. -/
def Chart.inverse (c : Chart) : ReturnData :=
  fun x => toSide (c.parent tBack x)

/-- Diagnosis computed from the two specified velocities: buffered
paths for the measurement on the whole ball, with the desired geometry
relative to the graph in side space. -/
structure Diagnoses (A : ℝ) (l : Shore)
    (v w : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (c : Chart) : Prop where
  parent : Rides parentTimes coveBall A v c.parent
  child : Rides childTimes coveBall A w c.child
  parent_loc : ∀ s ∈ parentTimes, ∀ x ∈ coveBall, ‖c.parent s x‖ ≤ ‖rSide‖
  child_loc : ∀ s ∈ childTimes, ∀ x ∈ coveBall, ‖c.child s x‖ ≤ ‖rSide‖
  issue : ∀ x ∈ coveBall, c.parent 1 x = Nscl⁻¹ • c.child 0 x
  arrival : ∀ x ∈ coveBall, c.child tEnter x = rSide • x
  cove : Cove l c.inverse

/-- Uniform comparison in both frames. -/
structure ChartDist (c c' : Chart) (ε : ℝ) : Prop where
  parent : ∀ s ∈ parentTimes, ∀ x ∈ coveBall, ‖c.parent s x - c'.parent s x‖ ≤ ε
  child : ∀ s ∈ childTimes, ∀ x ∈ coveBall, ‖c.child s x - c'.child s x‖ ≤ ε

/-- Common shore, fixed before seeing any return data. -/
class Site where
  shore : Shore
  good : shore.Good

/-!
## Transit through the packing programs (A18.6)

We follow a nominal family of trajectories of the packing programs
alone, later to be nudged by small fields. Each program returns such
points to their starting positions or translates them.
-/

/-- Portage carried from a neighborhood of the side point.
The path label is offset from the point in slot units. (Later we use
this chart for solving a perturbed ODE.) -/
structure Portage (a b : 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (map : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  start : ∀ x, ‖x‖ < 1 → map a x = pSide + x
  ni : NearlyInternalOn (Function.uncurry map) (Icc a b ×ˢ ball 0 1)
  reg : ∀ t ∈ Icc a b, RegularOn (map t) (ball 0 1)
  jet : ∀ t ∈ Icc a b, ∀ x, ‖x‖ < 1 →
    JetBound (closedBall 0 (e 175)⁻¹) (map t) x (e 175)
  det : ∀ t ∈ Icc a b, ∀ x, ‖x‖ < 1 → (jacobianWithin univ (map t) x).det = 1
  loc : ∀ t ∈ Icc a b, ∀ x, ‖x‖ < 1 → ‖map t x‖ ≤ ‖rSide‖
  traj : ∀ x, ‖x‖ < 1 → CTraj v (fun t => map t x) (Icc a b)

/-- A packing program that doesn't shuttle. -/
structure Layover (a b : 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (map : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop extends Portage a b v map where
  stop : ∀ x, ‖x‖ < 1 → map b x = pSide + x
  far : ∀ t ∈ Icc a b, ∀ x, ‖x‖ < 1 → ‖map t x‖ = ‖rSide‖

def CanLayover (a b : 𝓡) (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) :=
  ∃ map, Layover a b v map

/-- Zone of width one (strict inequality) around a nominal portage. -/
def portZone (f : AsymptoticVector3 → AsymptoticVector3) : Set AsymptoticVector3 :=
  {x | ∃ y, ‖y‖ < 1 ∧ ‖x - f y‖ < 1}

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
