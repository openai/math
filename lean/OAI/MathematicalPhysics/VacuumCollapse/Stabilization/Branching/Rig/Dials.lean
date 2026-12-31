module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChart
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Joint optical readings

Packages the marks for simultaneous tuning and rank testing (Md1, Md4, Md5).

Input dials are the Hb controls. Outputs are a choice of
additional readings (e.g. opposite red), bridge
detunings and all Hb row readings for that tier; for top tier we also
include red-source rate and spin invariants, and individual link
spins. We include the latter as real readings (in a chart near success)
from the outset, so spin separation can be gotten by a simple
post-adjustment.

This concerns the parabolic program: tilt and reciprocal slip both zero.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

open SmoothBranching

open SmoothBranching.Hb SmoothBranching.Code SmoothBranching.Cyl

set_option genSizeOf false
set_option genInjectivity false

structure Dials where
  kit : MarkKit
  axes : Link → ℂ

namespace Dials

variable (d : Dials) (j : Job)

/-- Presets. -/
abbrev X := j.presets → ℝ

/-- Adjustable inputs. -/
abbrev A := j.knobs → ℝ

/-- Combined inputs, zero off the job's keys. -/
def inputs (x : X j) (a : A j) (k : Knob) : ℝ :=
  if h : k ∈ j.presets then x ⟨k, h⟩
  else if h : k ∈ j.knobs then a ⟨k, h⟩ else 0

abbrev Top := { _u : Unit // j.tier = .top }

abbrev Extra := Top j → Frame.Rates × (j.c.links → ℝ)

/-- Joint output space (extra readings, detunings, rows, top extras). -/
abbrev Y (E : Type) := E × (j.c.nodes → ℝ) × (j.rows → ℝ) × Extra j

/-- Link spin rotated/scaled for a local angular reading. -/
def angle (g : Fabric) (x : X j) (a : A j) (l : Link) : ℂ :=
  d.kit.linkSpin j (gi g) (inputs j x a) 0 l * star (d.axes l)

/-- Rates on the opposite red source. -/
def revRates (seed : Bichar.Phase) (g : Fabric) : Frame.Rates :=
  let G := gi (PRS.face true g)
  Frame.read j.a j.P G (Frame.locate j.P G seed)

variable {E : Type}

/-- Joint readings. -/
def eval (obs : Fabric → E) (g : Fabric) (x : X j) (a : A j) : Y j E :=
  (obs g,
   fun n => d.kit.detune j (gi g) n,
   fun r => d.kit.eval j (gi g) (inputs j x a) 0 0 r,
   fun _ => (d.kit.red j (gi g), fun l => (d.angle j g x a l).im))

/-- Successful mounting. Concerns only the forward marks;
an opposite red reading certificate is separate.
As for `MarkKit.Mounted`, `d.kit.Works j m` is separate. -/
structure Mounted (U : Set (V 4)) (g : Fabric) (x : X j) (a : A j)
    (p : Hb.Program) : Prop where
  kit : d.kit.Mounted j U (gi g) (inputs j x a) p
  angle : j.tier = .top → ∀ l ∈ j.c.links, 0 < (d.angle j g x a l).re

section
variable (x : X j) (a : A j) {k : Knob}

theorem inputs_preset (hk : k ∈ j.presets) : inputs j x a k = x ⟨k, hk⟩ :=
  dite_eq_left hk

theorem inputs_knob (hk : k ∈ j.knobs) : inputs j x a k = a ⟨k, hk⟩ := by
  have h : k ∉ j.presets := fun h => Finset.disjoint_left.mp (presets_disjoint_knobs _ _) h hk
  rw [inputs, dite_eq_right h, dite_eq_left hk]

theorem inputs_restrict (z : Knob → ℝ) (hk : k ∈ j.keys) :
    inputs j (fun i => z i) (fun i => z i) k = z k := by
  rcases Finset.mem_union.mp hk with h|h
  · exact inputs_preset _ _ _ h
  · exact inputs_knob _ _ _ h

theorem contDiff_inputs (m : WithTop ℕ∞) (k : Knob) :
    ContDiff ℝ m (fun y : X j × A j => inputs j y.1 y.2 k) := by
  unfold inputs
  split_ifs with hx ha
  · exact (contDiff_apply ℝ ℝ (⟨k, hx⟩ : j.presets)).comp contDiff_fst
  · exact (contDiff_apply ℝ ℝ (⟨k, ha⟩ : j.knobs)).comp contDiff_snd
  · exact contDiff_const

end

namespace Mounted

variable {d j} {U : Set (V 4)} {g : Fabric} {x : X j} {a : A j}
    {p : Hb.Program}

theorem presets (h : d.Mounted j U g x a p) (k : j.presets) :
    x k = p.knob k := by
  obtain ⟨k, hk⟩ := k
  rw [← inputs_preset j x a hk]
  apply h.kit.represents.compatible k (Finset.mem_union_left _ hk)
  replace hk := mem_presets.mp hk
  cases k <;> first | exact fun h => h | exact False.elim hk

theorem zero {obs : Fabric → E} (h : d.Mounted j U g x a p) :
    (d.eval j obs g x a).2.1 = 0 ∧ (d.eval j obs g x a).2.2.1 = 0 :=
  ⟨funext fun n => h.kit.calibrated.zero _ n.property,
   funext fun r => h.kit.calibrated.rows _ r.property⟩

end Mounted

end Dials

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
