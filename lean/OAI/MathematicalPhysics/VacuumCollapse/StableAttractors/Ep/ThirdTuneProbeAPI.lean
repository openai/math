module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhotoExtra
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.ThirdTuneAdvance -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe.ThirdTuneReadout -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Clearance.Probe.ThirdTuneEnlargement -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrism

-- internal

/-!
# Emission and probe geometry: results

Main construction guarantee in `probeGeometry`; supplemental
conclusions in `photoExtra`. For the setup see `Print`, `Prism`,
`Request`; specifications in `Photo`, `PhotoExtra`.

Proof pointers:

* launch/short flow: `Shop`, `Advance`.
* actual ray comparison: `Emulsion`, based on comoving
  stability (`Film`, `Strip`) and chart transport (`Projection`).
* `Readout` for the flight properties (including the spatial
  Jacobian estimate), `Enlargement` for launch sampling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

namespace Clearance.Probe
open scoped Tactic.Generic

section
open scoped Price

open scoped Accelerate

variable [Epoch]

lemma ranges [Ladder] (near : ∀ i, |prismAlpha i - α| < α ^ 3) : PrismWindow := by
  have ha (i : Fin 2) : prismAlpha i ∈ Set.Icc (0.9 * α) (1.1 * α) := by
    constructor <;> price only [near i]
  have hj : 0 ≤ j := by price only
  have lo (i) := mul_le_mul_of_nonneg_left (ha i).1 hj
  have hi (i) := mul_le_mul_of_nonneg_left (ha i).2 hj
  refine ⟨ha, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => rw [prismX_zero]; exact ⟨by price only, le_rfl⟩
    | succ i =>
      rw [prismX_succ]
      constructor <;> price only [lo i, hi i]
  · intro i
    rw [prismP, prismX_succ]
    constructor <;> price only [lo i, hi i]

/-! ## Assembly on the translated probe window -/

@[elab_as_elim] lemma window {P : ℋ Fifth.Probe} {G : ℋ ℝ → Prop}
    (s : ℋ ℝ) (h : Ev (s ∈ probeWindow P))
    (f : ∀ t : ℋ ℝ, Framed P t → G (t - Target.launch)) : G @s := by
  have b := f (s + Target.launch) (h.mono fun w => (frame_window ..).mpr w)
  simpa only [add_sub_cancel_right] using b

namespace Rack
open scoped VDom

variable [Ladder] (p : Rack)
include p

lemma flight (P : ℋ Fifth.Probe) : ProbeFlight P where
  stop := (p.stop_bounds P).1
  span := (p.stop_bounds P).2.1
  room := (p.stop_bounds P).2.2
  late := p.late
  freq := p.pitch_norm P
  sample := p.grid_placement P
  prism s h := window @s h fun _ ht => p.prism ht
  sol := (p.solutions P).mono fun h => h.1
  sol_dim := (p.solutions P).mono fun h => h.2
  pixel s _ h := window @s h fun _ ht => p.pixel ht
  patch s h := window @s h fun _ ht => by
    obtain ⟨a, b, d⟩ := p.dim_bounds ht
    exact ⟨p.patch_neg ht, a, b, d, p.patch_cov ht⟩
  jac_bound s t h g := window @s h fun _ hs => window @t g fun _ ht => p.jac_bound hs ht
  spatial s h := window @s h fun _ ht => p.horizontal ht
  hit := p.hit P
  incident := p.incident P
  exit := p.exit P

lemma geometry [PrismWindow] : ProbeGeometry where
  toPhoto := p.photo
  flight := p.flight
  center := p.center_bd
  bias := p.bias
  time {P t} ht := window @t ht fun _ h => by
    vdom [p.frame_cost h, p.frame_cost (p.launch_frame P)]

end Rack

lemma rebase [Cur] (P : Fifth.Probe) (i : ℤ) :
    probeCast P i = Rack.shifted P i := by
  change _ = Kit.Cast.probe (detAddr P) (0 + _)
  rw [zero_add]
  rfl

lemma offset [Cur] (t : ℝ) (i : ℤ) :
    t - Target.launch + earlyTime i = Rack.τ t i := by
  rw [earlyTime, Rack.τ, mark_add, Target.launch]
  ring

lemma Rack.extra [Ladder] [PrismWindow] (p : Rack) : PhotoExtra where
  trace P i s h := window @s h fun _ ht => by
    constructor <;> simp only [rebase, offset]
    · exact p.trace_here i ht
    · exact p.trace_point i ht
    · exact p.trace_phase i ht
    · exact p.trace_tangent i ht
  route late _ _ _ hs hz ht := p.route late hs hz ht
  axis_rhs := p.axis_rhs
  radial P s h := window @s h fun _ ht => p.radial ht
  core P s h := window @s h fun _ ht => p.core ht

end

lemma both : Usually (ProbeGeometry ∧ PhotoExtra) := by
  generic e =>
    have : Ladder := demand% ladder
    have p : Rack := demand% rack
    have : PrismWindow := ranges p.good.near
    exact ⟨p.geometry, p.extra⟩

end Clearance.Probe

-- end internal

public theorem probeGeometry : Usually ProbeGeometry := /-impl-/
  Clearance.Probe.both.mono fun h => h.1

public theorem photoExtra : Usually PhotoExtra := /-impl-/
  Clearance.Probe.both.mono fun h => h.2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
