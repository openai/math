module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Command
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPolicyLicense
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Keys and the underlying marked geometry

At a site the command realizes the program and keeps track of the east policy.
Here we formulate this mounting property using only the actual
metric viewed in the chamber coordinates (I footprint for the kit,
E footprint for the east device). Equality on these footprints
lets us switch freely to the chamber fields.

Allowing a choice of mounting will be important: e.g., we may need to
tighten the readout footprint or specify particular device data.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

def keyhole : Set (V 4) := {y | rad (sp y) < 0.130}

structure Keyed (env : Cal.Env) (s : Cal.Site) (c : Cmd) : Prop where
  job : c.job = env.job s.P
  slip : c.slip = 0
  tilt : c.tilt = 0
  inactive : ∀ i, i ∉ c.active → c.knobs i = 0
  works : c.kit.Works c.job env.θ.S
  mounted : c.kit.Mounted c.job keyhole s.i c.knobs s.program
  east : EastMount env s c.device c.knobs

lemma Keyed.disjoint {env : Cal.Env} {s : Cal.Site} {c : Cmd} (h : Keyed env s c) :
    Disjoint c.job.keys c.device.keys := by rw [h.job]; exact h.east.disjoint

lemma Keyed.disjoint_presets_adjust {env : Cal.Env} {s : Cal.Site} {c : Cmd}
    (h : Keyed env s c) :
    Disjoint c.job.presets c.adjust := by
  rw [Cmd.adjust, Finset.disjoint_union_right]
  exact ⟨Hb.presets_disjoint_knobs .., h.disjoint.mono_left Finset.subset_union_left⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
