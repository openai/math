module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Command
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData

/-!
# Keys and the underlying marked geometry

At a site the command realizes the program and keeps track of the pin
reading (in pinned mode). Here we formulate this mounting property using only the actual
metric viewed in the chamber coordinates (I footprint for the kit,
E footprint for the pin shooting device). Equality on these footprints
lets us switch freely to the chamber fields.

Allowing a choice of mounting will be important: e.g., we may need to
tighten the readout footprint or specify particular device data.
See Hb, Ah, Xm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section
noncomputable section

def keyhole : Set (V 4) := {y | rad (sp y) < 0.130}

structure Keyed (env : Cal.Env) (s : Cal.Site) (c : Cmd) : Prop where
  job : c.job = env.job s.P
  slip : c.slip = 0
  tilt : c.tilt = 0
  inactive : ∀ i, i ∉ c.job.keys → c.knobs i = 0
  works : c.kit.Works c.job env.θ.S
  mounted : c.kit.Mounted c.job keyhole s.i c.knobs s.program
  centered : env.pinned = true → c.device.Centered s.e s.P (Pin.cage env.K) (c.device.state s.e s.P)
  tangent : env.pinned = true → Pin.Tangency s.e s.P env.K (c.device.state s.e s.P)

lemma Keyed.pinned {env : Cal.Env} {s : Cal.Site} {c : Cmd} (h : Keyed env s c) :
    c.job.pinned = env.pinned := congrArg Hb.Job.pinned h.job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
