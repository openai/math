module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Host
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondESetup
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.WedgeSound
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgePlay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear

/-!
# The filled nominal (EFill)

Properties on the working cylinder, through level 60. Local and full
equations use the *station* feedback law here (no scale channel); adding
nominal scale feedback with offset reproduces the same settings.

See `Third.Fill.SlotLink` for equality to the clipped field and estimates
after subtracting the slot sources.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false

public section
noncomputable section

open Wedge ER Cyl Set Filter Topology

@[expose] section

/-- A smooth compact-range temporal metric on spacetime torus. -/
structure Smooth [Epoch] (g : ℋ TenF) : Prop where
  smooth : Ev (COn ⊤ g univ)
  periodic : Ev (PerX Δ g)
  temporal : Ev (∀ x, Temporal (tensor g x))
  size : ∃ C : ℝ, Ev (∀ x, temporalSize (tensor g x) ≤ C)

/-- Outflow for wedge and work cylinder, including guards for morphs. -/
structure Safe [Epoch] [Cur] (g : TenF) (a : ℝ) : Prop where
  guard : (play chart a).Guards (pullMetric chart (tensor g)) (play chart a).wedge
  out_wedge (x : X 4) : x ∈ frontier (wedge a) → Aug.Barrier (wedge a) (tensor g x) x
  out_work (x : X 4) : x ∈ frontier (work a) → Aug.Barrier (work a) (tensor g x) x

variable [Epoch]

/-- Away from clipping through the wedge. -/
def uncut [Cur] : Set (X 4) :=
  {x ∈ wedge 60 | K.val ^ (-α * p / 10) ≤ ‖(drum 95).rel (chartInv x)‖}

/-- Estimates for the filled nominal (also its raw and template versions).

* Qualitative smoothness, compact temporal range, barriers.
* Global bounds (better for the template; both good at low orders).
* Template agreement modulo negligible in the cavity;
  closeness to station, through higher orders in the cavity.
* Agreement with the wedge field, to high accuracy (`-90 * theta`)
  at low orders on the whole wedge. Exact statements off clipping.
* Negligible constraint and acceleration on `uncut`.
* Constraint, acceleration and Einstein errors also tiny (not necessarily
  negligible) on the **working cylinder** (at low orders). -/
structure Nominal : Prop where
  actual : Smooth gStar
  regular : Smooth template
  raw_periodic : Ev (PerX Δ gRaw)
  narrow : Ev (gStar = Ep.narrow gRaw)
  change : (View.all K (X 4)).Null (gRaw - gStar)
  safe : Ev (∀ a ∈ Icc 0.1 60, Safe gStar a ∧ Safe template a ∧ Safe gRaw a)

  template_band : (View.all K (X 4)).Band (root + 120) (2 * p) 0 template
  band : (View.all K (X 4)).Band (root - 120) (2 * p)
    (a * Epoch.big 47_065_000) gStar
  low (x : ℋ (X 4)) :
    K.g.Sym (root / 7 : ℕ) gStar x (fun _ => H.val ^ (4 : ℝ)) 1

  cavity_null (a : ℋ ℝ) : Ev (a ∈ Icc 0.1 60) →
    (View.of K (work a \ wedge a)).Null (template - gStar)
  cavity_close (r : ℋ ℝ) : Ev (r ∈ Icc 0.1 60) →
    (View.of K (work r \ wedge r)).Low (root / 4) (-0.31 * a)
      (gStar - station.g .inner)
  close : (View.of K (work 60)).Bd (-0.31 * a) (gStar - station.g .inner)

  uncut_exact : Ev (∀ x ∈ uncut, gRaw =ᶠ[𝓝 x] gU ∧ gStar =ᶠ[𝓝 x] gUNiceOn tuned)
  patch_exact : Ev (∀ x ∈ readPatch, gStar =ᶠ[𝓝 x] gUNiceOn tuned)
  wedge_low : (View.of K (wedge 60)).Low (root / 7) (-90 * theta) (gStar - gU)

  vacc : (View.of K uncut).Null ((station.law .inner).C gStar)
  vacf : (View.of K uncut).Null ((station.law .inner).F gStar)

  c : (View.of K (work 60)).Low (root / 8) (-80 * theta)
    ((station.law .inner).C gStar)
  f : (View.of K (work 60)).Low (root / 8) (-80 * theta)
    ((station.law .inner).F gStar)
  ein : (View.of K (work 60)).Low (root / 8) (-80 * theta)
    (((station.law .inner).freeze gStar).ein gStar)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
