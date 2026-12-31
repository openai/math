module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lilt
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Atlas
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra

/-!
# Through writing (Main, physical)

Part of the meshed slot protocol, Paper IV §§GM, GV.
This is a literal chamber run in intrinsic coordinates,
through the handoff **before** the post-writing launch action.
The comparison target is a model play; though the meshed
atmosphere and arriving cargo needn't be exactly its inputs,
firmware further authorizes writing at the actual inputs (fuel).

The carrier across the handoff can simply be vorticity on the
torus; it needn't reveal the wake. Thus we won't need wake
prefix laws to check the protocol.
-/

open OAI.Analysis.Calculus.JetBounds

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField Set Mesh
open scoped FastCol FastNormed FastVector

namespace Burner

variable [Scale] [Params] [Width] [Activation.Screens]

open scoped RegularStages.Arrow.RawVS in
/-- High-order fee when room cargo is paid at that order. -/
structure Handles [Lilt.Pilot] (i) : Prop where
  linear : IsLinearMap ℝ (Lilt.launch (i := i))
  launch {k D} : k ≤ Lilt.order + 2 → 0 ≤ D → ∀ g : Lilt.Cargo i,
    (∀ j, JetBoundOn k 1 1 ((CascadeTransport.Boarding.ship .early .pass i).symm g j) univ D) →
    JetBoundOn k 1 1 (Lilt.launch g) univ (PhysicalCascade.high 2 i * D)

/-- Exact landing (Paper IV §GV), at the level of the Pilot, even
before weather and model eligibility. -/
class Delivery [Lilt.Pilot] [MemoryGeometry.Roster] : Prop where
  handles : Ev i, Handles i
  launch_landed : Ev i, ∀ g : Lilt.Cargo i,
    CavityDisplay.display i (Lilt.launch g) = Helm.Cargo.landed i g

variable [Lilt.Pilot] [SlotSession] [ClimateLine] [Midpoint]

open ClimateLine (sky)
open Midpoint (cargo)

abbrev proxy {i} (s : Session i) : RawFax i :=
  Lilt.proxy (sky s) (cargo s)

abbrev whirl {i} (s : Session i) : ℝ → Lilt.VF :=
  Lilt.whirl (sky s) (cargo s)

abbrev wake {i} (s : Session i) : Lilt.Mesh i :=
  Lilt.wake (sky s) (cargo s)

variable [Overture]

def span {i} (s : Session i) : CavityDisplay.Span where
  ν := Lilt.visc (sky s)
  σ := 1
  H := Lilt.drift (sky s)
  w := whirl s
  v := induced (AmbientField.P i) (Lilt.drift (sky s)) (whirl s)

section
variable [Calendar]

structure Given (i : ℕ) : Prop where
  receipt (s : Session i) : Lilt.Receipt (sky s) (cargo s)
  past {s s' : Session i} {a j} : Past s s' a j →
    ∀ t ∈ Lilt.times, t ≤ Calendar.time i a j → whirl s t = whirl s' t
  prefix_proxy {s s' : Session i} {a j} : Past s s' a j →
    ∀ t ≤ Calendar.time i a j, proxy s t = proxy s' t

theorem Given.call {i} (h : Given i) (s : SlotSession.Session i) :
    Lilt.Call (ClimateLine.sky s) (Midpoint.cargo s) := (h.receipt s).toCall

theorem Given.fee {i} (h : Given i) (s : Session i) :
    (span s).Fee i 0.13 0.18 (PhysicalCascade.high 947 i) (CavityDisplay.writerRad i) (proxy s) :=
  (h.call s).fee (by norm_num [Lilt.start, Lilt.stop])

class Charged : Prop where
  good : Ev i, Given i

end

/-!
## Playing through writing

Invoke firmware and Lilt to get the exact claim at the actual meshed
inputs, irrespective of how erratic the chapter protocol is away from
those inputs. PDE uniqueness lets us also claim causality through
the handoff, on the uncut output (which is all we need).
-/

section
variable [Bench] [ControllerOperation.Saddle] [CapsuleExposure.Gates] [WakeConstruction.Palette]
variable [Lighthouse.Fuel] [Lilt.Paid]

theorem commit (s : Test) :
    (Ev i, Lilt.Receipt (sky (s i)) (cargo (s i))) ∧
    Approximates ControllerOperation.Main.Out (pay .main s * Budget.fee 929.6)
      (fun i => (proxy (s i), wake (s i))) (model s).mainOut := by
  obtain ⟨_, y, b, r, _, e⟩ := Lighthouse.Fuel.heats s
  have h := Lilt.Paid.writes b r.fst r.snd
  exact ⟨h.receipt, y, h.proxy.prod h.wake, e⟩

private theorem calls : Ev i, ∀ s : Session i, Lilt.Receipt (sky s) (cargo s) := by
  nonstandard
  intro s
  exact (commit s).1

end

section
variable {i : ℕ} [Chamber.ViscousTheory]

private theorem canonical {s : Session i} (h : Lilt.Call (sky s) (cargo s)) :
    EqOn (whirl s)
      (chamber (AmbientField.P i) (Lilt.visc (sky s)) (Lilt.drift (sky s)) 0
        Lilt.start (Lilt.launch (cargo s))) Lilt.times :=
  Chamber.eq_chamber (scalePower_pos ..) (by norm_num [Lilt.start, Lilt.stop]) h.viscosity
    (h.drift_reg.of_le (by decide)) .zero (h.reg.of_le (by decide)) h.pde h.runs

variable [Calendar] [Command] [AmbientField.Climate]

private theorem given (mid : Midpoint.Given i)
    (weather : AmbientField.Climate.Weather i)
    (h : ∀ s : Session i, Lilt.Receipt (sky s) (cargo s)) : Given i := by
  have past {s s' : Session i} {a j} (e : Past s s' a j)
      (t) (ht : t ∈ Lilt.times) (lt : t ≤ Calendar.time i a j) :
      whirl s t = whirl s' t := by
    rw [canonical (h s).toCall ht, canonical (h s').toCall ht, mid.cargo e (ht.1.trans lt)]
    apply chamber_congr_Ico (b := t) _ _ (eqOn_refl ..) (right_mem_Icc.mpr ht.1)
    · intro z _
      rw [Lilt.visc, Lilt.visc, (weather.past e (ht.1.trans lt)).1]
    · intro z hz
      simp only [Lilt.drift, Pi.add_apply, Lilt.breeze,
        (weather.early e z (hz.2.trans_le lt)).2.1]
  refine ⟨h, past, ?_⟩
  intro s s' a j e t ht
  by_cases hm : t ∈ Lilt.side
  · ext x : 1
    unfold proxy
    rw [(h s).display t hm, (h s').display t hm]
    have p := past e t (Ico_subset_Icc_self hm) ht
    unfold whirl at p
    rw [p]
  exact ((h s).off t hm).trans ((h s').off t hm).symm

end

end Burner

open Burner

theorem igniteBurner [Chamber.ViscousTheory] :
    WStep (Lilt.Paid Lighthouse.Fuel Midpoint.Charged AmbientField.Climate.Forecast)
      (: Burner.Charged) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Midpoint.Charged.good, AmbientField.Climate.Forecast.good, calls]
    with i m a h
  exact given m a h

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
