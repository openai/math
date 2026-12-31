module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Readout.QuietMomentIdentity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Origins
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic

/-!
# Sharpness of the singular reading

Paper II A17.2. We combine:

* direct estimates of the exterior fields (`RemoteLaw`);
* quiet interior interpretation in the later part of the
  charging era (`HumLaw`);
* energy transport (next era at zero stress).

In particular, we estimate the rates of the multipoles via two different
mechanisms: direct estimates and zonal quieting.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField Set ChamberSolution ThroughLayer Slot Filter
open scoped FastPack Topology FastVJet

section
variable [Scale]

/-! ## Leray forcing and layer evolution -/

@[expose] public section

open scoped Matrix FastCol

/-- Unprojected force with the stress parameter itself as multiplier. -/
def drive (H : Fields) (L : Vortex) (σ : 𝓡) : Fields :=
  fun t x =>
    (H t x + L.b (t, σ) x) ⨯₃ (L (t, σ)).ω x + σ • (L (t, σ)).force x

theorem drive_zero (H : Fields) {L : Vortex} {σ t x} (hz : L (t, σ) x = 0) :
    drive H L σ t x = 0 := by
  simp [drive, Raw.force, Raw.a, Raw.ω, hz]

variable [NearlyInternal.ColKernelTheory] {I D : Set 𝓡} {H : Fields} {L : Vortex}
  (h : L.Evolving (I ×ˢ D) (fun p => H p.1) Prod.snd)
include h

/-- The force gives an exact Leray-projected evolution of velocity:
apply Biot-Savart to the vorticity evolution. -/
theorem flow_of_evolution (ho : IsOpen I) {σ} (hd : σ ∈ D)
    (hs : ∀ t ∈ I, ∀ x : AsymptoticVector3, 1 < ‖x‖ → L (t, σ) x = 0) :
    Flow I (fun t => L.b (t, σ)) (drive H L σ) := by
  have hp : MapsTo (fun t => (t, σ)) I (I ×ˢ D) := fun _ ht => ⟨ht, hd⟩
  have pair : RegularOn (fun t => (t, σ)) I := RegularOn.id.prod (.const _)
  have hb := h.reg_b.compLeft pair hp
  have hv := h.ambient.compLeft pair hp
  have hw := h.reg.fst.compLeft pair hp
  have hf : RegularOn (Function.uncurry (drive H L σ)) (I ×ˢ univ) :=
    ((hv.add hb).cross hw).add ((RegularOn.const σ).smul (h.reg_force.compLeft pair hp))
  have hc (t) (ht : t ∈ I) := h.ccurl_b (hp ht)
  have hz (t) (ht : t ∈ I) (x : AsymptoticVector3) (hx : 1 < ‖x‖) :
      (L (t, σ)).ω x = 0 := by rw [Raw.ω, hs t ht x hx]; rfl
  have S (t) (ht : t ∈ I) : Snapshot (L.b (t, σ)) (drive H L σ t) := by
    exact {
      rb := hb.holdLeft ht
      rf := hf.holdLeft ht
      div := congrFun (h.cdiv_b (hp ht))
      bs := by rw [hc t ht]; rfl
      curl := by rw [hc t ht]; exact hz t ht
      force := fun x hx => drive_zero _ (hs _ ht x hx) }
  refine ⟨ho, S, hb, hf.ni,
    hw.ni.congr (fun q h => congrFun (hc _ h.1) _), fun t ht x => ?_⟩
  refine (NearlyInternal.cBs_op.dirDerivWithin_param ho hw ⟨1, hz⟩ ht 1 x).trans ?_
  rw [← NearlyInternal.cBs_ccurl (S t ht).rf (S t ht).forc_supp]
  refine congrFun (congrArg NearlyInternal.cBs (funext fun y => ?_)) x
  have e := (h.shader _ (hp ht)).vort y
  simp only [Raw.vel, one_smul, one_mul] at e
  exact e

theorem breezy_drive [Params] (hd : 0 ∈ D) {s} (hs : s ∈ I)
    (hv : Ventilated s (H s)) :
    Breezy s (L.b (s, 0)) (drive H L 0 s) := by
  refine ⟨H s, h.ambient.holdLeft (show (s, 0) ∈ I ×ˢ D from ⟨hs, hd⟩), fun x => ?_, hv⟩
  rw [drive, zero_smul, add_zero, h.ccurl_b ⟨hs, hd⟩, add_comm]

end

/-! ## Interfaces -/

@[expose] public section

variable [Capacity] [par : Params] [Annals]

/-- Quiet part of the first era. -/
def hum : Set 𝓡 := first ∩ Ioi (13 / 20)

def velocity (p : Prompt) (σ : 𝓡) : Fields := fun s => (Annals.layer p).b (s, σ)

def RemoteJet (v : Fields) (s : 𝓡) :=
  ∀ x : AsymptoticVector3, 1 < ‖x‖ →
    JetBound (Match.steps (heardRate s)) (fun t => v t x) s (Real.exp (par.B 260))

/-- Estimates directly from the vacuum. -/
class RemoteLaw : Prop where
  rig : ∀ s ∈ hours, ∀ x : AsymptoticVector3, 1 < ‖x‖ →
    RigOn (fun z : Prompt × 𝓡 => velocity z.1.idle z.2 s x) (promptSet ×ˢ disk)
  early {p σ s} : p ∈ promptSet → σ ∈ disk → s ∈ first →
    Decay (velocity p σ s) (scalePowerNorm (-0.99))
  jet {p σ s} : p ∈ promptSet → σ ∈ disk → s ∈ hours → s ∉ hum → s ≠ onset →
    RemoteJet (velocity p.idle σ) s

variable [MovingLoop.Wind]

def driving (p : Prompt) (σ : 𝓡) : Fields := drive (input p) (Annals.layer p) σ

abbrev costTop : ℝ := Real.exp (par.B 266)

/-- On the quiet interval: profile correspondence, with slow tones
from the quiet signal. -/
def Humming (b f : Fields) :=
  ∃ μ : ℕ → 𝓡 → 𝓡, (∀ s ∈ hum, Rings (b s) (f s) (fun k => μ k s)) ∧
    (∀ s ∈ hum, ∀ k, 0 < k → k ≤ degree →
      JetBound (Match.steps Match.emitRate) (μ k) s costTop)

/-- Interior signal and volume estimates on the quiet interval. -/
class HumLaw : Prop where
  hums {p σ} : p ∈ promptSet → σ ∈ disk → Humming (velocity p σ) (driving p σ)
  concentrated {p σ s} : p ∈ promptSet → σ ∈ disk → s ∈ hum → Concentrated (velocity p σ s)

end

/-! ## Incident field on the hum and transport windows -/

variable [Params] {s : 𝓡}

theorem calm_before_onset [FarApart] : 13 / 20 < (onset : 𝓡) :=
  lt_trans (by norm_num) onset_lower

section
variable [Capacity] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

theorem input_eq (p : Prompt) (hs : 13 / 20 < s) :
    input p s = Incident.slotVel p.trial.veil s := by
  have h : ChargingGeometry.calm - ChargingGeometry.budget < s :=
    ChargingGeometry.after_calm (le_trans (by norm_num [ChargingGeometry.calm]) hs.le)
  have e := (MovingLoop.Room.pause_calm h).potential
  rw [input, funext e]
  suffices cgrad univ (fun _ : AsymptoticVector3 => (0 : 𝓡)) = 0 from by rw [this, zero_add]
  exact funext (cgrad_const _ _)

variable [FarApart] [VJet.ColPotential] {p : Prompt} (hp : p.OK)
include hp

public theorem hush (hs : s ∈ hum) : input p s = 0 := by
  rw [input_eq p hs.2]
  exact Incident.earlyVel hp.trial (mem_Iio.mp hs.1.2).le

theorem ventilated (hs : s ∈ hours) (hle : onset ≤ s) :
    Ventilated s (input p s) := by
  rw [input_eq p (calm_before_onset.trans_le hle)]
  exact Incident.vent hp.trial hs.2

end

/-! ## Sealing the readout at onset

Across the overlap we are already on a common physical layer.
We don't need the quiet estimates themselves to extend across
onset: reach it from the left by continuity.
-/

section
variable [FarApart]

theorem launch : onset ∈ hours := second_hours onset_second

theorem before_launch : ∀ᶠ s in 𝓝[<] onset, s ∈ hum := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (open_hours.isOpen.mem_nhds launch),
    self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds calm_before_onset)] with s hs ht hu
  exact ⟨⟨hs.1, ht⟩, hu⟩

variable [Capacity]

def HeardJet (b : Fields) (s : 𝓡) :=
  JetBound (Match.steps (heardRate s)) (fun t => exhale degree (b t)) s costTop

variable [HarmFrame]

namespace Flow
variable {b f : Fields} (F : Flow hours b f)
include F

theorem patch (hs : s ∈ hours) (h : ∀ t ∈ hours, t ≠ onset → HeardJet b t) :
    HeardJet b s := by
  by_cases hn : s = onset
  · subst s
    have hr := (F.emission degree).regAt (F.times.mem_nhds launch)
    refine ⟨hr, fun vs hvs =>
      le_of_tendsto (hr.cds vs).diff.continuousAt.continuousWithinAt.tendsto.norm
        (before_launch.mono (fun t ht => ?_))⟩
    have hl : t < onset := ht.1.2
    have e : heardRate onset = heardRate t := by simp [heardRate, hl.le]
    exact (h t (first_hours ht.1) hl.ne).bound vs (e ▸ hvs)
  · exact h _ hs hn

variable [Capacity.PortLaw] [HarmColShift]

theorem base (hs : s ∈ hours) (ho : Decay (b s) (scalePowerNorm (-0.99))) :
    ‖exhale degree (b s)‖ ≤ scalePowerNorm (-0.83) := by
  refine (norm_exhale_le Slot.degree_le ((F.snap s hs).rb.ni.mono (subset_univ _))
    (fun _ hx => ho.bound _ (one_lt_of_readShell hx))).trans ?_
  trop []

theorem remote (hs : s ∈ hours) (hj : RemoteJet b s) : HeardJet b s :=
  (exhale_cjet Slot.degree_le F.times
    (F.rb.mono (prod_mono_right (subset_univ _))) hs
    (fun x hx => hj x (one_lt_of_readShell hx))).mono (by trop [])

variable [NearlyInternal.ColKernelTheory]
  [HarmTheory] [HarmCol] [HarmColAlgebra] [HarmMomentTheory]

theorem local_hearing (hs : s ∈ hum) (ho : Decay (b s) (scalePowerNorm (-0.99))) (h : Humming b f) :
    HeardJet b s := by
  obtain ⟨μ, hr, hj⟩ := h
  have nh : hum ∈ 𝓝 s := (open_first.isOpen.inter isOpen_Ioi).mem_nhds hs
  have hh := first_hours hs.1
  rw [HeardJet, heardRate, ite_eq_left (mem_Iio.mp hs.1.2).le]
  exact F.quiet hh
    (fun v hv => le_trans hv (by trop []))
    ((F.base hh ho).trans (by trop []))
    (μ := μ) (eventually_of_mem nh (fun _ ht => hr _ ht)) (hj _ hs)

end Flow

end

/-! ## Applying layer evolution, especially at zero stress -/

variable [Capacity] [Annals] [MovingLoop.Wind] [AnnalsLaw] [ParcelLaw]
  [NearlyInternal.ColKernelTheory] {p : Prompt}

theorem flow (hp : p.OK) {σ} (hσ : σ ∈ disk) :
    Flow hours (velocity p σ) (driving p σ) := by
  apply flow_of_evolution (AnnalsLaw.historic hp).toEvolving open_hours.isOpen hσ
  intro s hs x hx
  by_contra hn
  exact hx.not_ge ((ParcelLaw.parcel hp).containment ⟨hs, hσ⟩ hn).1

variable [FarApart] [RemoteLaw] [HumLaw]
  [MovingLoop] [MovingLoop.Room] [HarmColAlgebra] [HarmFrame] [HarmCol] [HarmMomentTheory]

/-- Zero stress change estimate through all degrees.
Valid even with the impulse. -/
theorem change (hp : p.OK) (hs : s ∈ hours) (hle : onset ≤ s) (d : ℕ) :
    ‖exhale d (velocity p 0 s) - exhale d (velocity p 0 onset)‖ ≤ scalePowerNorm (-1.83) := by
  have F := flow hp zero_mem_disk
  have hi : uIcc onset s ⊆ hours := ord_hours.uIcc_subset launch hs
  have hc : Charged (velocity p 0 onset) :=
    F.charged_left launch (before_launch.mono fun t ht =>
      charged_of_volume (F.snap t (first_hours ht.1)).rb
        (HumLaw.concentrated hp zero_mem_disk ht) (RemoteLaw.early hp zero_mem_disk ht.1))
  refine F.late_read hs.2 hle hi ?_ hc d
  intro t ht
  have hs := hi ht
  rw [uIcc_of_le hle] at ht
  exact breezy_drive (AnnalsLaw.historic hp).toEvolving zero_mem_disk hs
    (ventilated hp hs ht.1)

variable [HarmColOutgoing]

theorem exterior (hp : p.OK) (hs : s ∈ hours) :
    Decay (velocity p 0 s) (scalePowerNorm (-0.99)) := by
  have pre {t} (ht : t ∈ first) := RemoteLaw.early hp zero_mem_disk ht
  rcases lt_or_ge s onset with he | he
  · exact pre ⟨hs.1, he⟩
  intro x hx
  have F := flow hp zero_mem_disk
  have h0 : ‖x‖ ^ 2 * ‖velocity p 0 onset x‖ ≤ scalePowerNorm (-0.99) := by
    have hc := (F.slice x).diff.differentiableAt (F.times.mem_nhds launch)
    exact le_of_tendsto (hc.continuousAt.continuousWithinAt.tendsto.norm.const_mul _)
      (before_launch.mono fun _ ht => pre ht.1 x hx)
  trop [hx, h0, F.from_moments hs launch (change hp hs he) hx]

/-! ## Idle singular reading

The jet estimate (including slow costs) is for idle. Base
and change costs themselves, evaluated at zero stress,
are much sharper than the loose cost in the jet estimate.
-/

variable [Capacity.PortLaw] [HarmColShift] [HarmTheory]

theorem sharp : JoinedLayer.SharpLaw where
  clear := {
    isOpen := open_hours.isOpen
    rig s hs p hp hm := by
      refine exhale_disc degree (f := fun z => velocity (p z).1.idle (p z).2 s) (fun z hz => ?_)
        (fun x hx => RemoteLaw.rig s hs x (one_lt_of_readShell hx) hp hm)
      have F := flow (Prompt.OK.idle (hm z hz).1) (hm z hz).2
      exact (F.snap s hs).rb.ni.mono (subset_univ _)
    reg p hp :=
      (exhale_reg degree (open_base open_hours).isOpen
        ((AnnalsLaw.historic (Prompt.OK.idle hp)).toEvolving.reg_b.mono
          (prod_mono_right (subset_univ _)))).swapPair }
  exterior p hp _ hs := (exterior hp hs).bound
  base p hp _ hs := (flow (Prompt.OK.idle hp) zero_mem_disk).base hs (exterior (Prompt.OK.idle hp) hs)
  change p hp _ hs hle := change (Prompt.OK.idle hp) hs hle degree
  jet p hp _ hs σ hσ := by
    have hi := Prompt.OK.idle hp
    have F := flow hi hσ
    refine F.patch hs fun t ht hne => ?_
    by_cases hm : t ∈ hum
    · exact F.local_hearing hm (RemoteLaw.early hi hσ hm.1) (HumLaw.hums hi hσ)
    · exact F.remote ht (RemoteLaw.jet hp hσ ht hm hne)

end

public theorem sharpStep
    [NearlyInternal.ColKernelTheory]
    [HarmFrame] [HarmTheory] [HarmCol] [HarmColAlgebra] [HarmMomentTheory]
    [HarmColOutgoing] [HarmColShift] :
    WStep (FarApart Capacity.PortLaw AnnalsLaw ParcelLaw MovingLoop.Room RemoteLaw HumLaw)
      (: JoinedLayer.SharpLaw) := by
  filter_upwards
  intros
  exact sharp

end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
