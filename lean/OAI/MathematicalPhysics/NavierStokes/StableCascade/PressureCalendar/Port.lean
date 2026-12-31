module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.FramesForCargoTransport
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ports
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Ticket
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PressureCalendar
open Analysis.AsymptoticField Set
open PressureFeedback ChamberPackets.Cargo LocalProgram FrameRegistration Tests
open scoped FastCol

variable [Scale]

section
variable [Params]

/-- Regular wide incident. -/
def wideWind (b : AssayBounds.Proxy) : Stream := fun z => evalWide (b z.1) z.2

/-- Narrow incident. -/
def slimWind (b : AssayBounds.Proxy) : Stream :=
  fun z => VJet.ceval (b z.1) (rm⁻¹ • z.2)

/-- Singular incident in parent time. -/
def singWind (b : AssayBounds.Proxy) : Stream :=
  fun z => HarmonicTransfer.Slot.singFieldR z.1 (b z.1) z.2

abbrev Fee := PressureLaw.cost
abbrev D (s : Scene) (t : 𝓡) := s.depth t ^ (1.3 : ℝ)

open Classical in
/-- Allowance; larger on active tags. -/
def rent (t : 𝓡) : ℝ :=
  if PressureLaw.Active t then PressureLaw.peak 0.60001 else (Fee 590)⁻¹

def out (M : Stream) (t : 𝓡) := Repinning.send (fun y => emit M (t, y))
def inlet (M : Stream) (t : 𝓡) := Repinning.receive t (fun y => emit M (t, y))

variable (s : Scene) (Y : Places)

def Coarse (M : Stream) : Prop :=
  ∀ t ∈ s.aft, ∀ y ∉ region s.g.toDesk Y t,
    ‖emit M (t, y)‖ ≤ Fee 882

structure Clear (M : Stream) (b : AssayBounds.Proxy) (m : ℝ) : Prop where
  away : ∀ t ∈ s.aft, ‖out M t‖ ≤ Fee 553 * m ⊔ rent t
  toward : ∀ t ∈ cavity, ‖inlet M t - b t‖ ≤ rent t

def Washed (M : Stream) : Prop :=
  ∀ t ∈ Icc s.pivot tailI, D s t * ‖out M t‖ ≤ Fee 553

def Receipt (i : Invitation) (P : Stream → Prop) : Prop :=
  ∀ {ζ M}, ζ ∈ Icc 0 (Fee 899)⁻¹ → i.Price s ζ M → Coarse s Y M ∧ P M

def wind : Invitation → Stream
  | .curb w | .air w | .known _ w => w
  | _ => 0

/-- One proxy wind describes both phases of the invitation
(including both agreements at pivot). -/
structure Faces (i : Invitation) : Prop where
  front (t y) : t ≤ s.pivot → wind i (t, y) = i.front (t, y)
  back (t y) : s.pivot ≤ t → wind i (t, y) = i.back (t, y)

/-- Valid invitation with receipt upon payment. -/
structure Serves (i : Invitation) (P : Stream → Prop) : Prop where
  valid : i.Valid s
  faces : Faces s i
  receipt : Receipt s Y i P

end

/-! ## Driving the speaker -/

variable [p : Params] [Width] [Instrument]

def speaker (u : U) : AssayBounds.Proxy :=
  fun t => beta u (Hyper.mk (reprSeq (Age.C.up t)))

theorem speaker_add (u v : U) : speaker (u + v) = speaker u + speaker v := by
  ext t
  simp [speaker]

theorem speaker_smul (c : 𝓡) (u : U) : speaker (c • u) = c • speaker u := by
  ext t
  simp [speaker]

variable [Launch]

/-- The speaker descends the satin response to slot time, with no
restart required at activation; trace identity on any moderate clock. -/
private theorem traces_speaker_unit {u : U} (hu : ‖u‖ ≤ 1) :
    ∃ f, Regular f ∧ speaker u = f ∘ Age.C.up ∧
      (∀ {t : Hyper ℝ}, t.Moderate → speaker u t.col = beta u (Age.up t)) ∧
      ∀ t, JetBound {v | ‖v‖ ≤ Real.exp (-p.S 203)} f t (Fee 548) := by
  obtain ⟨f, r, tr, j⟩ := Launch.satin u hu
  have h : speaker u = f ∘ Age.C.up := by
    funext t
    have tt := Hyper.projectsTo_mk.mpr (represents_reprSeq (Age.C.up t))
    rw [speaker, tr _ tt.moderate, tt.col]
    rfl
  refine ⟨_, r, h, ?_, j⟩
  intro t ht
  have tt := Age.projectsTo_up (t := t) ht.rep
  rw [tr _ tt.moderate, tt.col, h]
  rfl

theorem plays_speaker [HarmonicTransfer.FarApart] {u : U} (hu : ‖u‖ ≤ 1) :
    LocalProgram.Play (speaker u) (Fee 548) := by
  obtain ⟨f, r, h, -, j⟩ := traces_speaker_unit hu
  rw [h]
  constructor
  · unfold Fee PressureLaw.cost; positivity
  · unfold Age.C.up IV.Age.Clock.up
    fun_prop
  · exact fun t _ => (j _).norm
  · intro s _ t _
    apply le_trans (r.lip_of_cjet isOpen_univ (by simp)
      (Real.exp_pos (-p.S 203)) (A := Fee 548) (fun z _ =>
        (j z).mono_set (fun _ hx => mem_closedBall_zero_iff.mp hx)))
    unfold Age.C.up IV.Age.Clock.up
    rw [← sub_mul, sub_sub_sub_cancel_right, norm_mul]
    trop

theorem speaker_trace (u : U) {t : Hyper ℝ} (ht : t.Moderate) :
    speaker u t.col = beta u (Age.up t) := by
  have v : ‖cpowN (-(Real.log ‖u‖)) • u‖ ≤ 1 := by trop [Real.le_exp_log ‖u‖]
  obtain ⟨_, _, _, tr, _⟩ := traces_speaker_unit v
  have h := tr ht
  rw [speaker_smul, Pi.smul_apply, map_smul, MCad.smul_apply] at h
  exact smul_right_injective _ (cpowN_pos _).ne' h

theorem ni_speaker [Priced] : NearlyInternal (Function.uncurry speaker) := by
  obtain ⟨f, h⟩ := ni_beta
  refine ⟨fun i p => f i p.1 (Age.R.up i p.2), ?_⟩
  rintro x ⟨u, t⟩ _ xr
  have h₁ := Rep.atMk (h trivial xr.fst) (fun i => Age.R.up i (x i).2)
  have h₂ := Hyper.projectsTo_mk.mpr xr.snd
  rw [← Age.up_mk, ← speaker_trace u h₂.moderate, h₂.col] at h₁
  exact h₁

end StableCascade.PressureCalendar

end

end OAI.MathematicalPhysics.NavierStokes
