module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Router
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Prelude: mixed readings at trial settings

For a family of readouts over

* trial inputs (the prompt),
* stress parameter (the archive disk),
* other variables (e.g., time),

with analytic dependence on the first two and joint regularity in
the last two, we mix: take value at zero stress plus first variation
times τ. We retain the regularity, analyticity in trial inputs, and
individual derivative estimates in the other variables. Indeed
τ is small enough to offset the cost of differentiation in stress.

For two-way matching (Paper II A17) and for further estimates
(late speed readings). See `Gauge` for uses and exact matches with
actual flow fields.
-/

@[expose] public noncomputable section
namespace HarmonicTransfer

open Analysis.AsymptoticField Slot ChamberSolution ThroughLayer Set
open scoped FastCol FastPack

variable [Scale] [par : Params]

namespace JoinedLayer.Gauge

/-! ### Algebra -/

section

variable [Stress]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem mix_congr {f g : 𝓡 → Y} (e : EqOn f g disk) : mix f = mix g := by
  have d : dirDerivWithin univ 1 f 0 = dirDerivWithin univ 1 g 0 :=
    cds_congr_nhds ((open_disk.isOpen.eventually_mem zero_mem_disk).mono e) [1]
  rw [mix, mix, d, e zero_mem_disk]

theorem mix_const (c : Y) : mix (fun _ => c) = c := by
  rw [mix, dirDerivWithin_const, smul_zero, add_zero]

variable {Y₀ : ℕ → Type} [Model Y Y₀]

theorem mix_plus {f g : 𝓡 → Y} (hf : RegularAt f 0) (hg : RegularAt g 0) :
    mix (fun σ => f σ + g σ) = mix f + mix g := by
  rw [mix, mix, mix, hf.cdr.dirDerivWithin_add hg.cdr, smul_add, add_add_add_comm]

theorem mix_scale {f : 𝓡 → Y} (hf : RegularAt f 0) (a : 𝓡) :
    mix (fun σ => a • f σ) = a • mix f := by
  rw [mix, mix, hf.cdr.dirDerivWithin_const_smul, smul_add, smul_comm tau]

end

/-!
### Combining archive readings
-/

variable [Capacity]

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Readouts with regularity and analytic dependence through trials of the archive. -/
structure Clear (f : Prompt → 𝓡 → X → Y) (I : Set X) : Prop where
  isOpen : IsOpen I
  reg : ∀ p ∈ promptSet, RegularOn (Function.uncurry (f p)) (disk ×ˢ I)
  rig : ∀ s ∈ I, RigOn (fun z => f z.1 z.2 s) (promptSet ×ˢ disk)

/-- Mixed readout of a family. -/
def play [Stress] (f : Prompt → 𝓡 → X → Y) (p : Prompt) (s : X) : Y := mix fun σ => f p σ s

namespace Clear

attribute [local instance] ModelVectorSpace.ultraDist

variable {f : Prompt → 𝓡 → X → Y} {I : Set X} {p : Prompt} {s : X}

theorem slice (h : Clear f I) (hp : p.OK) (hs : s ∈ I) :
    RegularAt (fun σ => f p σ s) 0 :=
  ((h.reg _ hp).holdRight hs).regAt (open_disk.isOpen.mem_nhds zero_mem_disk)

theorem at_stress (h : Clear f I) (hp : p.OK) {σ} (hσ : σ ∈ disk) :
    RegularOn (f p σ) I :=
  (h.reg _ hp).holdLeft hσ

theorem variation (h : Clear f I) (hp : p.OK) :
    RegularOn (fun t => dirDerivWithin univ 1 (fun σ => f p σ t) 0) I :=
  ((h.reg _ hp).sliceCds_left_prod open_disk.isOpen [1]).holdLeft zero_mem_disk

variable [Stress] [ModelVectorSpace Y Y₀]

/-- Mixed family is regular. -/
theorem plays (h : Clear f I) (hp : p.OK) : RegularOn (play f p) I :=
  (h.at_stress hp zero_mem_disk).add ((RegularOn.const tau).smul (h.variation hp))

/-- Analytic dependence on prompt is preserved by mixing. -/
theorem plays_rig (h : Clear f I) (hs : s ∈ I) : RigOn (fun p => play f p s) promptSet := by
  intro q d hq
  have r σ (k : σ ∈ disk) : Disc (fun z => f (q z) σ s) :=
    h.rig s hs (d.prodMk (.const σ)) fun z hz => ⟨hq z hz, k⟩
  refine (r 0 zero_mem_disk).add ((Disc.const tau).smul ?_)
  exact Disc.cd (f := fun z σ => f (q z) σ s)
    ((open_disk.isOpen.eventually_mem zero_mem_disk).mono r)
    (fun z hz => h.slice (hq z hz) hs) 1

omit [Stress] in
/-- Stress derivative estimate (also on spatial/time derivatives). -/
theorem cds_vertical (h : Clear f I) (hp : p.OK) (hs : s ∈ I) (vs) {A}
    (b : ∀ σ ∈ disk, ‖cds univ vs (f p σ) s‖ ≤ A) :
    ‖dirDerivWithin univ 1 (fun σ => cds univ vs (f p σ) s) 0‖ ≤ A / sigWorking :=
  Disc.cds_vertical h.isOpen (Real.exp_pos _) (fun _ => h.at_stress hp)
    (fun x hx _ d hd => h.rig x hx ((Disc.const p).prodMk d)
      (fun z hz => ⟨hp, mem_ball_zero_iff.mp (hd z hz)⟩)) hs vs b

/-- Change from mixing. -/
theorem plays_var (h : Clear f I) (hp : p.OK) (hs : s ∈ I) {A}
    (b : ∀ σ ∈ disk, ‖f p σ s‖ ≤ A) :
    ‖play f p s - f p 0 s‖ ≤ ‖tau‖ * (A / sigWorking) := by
  rw [play, mix, add_sub_cancel_left, norm_smul]
  exact mul_le_mul_of_nonneg_left (h.cds_vertical hp hs [] b) (norm_nonneg _)

variable [ModelVectorSpace X X₀]

/-- Mixing commutes with derivatives in the other variables. -/
theorem plays_cds (h : Clear f I) (hp : p.OK) (hs : s ∈ I) (vs) :
    cds univ vs (play f p) s = mix (fun σ => cds univ vs (f p σ) s) := by
  have m := h.isOpen.mem_nhds hs
  have a := (h.at_stress hp zero_mem_disk).regAt m
  have b := (h.variation hp).regAt m
  have r := (h.reg _ hp).regAt ((open_disk.isOpen.prod h.isOpen).mem_nhds
    (x := (0, s)) ⟨zero_mem_disk, hs⟩)
  exact (a.cdr.cds_add (((RegularAt.const tau).smul b).cdr) vs).trans (congrArg (_ + ·)
    ((b.cdr.cds_const_smul tau vs).trans (congrArg (tau • ·) (r.cds_swap [1] vs).symm)))

variable [FarApart]

/-- Mixing does not worsen the estimate of a given derivative. -/
theorem cds_bound (h : Clear f I) (hp : p.OK) (hs : s ∈ I) (vs) {A}
    (b : ∀ σ ∈ disk, ‖cds univ vs (f p σ) s‖ ≤ A) :
    ‖cds univ vs (play f p) s‖ ≤ A := by
  rw [h.plays_cds hp hs, mix]
  refine um_add (b 0 zero_mem_disk) ?_
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (show ‖tau‖ ≤ sigWorking by trop [Stress.bound])
    (norm_nonneg _)).trans ((le_div_iff₀' (Real.exp_pos _)).mp (h.cds_vertical hp hs vs b))

/-- A jet estimate in the other variables is preserved by mixing. -/
theorem plays_jet (h : Clear f I) (hp : p.OK) (hs : s ∈ I) {P A}
    (b : ∀ σ ∈ disk, JetBound P (f p σ) s A) : JetBound P (play f p) s A :=
  ⟨(h.plays hp).regAt (h.isOpen.mem_nhds hs),
   fun vs hv => h.cds_bound hp hs vs fun σ hσ => (b σ hσ).bound vs hv⟩

end Clear

end

end JoinedLayer.Gauge

/-!
## Raw readings

For each prompt we can read the layer solution (the 'annals') at
any stress in the working disk, before mixing, and do the same for
the idle prompt (impulse ports off). We are after:

* **sharp** estimates on idle singular readings (A17.2);
* **change** estimates, from idle to the actual impulse trials, giving
  corrections in the A17 fixed point;
* exact **programming** for the idle regular reading with incident (A17.1).

Regular reading in child time, singular in parent time.

Below, `Gauge.Clear` controls families so that the prelude applies:
we'll get the needed estimates after mixing, with exact agreement for the combined velocity.
-/

variable [Capacity]

namespace Impulse
open Match

/-- Regular readout (child time). -/
def inhaleRaw [Annals] (p : Prompt) (σ s : 𝓡) : Col (VJet degree) :=
  inhale degree (phi s) ((Annals.layer p).b (phi s, σ))

/-- Singular readout (parent time). -/
def exhaleRaw [Annals] (p : Prompt) (σ s : 𝓡) : Col (VJet degree) :=
  exhale degree ((Annals.layer p).b (s, σ))

namespace Change

/-- Impulse correction to the regular reading. -/
def F [Annals] (p : Prompt) (σ s : 𝓡) : Col (VJet degree) :=
  if s ≤ onset then 0 else inhaleRaw p σ s - inhaleRaw p.idle σ s

/-- Impulse correction to the singular reading. -/
def G [Annals] (p : Prompt) (σ s : 𝓡) : Col (VJet degree) :=
  if s ≤ kick then 0 else exhaleRaw p σ s - exhaleRaw p.idle σ s

/-- Strengthens `ChangeOK` with uniform jet bound and family regularity.
The first derivative bound can be much stronger than would follow from
the jet bound at the rapid rate. -/
structure Sharp (f : Prompt → 𝓡 → 𝓡 → Col (VJet degree)) (first : 𝓡) (bound : ℝ) : Prop where
  clear : JoinedLayer.Gauge.Clear f collar
  early : ∀ p σ s, s ≤ first → f p σ s = 0
  jet : ∀ p ∈ promptSet, ∀ σ ∈ disk, ∀ s ∈ collar,
    JetBound (steps (rapid s)) (f p σ) s bound
  der : ∀ p ∈ promptSet, ∀ σ ∈ disk, ∀ s ∈ collar, ‖deriv (f p σ) s‖ ≤ scalePowerNorm 8

end Change
end Impulse

abbrev Readout.heardRate (s : 𝓡) : ℝ :=
  if s ≤ onset then Match.emitRate else rhoS s

namespace JoinedLayer

section
open Impulse
variable [Annals]

/-- Sharp estimates for singular readings (idle); plus zero-stress
exterior price for all valid prompts. -/
class SharpLaw : Prop where
  clear : Gauge.Clear (fun p => exhaleRaw p.idle) hours
  exterior : ∀ p ∈ promptSet, ∀ s ∈ hours, ∀ x : AsymptoticVector3, 1 < ‖x‖ →
    ‖(Annals.layer p).b (s, 0) x‖ ≤ scalePowerNorm (-0.99)
  /-- Idle read price (from the exterior estimate). -/
  base : ∀ p ∈ promptSet, ∀ s ∈ hours, ‖exhaleRaw p.idle 0 s‖ ≤ scalePowerNorm (-0.83)
  change : ∀ p ∈ promptSet, ∀ s ∈ hours, onset ≤ s →
    ‖exhaleRaw p.idle 0 s - exhaleRaw p.idle 0 onset‖ ≤ scalePowerNorm (-1.83)
  jet : ∀ p ∈ promptSet, ∀ s ∈ hours, ∀ σ ∈ disk,
    JetBound (Match.steps (Readout.heardRate s)) (exhaleRaw p.idle σ) s (Real.exp (par.B 266))

/-- Change estimates (idle to impulse), and agreement with the actual
corrections throughout the time interval of the annals. -/
class ChangeLaw : Prop where
  regular : Change.Sharp Change.F onset (scalePowerNorm (-2.3))
  singular : Change.Sharp Change.G kick (scalePowerNorm (-1.7))
  agreeF : ∀ p ∈ promptSet, ∀ σ ∈ disk, ∀ s, phi s ∈ hours →
    Change.F p σ s = inhaleRaw p σ s - inhaleRaw p.idle σ s
  agreeG : ∀ p ∈ promptSet, ∀ σ ∈ disk, ∀ s ∈ hours,
    Change.G p σ s = exhaleRaw p σ s - exhaleRaw p.idle σ s

/-- Exact regular-port programming on the idle layer. -/
class IdleLaw [Program.Script] [Router] : Prop where
  agree {q : Both} : q ∈ bothSet → ∀ s ∈ Set.Icc 0 last, ∀ σ ∈ disk,
    inhaleRaw q.prompt.idle σ s +
    down (phi s) (q.2.slow.ret (phi s)) = Program.port q.1 s

end

/-! ## Sourcing

The joined layer and its commands agree with each phase solver at
the final dials, on their respective stages including overlaps.
-/

variable [Final]

section
variable [Passenger] [Tip.Rigging]

/-- Inputs to RT and Tip are valid, trim agreeing with the program. -/
class SeasonSet : Prop where
  valid : Final.season.Valid
  trim : Final.season.trim = Final.control.trim

variable [Page]

/-- RT piece at the final season. -/
class FromRT [BufferedCylinder.Signal] [Program.Percent] [BufferedCylinder.Tale] : Prop where
  shows : Shows rtStage (BufferedCylinder.Tale.layer Final.season)
    BufferedCylinder.command BufferedCylinder.gamma

/-- Tip piece at the final season. -/
class FromTip [Tip.Cmd] [Tip.Tale] : Prop where
  shows : Shows tipStage (Tip.Tale.layer Final.season)
    (fun t => VJet.ceval (Tip.Cmd.wave Final.season.trim t)) (fun _ => 1)

end

variable [Inner] [Router]

/-- Inputs to fold and archive, and dials, are valid. -/
class PromptSet : Prop where
  ok : Final.prompt.OK
  pair : Final.pair ∈ bothSet

variable [Page]

/-- Fold piece at the final prompt. -/
class FromFold [FoldingLayer.Cmd] [FoldingLayer.Tale] : Prop where
  shows : Shows foldStage (FoldingLayer.Tale.layer Final.prompt)
    FoldingLayer.velocity (fun _ => 1)

/-- Remaining piece at the final prompt. -/
class FromArchive [MovingLoop] [MovingLoop.Wind] [ChamberSolution.Annals] : Prop where
  shows : Shows ChamberSolution.hours (Annals.layer Final.prompt)
    (ChamberSolution.input Final.prompt) (fun _ => 1)

end HarmonicTransfer.JoinedLayer

end

end OAI.MathematicalPhysics.NavierStokes
