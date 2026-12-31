module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Profile
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Moors
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.RidingAtPoseIdentity
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

open Analysis.AsymptoticField RegularStages PortObservation Ball FrameRegistration Set
open scoped FastCol DelayedFeedback.FastGL

variable [Scale] [Params] [Width] [Tests.Instrument]

/-! ## Pose formulas on sweeps -/

namespace Ball.Case

variable [Width.Poly]

/-- Clamped-drive pose offset. -/
def offset (c : Case BPort) : Offset.X :=
  Tests.offset (c.x - Tests.embed (Tests.extract c.k))

def poseIn (c : Case BPort) : Input.X :=
  (c.k, c.d, c.j, c.offset)

lemma scalar [Tests.Cuts] [Tests.Weight]
    [Beacon] [Registry] [Tests.Insertion] (c : Case BPort) :
    (Beacon.beat c.k).sigma + c.offset.1 = (Tests.offset c.x).1 := by
  rw [offset, map_sub]
  change _ + ((Tests.offset c.x).1 - (Tests.offset (Tests.embed (Tests.extract c.k))).1) = _
  rw [Tests.Insertion.scalar, add_sub_cancel]

end Ball.Case

variable [Activation.Screens]
  [FrameRegistration.Ops] [AmbientField.StageMaps] [CascadeTransport.Express] [CascadeTransport.Fleet]
  [CapsuleExposure.Gates] [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]

section
variable {m : Mode} {f : Film}

lemma RegularStages.Quiet.poseIn (hq : RegularStages.Quiet f)
    (hv : Valid m f) : f.poseIn.val = 0 := by
  have ho : f.offset.val = Tests.offset f.x.val := (Arrow.At.val hv.offset).symm
  change (f.k.val, f.d.val, f.j.val, f.offset.val) = _
  rw [hq.k, hq.d, hq.j, ho, hq.x, map_zero]
  rfl

lemma RegularStages.Quiet.pose [Score] [Stage] (hq : RegularStages.Quiet f) (hv : Valid m f) :
    f.pose.val = rest Score.H Score.J := by
  rw [← Arrow.At.val hv.pose, hq.poseIn hv, Stage.zero]

variable [Width.Poly] {c : Case BPort}

namespace AssayBounds

lemma Sweep.frame (h : Sweep c f) (hq : RegularStages.Quiet f) (hv : Valid m f) :
    f.pose.vel = Ops.pose.push 0 c.poseIn := by
  have ho : f.offset.vel = Tests.offset f.x.vel := (Arrow.At.vel hv.offset).symm
  have e : f.poseIn.vel = c.poseIn := by
    change (f.k.vel, f.d.vel, f.j.vel, f.offset.vel) = _
    rw [h.k, h.d, h.j, ho, h.x]
    rfl
  rw [← Arrow.At.vel hv.pose, hq.poseIn hv, e]

lemma Sweep.look [Score] [Beacon] [Registry] [TangentLaw]
    (h : Sweep c f) (hq : RegularStages.Quiet f) (hv : Valid m f) (t : Tm) :
    look f.pose.vel t = Mask.bundle t (Tangent.gear c.poseIn t) := by
  rw [h.frame hq hv, TangentLaw.look]

end AssayBounds

end

namespace AssayBounds

variable [District] [Sea]

/-!
## Main invoice

Green slot receipt interface. Gives all assay prices on pure probes
for the Main response, specified by requiring a dotted witness at
every sharp input (see OnReed). This invoice only concerns the Main
chamber itself: through writing and through the burn.
-/

/-- Base tape credentials: exposures plus the dark-weight aperture cost. -/
structure Photographed [Tests.Weight] (b b' : Tape) : Prop where
  exposure : Exposure b b'
  dark : ∀ t ∈ Tests.I, Tests.cut ≤ t →
    Aperture (b t) shell (stepFee 540 / (shadow * Tests.G t))

variable [Tests.Weight]

class Invoice [Score] [Tests.Cuts] [Anchor] : Prop where
  post {m f T} :
    Valid m f → Green m f.head.val → OnReed m f T →
    Moored T f.meter.val ∧
    Sep (SmTime.trace f.main.val) (FrameRegistration.stepFee 898.8) ∧
    ∃ b', Clocked T b' ∧ Photographed (SmTime.trace f.main.val) b'

/-!
## Ledger

At a sharp-qualified play (Green). The ledger gives claims on the
velocity reports needed to read off the sharp slot estimates by the
Beam formula. For ordinary columns we use `Take`, with award for U,
a switched fare on K and deep J inputs, and a clock offset in the R
column. For the K column there is the additional primitive cancellation
claim. For special sweeps there is exact vanishing up to the left of the
test interval and the weighted outward fee on that interval.
-/

variable [Width.Poly]

/-- Column fare for main velocity variation. Outward allowance tightens for
deep J. Inward allowance relaxes for K, but with primitive cancellation. -/
def fare (l : Kind) : Fare :=
  { collected with
    outer := l.jFee
    inner := match l with
      | .K => Ball.gain
      | _ => collected.inner }

/-- Main velocity report variation. -/
abbrev back (f : Film) : Tape := SmTime.trace f.main.vel

/-- Other report variation. -/
abbrev sidecar (f : Film) : Tape := SmTime.trace f.other.vel

abbrev Row := Case BPort

section
variable [Beacon] [Registry]

/-- Main claims in the Ledger (clock part only on the velocity). -/
structure MainBill (c : Row) (B b' : Tape) : Prop where
  pay {l} : Column purse c l → ∃ C : Tape,
    EqOn C 0 cavityᶜ ∧
    (∀ t ∈ cavity, C t = lag c.d t • b' t) ∧
    Take (fare l) (B - C) (award c.u) ∧
    (l = .K → Debt (B - C) (Registry.h c.k) collected.inner)
  glow : Special purse c → Glow Tests.G B collected.outer

/-- Claims for sweeps through a qualified play (`Sweep c f`). -/
structure Ledger (c : Row) (f : Film) (b' : Tape) : Prop
    extends MainBill c (back f) b' where
  photo : Photographed (SmTime.trace f.main.val) b'
  side {l} : Column purse c l → ∀ t ∈ Age.life, ‖outside (sidecar f) t‖ ≤ collected.inner
  blank : Special purse c →
    EqOn (back f) 0 (Ico 0 Tests.left) ∧ sidecar f = 0
  issue : Mega purse c → ‖f.issue.vel.1‖ ≤ purse

/-- Sharp-qualified plays provide the ledger on clamped sweep tangents. -/
class Receipted : Prop where
  post {m f c} : Valid m f → Green m f.head.val → Sweep c f → ∃ b', Ledger c f b'

end

/-!
## Sharp packets, trip charges and clear lenses

Payable on the Green district, on clamped probes through Mega (including
unsuppressed packets). Used to certify passive price bounds for the
aperture analyses, as well as for computing in ball norms.
The `Sep` tests are on the Main velocity report in **fixed** intrinsic
coordinates (same for its variation), and the `Sunny` claims on the
**input** to each of those legs, so they apply without reference to who is riding.
-/

open PressureLaw (cost)

variable [PacketTravel.Direct] [PacketTravel.Reservation]

structure Porch (f : Film) : Prop where
  pose : ‖f.pose.vel‖ ≤ PressureLaw.cost 695
  sea : Sep (SmTime.trace f.main.val) (PressureLaw.cost 898.8)
  sep : Sep (SmTime.trace f.main.vel) (PressureLaw.cost 898.8)
  air0 : CascadeTransport.Sunny (.late _) f.air0
  air1 : CascadeTransport.Sunny (.late _) f.air1
  air2 : CascadeTransport.Sunny (.late _) f.air2
  land : ‖f.land.vel‖ ≤ cargo 6.2

class Admission : Prop where
  porch {m f} {c : Ball.Case BPort} :
    Valid m f → Green m f.head.val → Sweep c f → Ball.Mega purse c → Porch f

variable [Admission] [Tests.Meter] [Running]

lemma porch_tape {p : Fixture} (hp : p.Good) (hg : Green p.mode p.head)
    {c : Ball.Case BPort} (hc : Ball.Mega purse c) : Porch (p.tape c) :=
  Admission.porch (hp.valid c) (by rw [hp.head]; exact hg) (hp.case c) hc

end StableCascade.AssayBounds

/-!
## Primitive bill on the irregular payment mask
-/

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField Set PortObservation Ball PressureFeedback
open scoped FastCol

variable [Scale] [Params]

lemma toll_le_height {cost tag : ℝ} (hc : 0 ≤ cost)
    (hp : tag ≤ cost * PressureLaw.peak 0.65)
    {t : Hyper ℝ} (ht : t.Slow) :
    toll cost tag t ≤ cost * height own t.col := by
  have h := le_mul_of_one_le_right hc (one_le_height own t.col)
  unfold toll
  split
  case isTrue hi =>
    refine max_le h ?_
    rw [height_of_mem (m := own) ⟨ht.norm_col, hi⟩]
    exact hp
  case isFalse => exact h

/-- The tag allowance doesn't increase integrated cost. -/
lemma toll_iiLe [HarmonicTransfer.FarApart] {cost tag : ℝ} (hc : 0 ≤ cost)
    (hp : tag ≤ cost * PressureLaw.peak 0.65) {Y : FrameRegistration.Fields}
    (h : ∀ t ∈ cavity, ‖Y t‖ ≤ toll cost tag t) :
    MCad.IILe 1 Age.last Y cost := by
  apply dust_own.iiLe_slow Hyper.slow_one Age.slow_last hc
  intro t ht
  rw [uIoo_of_le Age.good.one_lt_last.le] at ht
  exact (h t ⟨ht.1.le, ht.2⟩).trans <| toll_le_height hc hp
    (Age.slow_of_life ⟨zero_le_one.trans ht.1.le, ht.2⟩)

/-- Adding the remainder from regular-price probes doesn't spoil the primitive gain. -/
lemma Debt.add_take [HarmonicTransfer.FarApart] [Sea] {Y Z k}
    (h : Debt Y k collected.inner) (rest : Take collected Z) :
    Debt (Y + Z) k collected.inner := by
  unfold Debt
  rw [map_add, add_right_comm]
  exact MCad.IILe.add h (toll_iiLe (by trop []) (by trop []) rest.inside_le)

omit [Params] in
private lemma on_duration {t} (ht : t ∈ uIcc 1 Age.last) :
    t.col ∈ duration := by
  have h := Hyper.slow_one.moderate.col_mem_uIcc Age.projectsTo_last.moderate ht
  rw [Hyper.col_one, Age.projectsTo_last.col, uIcc_of_le Age.C.good.one_lt_last.le] at h
  exact ⟨zero_le_one.trans h.1, h.2⟩

lemma model_trace {b} (hb : Regular b) : MCad.Traces (model b) b (uIcc 1 Age.last) :=
  (MCad.traces_ofCurve (hb.ni.mono (subset_univ _))).mono fun _ ht =>
    ⟨Hyper.slow_one.moderate.of_mem_uIcc Age.slow_last.moderate ht,
      Icc_subset_uIcc (on_duration ht)⟩

lemma model_ii {b} (hb : Regular b) {t} (ht : t ∈ uIcc 1 Age.last) :
    MCad.ii (1 : Hyper ℝ).col t.col (model b) = intervalIntegral (1 : Hyper ℝ).col t.col b :=
  let h := Hyper.slow_one.moderate
  ((model_trace hb).mono (uIcc_subset_uIcc_left ht)).ii_eq_intervalIntegral h
    (h.of_mem_uIcc Age.slow_last.moderate ht)

lemma Ticket.ii {l r a b} (h : Ticket l r a b) :
    MCad.IILe 1 Age.last (a - model b) voucher := by
  intro t ht
  rw [map_sub, model_ii h.fine.reg ht]
  exact h.match_intervalIntegral _ (on_duration left_mem_uIcc) _ (on_duration ht)

/-- Replace the field against which Debt is charged by the actual input. -/
lemma Debt.actual [FrameRegistration.Score] [PortObservation.Sharp]
    {Y} [HarmonicTransfer.FarApart] {l r a b}
    (h : Debt Y (model b) posted.inner) (ticket : Ticket l r a b) :
    Debt Y a collected.inner := by
  have extra := Sharp.transfer _ ticket.ii
  unfold Debt at *
  rw [← add_sub_cancel_left (down (model b)) (down a)]
  rw [add_sub_assoc, ← add_assoc, ← map_sub]
  exact (h.mono (by trop [])).add (extra.mono (by trop []))

end StableCascade.AssayBounds

end

end OAI.MathematicalPhysics.NavierStokes
