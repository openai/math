module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger
public import OAI.Analysis.AsymptoticField.MovingDomain
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.Analysis.AsymptoticField.Derivative
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-! # Through the station

Incident estimates used with reference and stationary motions.
Always omit the central singular region (when applicable).
The cost covers analytic trajectories with small valuation
displacements and the full sharp time width; no narrowing on a sharp
window to get differentiability, including of the exterior,
around each occupied point.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale] [p : Params]

open MovingDomain TwoRegionControl Slot
open Function (uncurry)
open HarmonicTransfer.Return (fee)

local notation "ST" => 𝓡 × AsymptoticVector3

/-- Cavity clearance zone. Includes all safe points at times of hours. -/
def region : Set ST :=
  {q | q.1 ∈ hours ∧ ‖q.2‖ ≤ 1 ∧ (1 ≤ q.1 → ‖rStar‖ ≤ ‖q.2 - center q.1‖)}

abbrev leeway := (Return.fee 268)⁻¹

theorem Safe.in_region [Return.Baseline] {t y} (s : Safe t y) (ht : t ∈ hours) :
    (t, y) ∈ region :=
  ⟨ht, s.here, fun h => s.cavity (.inr h)⟩

theorem region_open : IsOpen region := by
  have b := (IsUltrametricDist.isClosed_ball (0 : AsymptoticVector3) ‖rStar‖).isOpen_compl.preimage
    (show Continuous (fun q : ST => q.2 - center q.1) from continuous_snd.sub
      ((continuous_const.sub continuous_fst).smul continuous_const))
  refine (congrArg IsOpen ?_).mpr ((hours_open.preimage continuous_fst).inter
    (((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage continuous_snd).inter
     ((isOpen_Iio (a := 1)).preimage continuous_fst |>.union b)))
  ext q
  simp [region, imp_iff_not_or]

theorem region_move [FarApart] {t y v} (h : (t, y) ∈ region)
    (hv : ‖v‖ ≤ leeway) : (t, y + v) ∈ region := by
  refine ⟨h.1, um_add h.2.1 (hv.trans (by tfast)), fun ht => ?_⟩
  have k := h.2.2 ht
  have l : ‖v‖ < ‖rStar‖ := hv.trans_lt (by tfast)
  change ‖rStar‖ ≤ ‖y + v - center t‖
  rwa [add_sub_right_comm, um_add_eq_left (l.trans_le k)]

/-- At a cost P and spatial width w. -/
structure Temperate (S : Set ST) (r : 𝓡 → ℝ) (w : ℝ) (b : Wind) (P : ℝ) : Prop where
  reg : RegularOn (uncurry b) S
  jet : ∀ q ∈ S, JetBound {v | ‖v.1‖ ≤ r q.1 ∧ ‖v.2‖ ≤ w} (uncurry b) q P
  time : ∀ q ∈ S, ‖MovingDomain.dot (uncurry b) q‖ ≤ P

/-- Including spatial derivatives, along arcs starting at a point of S.
At all orders the inputs v are in the leeway ball. -/
structure Over (d : Dial) (S : Set ST) (B : ST → AsymptoticVector3) (P : ℝ) : Prop where
  reg : RegularOn B S
  fare {t y w} : (t, y) ∈ S → w ∈ d.width t →
    ∀ δ : 𝓡 → AsymptoticVector3, Fare δ leeway →
      ∀ vs : List AsymptoticVector3, (∀ v ∈ vs, ‖v‖ ≤ leeway) →
        Fare (fun z => cds univ vs (freeze B (t + z * w)) (y + δ z)) P

/-- Full incident estimates, including spatial harmonicity. -/
structure Fair (d : Dial) (S : Set ST) (b : Wind) (P : ℝ) : Prop
    extends Temperate S d.span leeway b P where
  over : Over d S (uncurry b) P
  wind : Over d S (MovingDomain.dot (uncurry b)) P
  div {t y} : (t, y) ∈ S → cdiv univ (b t) y = 0
  curl {t y} : (t, y) ∈ S → ccurl univ (b t) y = 0

/-! ## Pullback to motion ledgers -/

namespace Over

variable {d : Dial} {S : Set ST} {B : ST → AsymptoticVector3} {P : ℝ} {vs : List AsymptoticVector3}

/-- Pull back any spatial derivative to a motion ledger via the
arc estimate, priced through full ledger widths. Here the motion
must be moving within leeway on its test arcs. -/
theorem lineExtensionBound_cds {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {L : Ledger X} {Y}
    (h : Over d S B P) (pos : 0 ≤ P) (op : IsOpen S)
    (ok : L.OK) (width : ∀ t ∈ L.clock.dom, L.clock.width t ⊆ d.width t)
    (ni : NearlyInternalOn Y L.dom) (maps : MapsTo (fun p => (p.1, Y p)) L.dom S)
    (shift : ∀ {p v}, Ray L.sheet p v → Fare (fun z => Y (p + z • v) - Y p) leeway)
    (cost : ∀ v ∈ vs, ‖v‖ ≤ leeway) :
    LineExtensionBound L (fun p => cds univ vs (freeze B p.1) (Y p)) P := by
  have n : NearlyInternalOn (fun p => (p.1, Y p)) L.dom := NearlyInternalOn.id.fst.prod ni
  have niB := (h.reg.sliceCds_right_open op vs).ni.comp n maps
  refine LineExtensionBound.mk' pos niB ?_
  intro p v r
  have ht := ok.time r.mem
  have w : v.1 ∈ L.clock.width p.1 := by
    rcases r.dir with (ht' | hx) | rfl
    · exact ht'.2
    · exact hx.1.symm ▸ ok.clock.zero ht
    · exact ok.clock.zero ht
  exact (h.fare (maps r.mem) (width _ ht w) _ (shift r) vs cost).congr
    fun _ _ => by beta_reduce; rw [add_sub_cancel]; rfl

end Over

/-! ## Baseline profile -/

open Return

/-- Clip gaps, tested by the sup norm only on the measurement sets. -/
structure CloseClip [Baseline] (c c' : Clip) (δ : ℝ) : Prop where
  side : BreezeDist c.1 c'.1 δ
  parent : ∀ t ∈ parentTimes, ∀ y ∈ parentPad t, ‖c.2.1 t y - c'.2.1 t y‖ ≤ δ
  child : ∀ t ∈ childTimes, ∀ y ∈ childPad t, ‖c.2.2 t y - c'.2.2 t y‖ ≤ δ

/-- Pin cost. -/
abbrev hitch := fee 310.01

abbrev shave := (fee 270)⁻¹

variable [Base] [Baseline]

/-- Histories and estimates on occupied points in arbitrary dial. -/
structure Report (d : Dial) : Prop where
  reg : PathExtensionBound d.clock Base.regular (fee 299)
  model : PathExtensionBound d.clock Base.effective (fee 299)
  outgoing : PathExtensionBound d.clock Base.outgoing (fee 299)
  ambient {x} (hx : Cheap d x) : Fair d region x.ambient (fee 300)

/-- Histories, diagnostics and the price for re-pin. -/
class Profile : Prop where
  report {d : Dial} (hd : d.OK) : Report d
  mute : Mute Base.outgoing startup
  resident {d : Dial} (hd : d.OK) : Resident d 0 Base.source
  diagnostic : ∃ A, Small (emit Base.source).2.2 A
  small_reg {d : Dial} {h : Line} {A} : LineExtensionBound d.clock h A → Small (regClip h) A
  zero : Base.repin 0 = 0
  pin {d : Dial} (hd : d.OK) {c c' δ}
      (hc : Small c shave) (hc' : Small c' shave)
      (gap : CloseClip c c' δ) :
    PinFee d (Base.repin c - Base.repin c') (hitch * δ)

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
