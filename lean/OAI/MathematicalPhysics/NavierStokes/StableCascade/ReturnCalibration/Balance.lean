module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.DiagnosticRightInverse
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField HarmonicTransfer Ports TwoRegionControl Repinning Set
open scoped FastCol

variable [Scale] [p : Params]
variable [Width]

/-! ## Minted columns and ticket addresses

Coins: launch assignment completing each response column.
Ultimately the redeeming columns will work in Main with these
very launches minted for them.
A ticket combines aperture and launch. This is the space we step in.
-/

section

abbrev Ignition := DCol (fun i => (Width.panel i).Z → ℝ)

abbrev Address := Pack × Ignition

/-- Chosen address after RC. Does not include sheet data,
the command book, or weather at the packet reset.
Sets the pose and z launch. -/
class Home where
  address : Address

variable [Coupon]

class Coins where
  ideal : Ignition
  bid : Coupon.Code → Ignition

variable [Coins]

abbrev origin : Address := (Coupon.ideal, Coins.ideal)

abbrev column (c : Coupon.Code) : Address := (Coupon.bid c, Coins.bid c)

/-- Candidate ticket footprint. Need not itself be calibrated. -/
structure Ready (x : Address) : Prop where
  pack : Stamp x.1
  z : ‖x.2 - Coins.ideal‖ ≤ error 971

/-- Move in one solver direction. -/
def shift (x : Address) (c : Coupon.Code) (s : 𝓡) : Address :=
  x + s • column c

class SmallCoins : Prop where
  ideal : ‖Coins.ideal‖ < 1
  bid (c : Coupon.Code) : ‖Coins.bid c‖ < 1

class HomeReady [Home] : Prop where
  ready : Ready Home.address

lemma Ready.faint [SmallCoins]
    {x : Address} (hx : Ready x) : ‖x.2‖ < 1 := by
  have hz : ‖x.2 - Coins.ideal‖ < 1 :=
    hx.z.trans_lt (Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg (p.B_pos _) (neg_neg_of_pos (p.S_pos _))))
  rw [← sub_add_cancel x.2 Coins.ideal]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt hz SmallCoins.ideal)

lemma Ready.start [Pillar] : Ready origin := by
  refine ⟨Pillar.stamp, ?_⟩
  change ‖Coins.ideal - Coins.ideal‖ ≤ _
  rw [sub_self, norm_zero]
  exact (Real.exp_pos _).le

variable [Pillar] [SmallCoins] [FarApart] {x : Address} {s : 𝓡}

lemma Ready.extend (hx : Ready x) (c : Coupon.Code) (hs : ‖s‖ ≤ first) :
    Ready (shift x c s) := by
  refine ⟨Pillar.admit c hx.pack hs, ?_⟩
  change ‖x.2 + s • Coins.bid c - Coins.ideal‖ ≤ _
  rw [add_sub_right_comm]
  trop [hx.z, hs, (SmallCoins.bid c).le]

lemma Ready.along (hx : Ready x) (c : Coupon.Code) (hs : ‖s‖ ≤ first)
    {a} (ha : a ∈ Icc (0 : 𝓡) 1) :
    Ready (shift x c (a * s)) := by
  apply hx.extend
  rw [norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hs
  simpa using norm_mono ha.1 ha.2

end

/-! ## Accounting for Main -/

/-- Test through the last generation used before freezing. -/
def check : Set 𝓡 := Icc 0 (Slot.phi^[Ex.depth] 0)

/-- Port history matching on the checked times. -/
structure Agrees (a b : Pair) : Prop where
  left : EqOn a.1 b.1 check
  right : EqOn a.2 b.2 check

variable [Coupon]

/-- Error bill has an affordable extension. -/
def Cost (a : Pair) (δ : ℝ) : Prop :=
  ∃ e, Agrees a e ∧ Tender Coupon.dial e δ

/-- Main source. -/
class MainWind where
  get : Address → Wind

open Coupon

variable [Return.Baseline]

structure Loss (b : Bill) (δ : ℝ) : Prop where
  cost : Cost (funds b) δ
  small : Repinning.Small b.2.2 δ

variable [MainWind]

def movement [Coins] (x : Address) (c : Code) (s : 𝓡) : Bill :=
  emit (MainWind.get (shift x c s)) - emit (MainWind.get x) - s • emit (estimate c)

/-- Main forecast. These are key column tests. -/
class Control [Coins] : Prop where
  start : Loss (emit (MainWind.get origin) - emit forecast) first
  move {x : Address} {s : 𝓡} (c : Code) :
    Ready x → ‖s‖ ≤ first →
    Loss (movement x c s) (‖s‖ * error 973)

variable [Repinning.Base]

def due (x : Address) : Bill :=
  emit (MainWind.get x) - emit Base.source - request x.1

/-- Measured clip (relative to the Paper II data).
Thus cancels the explicit clip debit in `request` — what remains
reads the Main emission and the aperture history. -/
def readout (x : Address) : Clip :=
  (due x).2.2 + x.1.clip

/-- Main relative residual. -/
def balance (x : Address) : Pair :=
  funds (due x)

variable [Coins]

/-- State with an anchor clip. Importantly the pin is exact
(where it is required), but it is that of the *anchor*, not
necessarily the readout. -/
structure Held (x : Address) (c : Clip) (r : ℝ) : Prop where
  ready : Ready x
  fit : Fit c
  anchor : x.1.r = Base.repin c
  drift : Repinning.Small (readout x - c) r

/-- Fixed clip for booking. Chosen *after* first maneuver.
This clip need never be made more accurate. -/
class Evening where
  stored : Clip

variable [Evening]

/-- Target diagnostic accuracy for fixed booking. -/
abbrev slack := vt (-0.989)

/-- Gate eligibility footprint. -/
abbrev Bookable (x : Address) : Prop :=
  Held x Evening.stored slack

/-- Conclusion of first maneuver, input to second. -/
class Sunset : Prop where
  record : ∃ x, Ready x ∧ Evening.stored = readout x
  launch : ∃ x, Bookable x ∧ Cost (balance x) parkLimit

/-! ## With Minus at the fixed booking -/

/-- Additional source: minus chamber tied in for the **given** ticket. -/
class MinusWind where
  get : Address → Wind

/-- Initial price of Minus. -/
abbrev secondRate := vt (-0.991)

/-- Final price target. -/
abbrev finalBill := (tier 1004)⁻¹

variable [MinusWind]

def extra (x : Address) : Pair :=
  funds (emit (MinusWind.get x))

def account (x : Address) : Pair := balance x + extra x

/-- Smallness and variation of minus chamber emission. -/
class Renewal : Prop where
  abs {x : Address} :
    Bookable x → Cost (extra x) secondRate
  move {x y : Address} {δ : ℝ} :
    Bookable x → Bookable y → 0 < δ →
    Repinning.Small (readout y - readout x) δ →
    Cost (extra y - extra x) (vt (-0.02) * δ)

/-- Conclusion of second maneuver. -/
class Daybreak [Home] : Prop where
  held : Bookable Home.address
  accurate : Cost (account Home.address) finalBill

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
