module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendLetter
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendLayout

/-!
# Single-lane sending

One `Letter` on a **single fibre**, with background datum and drive, gives
a final receipt `letterOut`. Also take readings (reports) at the gates:
reports of low remainder only. Both are analytic in powers (respecting plots)
and have cost at least a base fee, with frequency cap bounds.

* On early fibres, any reading point in such a report has an address,
  and likewise for the final receipt (then the address is simply the
  first physical label coordinate). Thus with fixed mask it sees at most
  one address coset of text.
* On both early and late fibres, final receipts preserve full tube
  localization of text, if at doubled gates the mask is also localized.
* Spinning the fast text, just as for an ideal flash, receipts have
  plot translations. Remainder reports give plots too (at fixed spacetime
  points!) and sharpen to the scan cap.

There are no small factors for fast text here; that's for downstream
pricing in the SenderProgram proof. The interest of such estimates for
actual hardware is expressed precisely in the last part of the kit.
Neither the implementation of reports nor allocation of gates is relevant
at this interface.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane

set_option autoImplicit false

open scoped Price

open Ep

variable [Epoch]

/-- Gate remainder modeled from single-fibre data. -/
abbrev Report := Letter → LF → HTrace → CTenF

/-- A fibre belonging to this sender (early = false, late = true). -/
structure Uses (k : Bool) (i : ℋ Fibre) : Prop where
  mem : Ev (i ∈ fibres)
  sender : Ev (i.sender = k)

/-- Cap at which actual nonlinear token chains replace supplier executions.
Also the largest cap for Lane estimates. -/
@[price_unfold] def ceiling : ℝ := m - 10*ε

/-- Base fee for reports and final output. -/
def fee (k : Bool) : ℝ := (Zone.send k).floor / 2

/-- Analytic disk at ordinary cap x. -/
structure Input (x : ℝ) (L : ℋ Letter) (f : ℋ LF) (d : ℋ HTrace) : Prop where
  range : e ≤ x ∧ x ≤ ceiling
  text : LetterBand flashTop L
  low : LetterBand x L
  lf : LFGood x 1.008 f
  drive : TraceOK x 0 d

structure InputPlot (L : ℋ (ℝ → Letter)) (f : ℋ (ℝ → LF)) (d : ℋ (ℝ → HTrace)) : Prop where
  ok (t : ℋ ℝ) (ht : K.Bd 0 t) : Input ceiling (L t) (f t) (d t)
  text (b : Bool) : K.Plots .arc (fun t => (L t).text b)
  mask : K.Plots .arc (fun t => (L t).mask)
  lf : lfView.Plot .arc f
  drive : K.TrPlots .arc d

/-- Same mask, texts agreeing on a scalar address coset. -/
structure Agree (a : ℋ ℝ) (L L' : ℋ Letter) : Prop where
  mask : Ev (L.mask = L'.mask)
  text (b : Bool) (z : ℋ (X 3)) :
    K.Bd (-r/2) (z 0 - a) → K.Negl (L.text b z - L'.text b z)

/-- Letter with texts localized at a single center. At doubled gates require
localization also of the mask. -/
structure Brief (i : ℋ Fibre) (Y : ℋ (X 3)) (L : ℋ Letter) : Prop where
  small : K.Bd (-z) Y
  text (b : Bool) (z : ℋ (X 3)) : ¬ K.Bd (-r/2) (z - Y) → K.Negl (L.text b z)
  mask (_ : Ev i.doubled) (z : ℋ (X 3)) : ¬ K.Bd (-r/2) (z - Y) → K.Negl (L.mask z)

/-- Slide test on label space. -/
def Reads (y : ℝ) (F : ℋ (X 3)) (δ : ℋ ℝ) (L : ℋ (ℝ → Letter)) : Prop :=
  ∀ V : ℋ (X 3), K.Fine y V → Ev (F ⬝ᵥ V = δ) →
    K.Plots .arc (fun t Y => (L t).text true (Y + t • V))

/-- Test where only the fast text varies, with fast cap. Its variation
is compensated by slides with any velocity pairing to `δ` against `F`.
We also require the analogous test with parameter frozen and `δ` zero,
i.e., translation tangentially to `F`. -/
structure Scan (y : ℝ) (F : ℋ (X 3)) (δ : ℋ ℝ)
    (L : ℋ (ℝ → Letter)) (f : ℋ LF) (d : ℋ HTrace) : Prop where
  range : e ≤ y ∧ y ≤ p
  ok (t : ℋ ℝ) (ht : K.Bd 0 t) : Input p (L t) f d
  fixed : Ev (∀ t, (L t).text false = (L 0).text false ∧ (L t).mask = (L 0).mask)
  bias : Glyph.Good y letterFloor ((L 0).text false)
  mask : Glyph.Good y letterFloor ((L 0).mask)
  lf : LFGood y 1.008 f
  drive : TraceOK y 0 d
  bd : K.Bd 0 F
  screen_pos : Ev (0 < test F)
  screen_lo : K.Lo 0 (test F)
  fine : K.Fine y δ
  reads : Reads y F δ L
  frozen (t : ℋ ℝ) (ht : K.Bd 0 t) : Reads y F 0 (fun _ => L t)

/-- Estimates on the final receipt. -/
structure ReceiptLaw (k : Bool) (i : ℋ Fibre) (n : ℋ ℤ) : Prop where
  safe {x : ℝ} {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace} (h : Input x L f d) :
    Safe (x - a) (fee k) (letterOut i L f n d)
  plot {L : ℋ (ℝ → Letter)} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → HTrace)}
      (h : InputPlot L f d) :
    K.TrPlots .arc (fun t => letterOut i (L t) (f t) n (d t))
  blank {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace} (h : Input p L f d)
      (h0 : Ev (L.text = 0)) :
    K.TrVanish (letterOut i L f n d)
  tube {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace} (h : Input p L f d)
      {Y : ℋ (X 3)} (hb : Brief i Y L)
      (w : ℋ (X 3)) (hw : ¬ K.Bd (-r/2) (H.val⁻¹ • w - Y)) (j : ℋ ℤ) :
    K.Negl (letterOut i L f n d j w)
  address (hk : k = false) {L L' : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace}
      (h : Input p L f d) (h' : Input p L' f d)
      (w : ℋ (X 3)) (ha : Agree (H.val⁻¹ * w 0) L L') (j : ℋ ℤ) :
    K.Negl (letterOut i L f n d j w - letterOut i L' f n d j w)
  scan {y : ℝ} {F : ℋ (X 3)} {δ : ℋ ℝ}
      {L : ℋ (ℝ → Letter)} {f : ℋ LF} {d : ℋ HTrace}
      (h : Scan y F δ L f d)
      (V : ℋ (X 3)) (hv : K.Fine (y - a) V) (he : Ev (F ⬝ᵥ (H.val⁻¹ • V) = δ))
      (j : ℋ ℤ) :
    K.Plots .arc (fun t w => letterOut i (L t) f n d j (w + t • V))

/-- Estimates on any remainders encountered at a gate cell. -/
structure ReportLaw (C : ℋ Cell) (k : Bool) (R : ℋ Report) : Prop where
  band {x : ℝ} {L : ℋ Letter} {f : ℋ LF} {d : ℋ HTrace} (h : Input x L f d) :
    (Cell.view C).Band 0 x (-fee k) (R L f d)
  plot {L : ℋ (ℝ → Letter)} {f : ℋ (ℝ → LF)} {d : ℋ (ℝ → HTrace)}
      (h : InputPlot L f d) :
    (Cell.view C).Plot .arc (fun t => R (L t) (f t) (d t))
  address (hk : k = false) (x : ℋ (X 4)) (hx : (Cell.view C).has x) :
    ∃ r : ℋ ℝ, ∀ L L' : ℋ Letter, ∀ f : ℋ LF, ∀ d : ℋ HTrace,
      Input p L f d → Input p L' f d → Agree r L L' →
      K.Negl (R L f d x - R L' f d x)
  scan {y : ℝ} {F : ℋ (X 3)} {δ : ℋ ℝ}
      {L : ℋ (ℝ → Letter)} {f : ℋ LF} {d : ℋ HTrace}
      (h : Scan y F δ L f d) :
    (Cell.view C).Plot .arc (fun t => R (L t) f d) ∧
    ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view C).Cap y (R (L t) f d)

/-- External drive for this sender. Zero for early. -/
def portDrive (k : Bool) (d : Cuts) (i : Fibre) (n : ℤ) : HTrace :=
  if k then d (.inr i.spout) n else 0

/-- Test on actual execution with possible cap gains. -/
structure SetUp (w : ℋ Witness) (k : Bool) (x : ℝ)
    (W : ℋ Witness) (f : ℋ LF) (d : ℋ Cuts) : Prop where
  range : ceiling ≤ x ∧ x ≤ 0.051
  stores : Stores W senderLayout w
  ok : PlantOK 0.051 W f d
  lf : LFGood x (0.01*b) f
  drive : k = true → Cuts.OK x 0 d

/-- Program all letters, with approximations once background and cuts
are also at the ceiling cap. -/
structure Staged (L : ℋ (Fibre → Letter)) (w : ℋ Witness) : Prop where
  cert : Cert senderLayout w

  report (C : ℋ Cell) (ok : Ev C.Ok) (k : Bool)
      (hz : Ev (C.zone = .send k)) (hg : Ev (∃ j, C.vertex = .gate j)) :
    ∃ i : ℋ Fibre, ∃ n : ℋ ℤ, ∃ R : ℋ Report,
      Uses k i ∧ ReportLaw C k R ∧
      ∀ W : ℋ Witness, ∀ f : ℋ LF, ∀ d : ℋ Cuts,
        SetUp w k ceiling W f d →
        (Cell.view C).Bd (-s)
          ((plantRun W f d).residue C - unC (R (L i) f (portDrive k d i n)))

  print {k : Bool} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
      (h : SetUp w k ceiling W f d) {i : ℋ Fibre} (hi : Uses k i) (n : ℋ ℤ) :
    K.TrPays s
      ((plantRun W f d).printInput k n i.gate - letterOut i (L i) f n (portDrive k d i n))

  cap_gate {k : Bool} {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
      (h : SetUp w k x W f d)
      (C : ℋ Cell) (ok : Ev C.Ok)
      (hz : Ev (C.zone = .send k)) (hg : Ev (∃ j, C.vertex = .gate j)) :
    (Cell.view C).Cap (max x (m+a)) ((plantRun W f d).residue C)

  cap_print {k : Bool} {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {d : ℋ Cuts}
      (h : SetUp w k x W f d) {i : ℋ Fibre} (hi : Uses k i) (n : ℋ ℤ) :
    Safe (max x (m+a) - a) 30 ((plantRun W f d).printInput k n i.gate)

/-- Single-fibre laws and their realization in parallel. Proved generically
as `kit` in LaneAPI.lean. -/
class Kit : Prop where
  receipt {k : Bool} {i : ℋ Fibre} (hi : Uses k i) (n : ℋ ℤ) : ReceiptLaw k i n
  program (L : ℋ (Fibre → Letter))
      (hb : ∀ i : ℋ Fibre, Ev (i ∈ fibres) → LetterBand flashTop (L i)) :
    ∃ w, Staged L w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane
