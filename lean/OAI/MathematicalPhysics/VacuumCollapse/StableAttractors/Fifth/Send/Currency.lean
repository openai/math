module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantPrograms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlantSupplyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendBench
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendGlyph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Lane.Lane

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamLP
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthRefineBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

/-!
# Pricing lemmas for both senders

Toolbox for proving selective emission in `PostOffice`.

Main idea: telescope **down in cap**. `Matches` means errors small
through order s on our output cell. Respond to settings (LF, drives)
along a `Route`: approximate at each cap y through cost `gain k y`.
For a tree response at caps y down to some x, a `Meter` lets us
telescope to x: response differences pay a fixed price plus that gain
(by plots), and this suffices at these caps. So to match the response
at p with a target, it suffices to get sup error cost `due x` at
cap x. A `Mockup` also lets us telescope **from** an actual plant
run to the tree at p (`program_of_success`).

Prices needed at lower caps:

* `Solo`: single fast glyph (one-fast). Telescope to a cap just
  below the tint cap (shoulder or joint endpoint); extract the
  extra price twice, via vanishing of the linear coefficient.
* `Rect`, `Nested`: rectangle pricing/Taylor using separate arc plots.
* `Load`: array of beams reaching print; composing with the print
  operation to get a meter.
* `clash`: cross effect at print of separate single-beam inputs
  (`Parcel`s). Extracts a common price **four** times (again via
  vanishing linear coefficients).
* `Twin`: rectangle pricing for the fast factors in a clash at
  tint cap. Here approximation error (low settings and model-input
  replacements) already has the fourfold price, plus gain; differencing
  gets the extra price twice, enough. For model inputs the difference
  is computed by Taylor on fast inputs, then bias inputs, retaining
  precisely one mixed term. This is `Twin.evaluated`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false

open scoped Accelerate FastAdditive

open scoped Price

open Ep
open Lane (ceiling fee portDrive)

/-- Hardware and setup estimates. -/
class Vault [Epoch] : Prop where
  supply : SupplyKit
  extLF : ExtLFKit
  reg (x : ℝ) : lfView.Reg x

attribute [scoped instance] Vault.supply Vault.extLF

variable [Epoch]

/-! ## Ledger -/

/-- Bottom of the LF telescope. For the late sender, above the `Score`
cutoff. -/
def front : Bool → ℝ
  | false => e
  | true => 10*q

/-- Common fee in telescoping the solved readings. -/
def stamp (k : Bool) : ℝ := fee k / 2

/-- Enough payment at a given cap. -/
@[price_unfold] def due (x : ℝ) : ℝ := 6*theta + s*x

def loss : Bool → ℝ
  | false => b
  | true => b + 4*q*s

/-- Gain for dropping high background frequencies. -/
def gain (k : Bool) (x : ℝ) : ℝ := s*x - loss k

/-- Gain to the very-low setting of the ideal calculation. -/
@[price_unfold] def rebate : ℝ := 0.20*s*z

/-- Cost for an output with LF sufficiently quiet, with room to inflate
to a valid input in the last interaction (print). -/
@[price_unfold] def face (k : Bool) : ℝ := outputPrice k - 2100

section
variable [Ladder]

theorem rebate_pos : 0 < rebate := by price

theorem front_bounds (k : Bool) : e ≤ front k ∧ front k ≤ p := by
  cases k <;> rw [front] <;> price

theorem stamp_fee (k : Bool) : stamp k + 100 ≤ fee k ∧ 100 ≤ stamp k := by
  cases k <;> simp only [stamp, fee, Zone.floor] <;> price

theorem stamp_due (k : Bool) : due (front k) ≤ stamp k := by
  cases k <;> simp only [stamp, fee, Zone.floor, front] <;> price

theorem face_margin (k : Bool) : fee k ≤ face k := by
  cases k <;> simp only [face, outputPrice, inputPrice, fee, Zone.floor] <;> price

theorem gain_due (k : Bool) (x : ℝ) : due x ≤ stamp k + gain k x := by
  cases k <;> simp only [stamp, fee, Zone.floor, gain, loss] <;> price

theorem gain_mono (k : Bool) : Monotone (gain k) := by
  intro x y hxy
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (by price)) _

theorem gain_rebate (k : Bool) {x : ℝ} (hx : front k ≤ x) : rebate ≤ gain k x := by
  refine le_trans ?_ (gain_mono k hx)
  cases k <;> simp only [gain, loss, front] <;> price only

theorem face_pos (k : Bool) : 0 < face k := by price [stamp_fee k, face_margin k]

theorem shoulders (c : Tint) :
    front c.sender ≤ c.shoulder ∧ c.shoulder ≤ c.joint ∧ c.joint < c.x := by
  cases c <;> simp only [front, Tint.sender, Tint.shoulder, Tint.joint, Tint.x, Tint.rf] <;> price

theorem shoulder_due (c : Tint) : due c.shoulder ≤ stamp c.sender + 2*c.extra := by
  cases c <;>
    simp only [stamp, fee, Zone.floor, Tint.extra, outputPrice, inputPrice, Tint.sender, Tint.price,
      Tint.shoulder, Tint.x, Tint.rf] <;> price

theorem joint_due (c : Tint) : due c.joint ≤ 4*face c.sender + 2*c.extra := by price

theorem both_due (c : Tint) : due c.x ≤ 4*face c.sender + 2*c.extra + rebate := by price

theorem extra_margin (c : Tint) : 2*face c.sender ≤ c.extra := by
  cases c <;> simp only [face, Tint.extra, outputPrice, inputPrice, Tint.sender, Tint.price, Tint.x] <;> price

theorem rebate_face (k : Bool) : rebate ≤ face k := by
  cases k <;> simp only [face, outputPrice, inputPrice] <;> price

theorem extra_pos (c : Tint) : 0 < c.extra := by
  price [face_pos c.sender, extra_margin c]

end

/-- Convenient `price only`, introducing ladder hypothesis. -/
scoped syntax &"pay" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| pay $[[$hs,*]]?) =>
      `(tactic| (have _ladder : Ladder := inferInstance; price only $[[$hs,*]]?))

/-! ## Matching fields at the target order -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Agreement to target accuracy on a cell. -/
def Matches (C : ℋ Cell) (f g : ℋ (X 4 → E)) : Prop :=
  (Cell.view C).Low root (-6*theta) (f - g)

variable {C : ℋ Cell} {f f' g g' : ℋ (X 4 → E)}

namespace Matches

theorem error (h : Matches C f g) : (Cell.view C).Low root (-6*theta) (f-g) := h

theorem of_eq (he : Ev (f = g)) : Matches C f g :=
  View.Low.zero.congr (he.mono fun h => (sub_eq_zero.mpr h).symm)

theorem refl : Matches C f f := .of_eq (.all rfl)

theorem symm (h : Matches C f g) : Matches C g f :=
  h.error.neg.congr (.all (neg_sub ..))

theorem adjust (h : Matches C f g) (he : Ev (f-g = f'-g')) : Matches C f' g' :=
  h.error.congr he

theorem trans (h : Matches C f g) (h' : Matches C g g') : Matches C f g' :=
  (h.error.add h'.error).congr (.all (sub_add_sub_cancel ..))

theorem add (h : Matches C f g) (h' : Matches C f' g') : Matches C (f+f') (g+g') :=
  (h.error.add h'.error).congr (.all (sub_add_sub_comm ..))

theorem sub (h : Matches C f g) (h' : Matches C f' g') : Matches C (f-f') (g-g') :=
  (h.error.sub h'.error).congr (.all (sub_sub_sub_comm ..))

theorem of_null (h : (Cell.view C).Null (f-g)) : Matches C f g := h _ _

theorem real {f g : ℋ CTenF} (h : Matches C f g) : Matches C (unC f) (unC g) := by
  refine View.Low.pi (a := fun i x => (f x i - g x i).re) ?_
  exact fun i => (h.error.eval i).re

theorem hsum {ι : Type*} {T : ℋ (Finset ι)} (hc : K.Bd 0 (Nat.cast (R := ℝ) T.card))
    {f g : ℋ (ι → X 4 → E)}
    (h : ∀ i : ℋ ι, Ev (i ∈ T) → Matches C (f i) (g i)) :
    Matches C (∑ i ∈ T, f i) (∑ i ∈ T, g i) := by
  have hl := View.Low.hsum hc (a := (fun i => f i - g i)) h
  rw [add_zero] at hl
  refine hl.congr ?_
  evt []
  ext
  simp [Finset.sum_apply, Finset.sum_sub_distrib]

variable {x : ℝ}

private theorem due_root (hx : 0 ≤ x) : 6*theta + root*x ≤ due x :=
  add_le_add le_rfl <| mul_le_mul_of_nonneg_right (by linarith only [abs_lt.mp s_close]) hx

variable [BeamOK]

theorem of_paid (hx : a ≤ x) (hc : (Cell.view C).Cap x (f-g))
    (hp : (Cell.view C).Bd (-due x) (f-g)) : Matches C f g := by
  refine (((Cell.view_reg C).mono hx).renew_bd hc hp root).grow ?_
  have hx' : 0 ≤ x := by pay [hx]
  rw [Nat.sub_zero, max_eq_left hx']
  price [due_root hx']

/-- Telescope between any two caps, with the whole run bearing a possible
slight overhead in frequency. -/
theorem telescope (F : ℝ → ℋ (X 4 → E)) {y : ℝ} (δ : ℝ) (hx : a ≤ x + δ) (hxy : x ≤ y)
    (hc : ∀ t ∈ Set.Icc x y, (Cell.view C).Cap (t+δ) (F t))
    (hp : ∀ t ∈ Set.Icc x y, (Cell.view C).Bd (-due (t+δ)) (F y - F t)) :
    Matches C (F y) (F x) := by
  let bill (t : ℝ) := -6*theta - root*(t+δ)
  have hz : 0 ≤ x+δ := by pay [hx]
  have hi : x ∈ Set.Icc x y := ⟨le_rfl, hxy⟩
  have le {t : ℝ} (ht : x ≤ t) : -due (t+δ) ≤ bill t := by
    have ht : 0 ≤ t+δ := by price
    unfold bill
    price only [due_root ht]
  have cap (t : ℝ) (ht : t ∈ Set.Icc x y) : (Cell.view C).Cap (t+δ) (F t - F x) :=
    (hc t ht).sub ((hc x hi).mono (add_le_add ht.left le_rfl))
  suffices (Cell.view C).Band root (y+δ) (bill x + root * (x+δ)) (F y - F x) by
    unfold bill at this
    rw [sub_add_cancel] at this
    exact this.low
  refine ((Cell.view_reg C).mono hx).refine_band hz (by price) (cap _ ⟨hxy, le_rfl⟩)
    ((hp x hi).mono (le le_rfl)) ?_
  intro r hr hr'
  obtain ⟨t, rfl⟩ : ∃ t, r = t+δ := ⟨r-δ, (sub_add_cancel ..).symm⟩
  have ht : t ∈ Set.Icc x y := ⟨by price, by price⟩
  refine ⟨_, cap t ht, ?_⟩
  simp only [sub_sub_sub_cancel_right]
  exact (hp t ht).mono ((le ht.left).trans (by unfold bill; price only))

end Matches
end

/-! ## Settings and their disks -/

/-- The background data. -/
abbrev Setting := LF × Cuts

/-- External drive visible to a letter. -/
abbrev Setting.drive (A : Setting) (k : Bool) (i : Fibre) (n : ℤ) : HTrace :=
  portDrive k A.2 i n

/-- External LF and positive fundamentals for ideal pricing.
Here `A` would **already** use lowered drives. -/
def Setting.scene (A : Setting) : Low :=
  (A.1, fun j i => A.2 (.inr j) i 1)

/-- A setting at cap x for sender k. Cut cap not dropped unless late. -/
structure Valid (k : Bool) (x : ℝ) (A : ℋ Setting) : Prop where
  quiet : LFGood x (0.01*b) A.1
  cuts : Cuts.OK (if k then x else 0.051) 0 A.2

/-- Plots through the disk. -/
structure Ribbon (k : Bool) (x : ℝ) (A : ℋ (ℝ → Setting)) : Prop where
  at_t (t : ℋ ℝ) : K.Bd 0 t → Valid k x (A t)
  lf : lfView.Plot .arc (fun t => (A t).1)
  cuts : Cuts.Plots (fun t => (A t).2)

/-- Proximity relative to the disk. -/
structure Link (d : ℝ) (A B : ℋ Setting) : Prop where
  lf : lfView.Bd (-d - 0.01*b) (A.1 - B.1)
  cuts (o : ℋ Bus.Out) : K.TPays d (A.2 o - B.2 o)

variable {k : Bool} {x y d d' : ℝ} {A B : ℋ Setting}

namespace Valid

variable (h : Valid k x A)
include h

theorem mono (hxy : x ≤ y) : Valid k y A :=
  ⟨h.quiet.mono le_rfl hxy le_rfl, fun o => (h.cuts o).mono
    (by split; exacts [hxy, le_rfl]) le_rfl⟩

theorem drive (i : ℋ Fibre) (n : ℋ ℤ) : TraceOK x 0 (A.drive k i n) := by
  cases k
  · exact TraceOK.zero
  · exact h.cuts _ _

theorem add (h' : Valid k x B) : Valid k x (A + B) :=
  ⟨h.quiet.add h'.quiet, fun o => (h.cuts o).add (h'.cuts o)⟩

theorem sub (h' : Valid k x B) : Valid k x (A - B) :=
  ⟨h.quiet.sub h'.quiet, fun o => (h.cuts o).sub (h'.cuts o)⟩

theorem smul {t : ℋ ℝ} (ht : K.Bd 0 t) : Valid k x (t • A) :=
  ⟨(h.quiet.const_smul ht).mono le_rfl le_rfl (by price),
    fun o => ((h.cuts o).smul ht).mono le_rfl (by price)⟩

variable [Ladder]

theorem lf : LFGood x 1.008 A.1 := h.quiet.mono le_rfl le_rfl (by price)
theorem lf' : LFGood x 1.001 A.1 := h.quiet.mono le_rfl le_rfl (by price)

end Valid

namespace Ribbon

theorem const (h : Valid k x A) : Ribbon k x (fun _ => A) :=
  ⟨fun _ _ => h, fun y hy => .const (View.bd_of.mp h.quiet.bd y hy).modt,
    fun o => .const (h.cuts o).pays⟩

theorem line (h : Valid k x A) (h' : Valid k x B) : Ribbon k x (fun t => A + t • B) := by
  have l := const h
  have r := const h'
  exact ⟨fun _ ht => h.add (h'.smul ht),
    fun y hy => (l.lf y hy).add ((K.plot_id _).smul (r.lf y hy)),
    fun o => (l.cuts o).add ((r.cuts o).smul (K.plot_id _))⟩

variable {P : ℋ (ℝ → Setting)}

theorem mono (h : Ribbon k x P) (hxy : x ≤ y) : Ribbon k y P :=
  ⟨fun _ ht => (h.at_t _ ht).mono hxy, h.lf, h.cuts⟩

theorem drive (h : Ribbon k x P) (i : ℋ Fibre) (n : ℋ ℤ) :
    K.TrPlots .arc (fun t => (P t).drive k i n) := by
  cases k
  · exact fun _ _ => .zero
  · exact h.cuts _ _

end Ribbon

namespace Link

theorem refl : Link d A A := by
  constructor
  · simp only [sub_self]
    exact fun y _ => .zero
  · intro o; simp only [sub_self]; exact .zero

theorem mono (h : Link d A B) (hle : d' ≤ d) : Link d' A B :=
  ⟨h.lf.mono (by price), fun o => (h.cuts o).mono hle⟩

theorem symm (h : Link d A B) : Link d B A :=
  ⟨fun y hy => (h.lf y hy).neg.congr (.all (neg_sub ..)),
    fun o => (h.cuts o).neg.congr (.all (neg_sub ..))⟩

theorem trans {C : ℋ Setting} (h : Link d A B) (h' : Link d B C) : Link d A C :=
  ⟨fun y hy => ((h.lf y hy).add (h'.lf y hy)).congr (.all (sub_add_sub_cancel ..)),
    fun o => ((h.cuts o).add (h'.cuts o)).congr (.all (sub_add_sub_cancel ..))⟩

theorem elongate [BeamOK] [Vault] (h : Link d A B) (ha : Valid k x A) (hb : Valid k x B) :
    Valid k x (K.val ^ d • (A - B)) := by
  have v := ha.sub hb
  have hf := (Vault.reg x).renew_bd v.quiet.cap h.lf
  exact ⟨(hf.const_smul (K.pow_mag d).bd).mono le_rfl le_rfl (by price),
    fun o => (((v.cuts o).renew (h.cuts o)).smul (K.pow_mag d).bd).mono le_rfl (by price)⟩

end Link

/-! ## Paying on the line -/

section
omit [Epoch]

/-- Payment factor. -/
def coin (d : ℝ) : ℋ ℝ := K.val ^ (-d)

namespace coin

theorem bd (d : ℝ) : K.Bd (-d) (coin d) := (K.pow_mag _).bd
theorem small (hd : 0 ≤ d) : K.Bd 0 (coin d) := (bd d).mono (by price)
theorem modt (d : ℝ) : K.Modt (coin d) := (bd d).modt

@[simp] theorem zero [Cur] : coin 0 = 1 := by simp [coin]

theorem mul [Cur] (x y : ℝ) : coin x * coin y = coin (x+y) := by
  unfold coin
  rw [← Real.rpow_add K.pos, neg_add]

theorem smul [Cur] {E : Type*} [MulAction ℝ E] (x y : ℝ) (u : E) :
    coin x • coin y • u = coin (x+y) • u := by rw [← mul_smul, mul]

theorem take [Cur] {E : Type*} [MulAction ℝ E] (x : ℝ) (u : E) :
    coin x • K.val ^ x • u = u := by
  rw [← mul_smul, coin, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_smul]

/-- Endpoint simplification. -/
theorem pull [Cur] {E : Type*} [AddCommGroup E] [MulAction ℝ E] (x : ℝ) (a b : E) :
    b + coin x • K.val ^ x • (a-b) = a := by
  rw [take]; abel

end coin

/-- The linear coefficient. -/
abbrev slope [Cur] {E : Type} [AddCommGroup E] [Module ℝ E] (f : ℝ → E) : E :=
  K.pcoeff .arc f 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slope_negl {f : ℋ (ℝ → E)} (h : ∀ t : ℋ ℝ, K.Bd 0 t → K.Negl (f t)) :
    K.Negl (slope f) :=
  fun d => Scale.pcoeff_bd (fun _ ht => h _ ht.bd d) _

theorem coin.lip {F : ℋ (ℝ → E)}
    (hf : K.Plot .arc F)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-x) (F t)) (hd : 0 ≤ d) :
    K.Bd (-(x+d)) (F (coin d) - F 0) := by
  rw [neg_add]
  exact hf.lip hb (coin.small hd) Scale.Bd.zero (by simpa only [sub_zero] using coin.bd d)

theorem coin.linear {f : ℋ (ℝ → E)} (hf : K.Plot .arc f)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-x) (f t)) (hd : 0 ≤ d) :
    K.Bd (-(x+2*d)) (f (coin d) - f 0 - coin d • slope f) :=
  (hf.linear hb (coin.bd d) (by price)).mono (by price)

theorem coin.second {f : ℋ (ℝ → E)} (hf : K.Plot .arc f)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd (-x) (f t))
    (hz : K.Negl (slope f)) (hd : 0 ≤ d) :
    K.Bd (-(x+2*d)) (f (coin d) - f 0) :=
  ((coin.linear hf hb hd).add
    (((coin.bd d).smul (hz (-(x+2*d)))).mono (by price))).congr (.all (sub_add_cancel ..))

end

/-! ## Priced operations -/

variable {C : ℋ Cell}

theorem cell_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℋ (ℝ → X 4 → E)}
    (hf : (Cell.view C).Plot .arc F)
    (hb : ∀ t : ℋ ℝ, K.Bd 0 t → (Cell.view C).Bd (-x) (F t)) (hd : 0 ≤ d) :
    (Cell.view C).Bd (-(x+d)) (F (coin d) - F 0) :=
  cell_bd.mpr fun y hy => coin.lip (F := fun t => F t y) (hf y hy)
    (fun t ht => cell_bd.mp (hb t ht) y hy) hd

/-- A response with some price and plotting estimates on one setting disk. -/
structure Priced (C : ℋ Cell) (k : Bool) (x p : ℝ) (F : ℋ (Setting → CTenF)) : Prop where
  bd {A : ℋ Setting} (ha : Valid k x A) : (Cell.view C).Bd (-p) (F A)
  plot {P : ℋ (ℝ → Setting)} (h : Ribbon k x P) :
    (Cell.view C).Plot .arc (fun t => F (P t))

variable {F : ℋ (Setting → CTenF)}

theorem Priced.lip [BeamOK] [Vault] (h : Priced C k x y F)
    (ha : Valid k x A) (hb : Valid k x B) (he : Link d A B) (hd : 0 ≤ d) :
    (Cell.view C).Bd (-(y+d)) (F A - F B) := by
  have r := Ribbon.line hb (he.elongate ha hb)
  have v := cell_lip (h.plot r) (fun _ ht => h.bd (r.at_t _ ht)) hd
  simpa only [zero_smul, add_zero, coin.pull] using v

/-- Range of endpoints we need for the tree calculations. -/
structure Permit (k : Bool) (x : ℝ) : Prop where
  lo : front k ≤ x
  hi : x ≤ p

namespace Permit

variable [Ladder]

theorem e_le (h : Permit k x) : e ≤ x := (front_bounds k).1.trans h.lo
theorem le_ceiling (h : Permit k x) : x ≤ ceiling := h.hi.trans (by pay)

theorem top : Permit k p := ⟨(front_bounds k).2, le_rfl⟩
theorem bot : Permit k (front k) := ⟨le_rfl, (front_bounds k).2⟩
theorem tint (c : Tint) : Permit c.sender c.x := ⟨by pay [shoulders c], c.margin.2.1⟩

end Permit

/-- A computation we can telescope down to cap x:
plottable and stamped up at ceiling, tracking caps as far down as x. -/
structure Meter (C : ℋ Cell) (k : Bool) (x : ℝ) (F : ℋ (Setting → CTenF)) : Prop
    extends Priced C k ceiling (stamp k) F where
  range : Permit k x
  cap {y : ℝ} {A : ℋ Setting} (lo : x ≤ y) (hi : y ≤ ceiling) (ha : Valid k y A) :
    (Cell.view C).Cap y (F A)

/-! ## Routes -/

/-- A choice of successively lower-cap approximants and one LF ideal
setting. -/
structure Route (k : Bool) where
  atCap : ℝ → ℋ Setting
  low : ℋ Setting
  valid {x : ℝ} (hx : front k ≤ x) (hx' : x ≤ 0.051) : Valid k x (atCap x)
  near {x : ℝ} (hx : front k ≤ x) (hx' : x ≤ 0.051) : Link (gain k x) (atCap 0.051) (atCap x)
  quiet : Valid k (front k) low
  link : Link rebate (atCap 0.051) low
  good : Low.Good low.scene

abbrev Route.ideal (r : Route k) : ℋ Low := r.low.scene

theorem Route.at_meter [Ladder] (r : Route k) (hx : Permit k x) : Valid k x (r.atCap x) :=
  r.valid hx.lo (by pay [hx.hi])

theorem Route.to_low [Ladder] (r : Route k) (hx : Permit k x) :
    Link rebate (r.atCap x) r.low :=
  ((r.near hx.lo (by pay [hx.hi])).mono (gain_rebate k hx.lo)).symm.trans r.link

namespace Meter

theorem sub {G : ℋ (Setting → CTenF)} (hf : Meter C k x F) (hg : Meter C k x G) :
    Meter C k x (fun A => F A - G A) where
  bd ha y hy := (hf.bd ha y hy).sub (hg.bd ha y hy)
  plot hp y hy := (hf.plot hp y hy).sub (hg.plot hp y hy)
  range := hf.range
  cap lo hi ha := (hf.cap lo hi ha).sub (hg.cap lo hi ha)

theorem lower (h : Meter C k y F) (hx : Permit k x)
    (hl : ∀ t, x ≤ t → t < y → ∀ A : ℋ Setting, Valid k t A → (Cell.view C).Cap t (F A)) :
    Meter C k x F := by
  refine ⟨h.toPriced, hx, fun {t} {_} lo hi ha => ?_⟩
  rcases lt_or_ge t y with ht | ht
  · exact hl _ lo ht _ ha
  · exact h.cap ht hi ha

variable [BeamOK] [Vault] (r : Route k)

/-- Carry an estimate down the ladder of resolutions. -/
theorem carry (h : Meter C k x F) (hxy : x ≤ y) (hy : y ≤ ceiling) :
    Matches C (F (r.atCap y)) (F (r.atCap x)) := by
  have hx := h.range.lo
  have hy' : y ≤ 0.051 := by pay [hy]
  refine Matches.telescope (fun t => F (r.atCap t)) 0 (by pay [hx, front_bounds k]) hxy ?_ ?_
  · intro t ht
    rw [add_zero]
    exact h.cap ht.left (ht.right.trans hy) (r.valid (hx.trans ht.left) (ht.right.trans hy'))
  · intro t ht
    have hl := hx.trans ht.left
    have hh := ht.right.trans hy'
    rw [add_zero]
    have hv := (r.valid hl hh).mono (ht.right.trans hy)
    have hy0 := hx.trans hxy
    have e := ((r.near hy0 hy').mono (gain_mono k ht.right)).symm.trans (r.near hl hh)
    exact (h.lip ((r.valid hy0 hy').mono hy) hv e
      (rebate_pos.le.trans (gain_rebate k hl))).mono (neg_le_neg (gain_due k t))

/-- For the result at p, it's enough to deliver the target
through sup cost `due x` at cap x. -/
theorem paid (h : Meter C k x F) {g : ℋ CTenF} (hg : (Cell.view C).Cap x g)
    (hp : (Cell.view C).Bd (-due x) (F (r.atCap x) - g)) :
    Matches C (F (r.atCap p)) g :=
  (h.carry r h.range.hi (by pay)).trans (.of_paid (by pay [h.range.e_le])
    ((h.cap le_rfl h.range.le_ceiling (r.at_meter h.range)).sub hg) hp)

/-- Anything metered to the front can be waived. -/
theorem waive (h : Meter C k (front k) F) : Matches C (F (r.atCap p)) 0 := by
  refine h.paid r .zero ?_
  simp only [sub_zero]
  exact (h.bd ((r.at_meter h.range).mono h.range.le_ceiling)).mono (neg_le_neg (stamp_due k))

end Meter

/-! ## Accounting for the full run -/

theorem unC_cap {f : ℋ CTenF} (h : (Cell.view C).Cap x f) : (Cell.view C).Cap x (unC f) :=
  View.Cap.pi (a := fun i y => (f y i).re) (fun i => (h.eval i).re)

/-- The residue in hardware as a function of setting. -/
abbrev bill [Cur] (W : Witness) (C : Cell) (A : Setting) : ER.TenF :=
  (plantRun W A.1 A.2).residue C

/-- A metered tree modeling the hardware. -/
structure Mockup (C : ℋ Cell) (k : Bool) (W : ℋ Witness) (F : ℋ (Setting → CTenF)) : Prop where
  meter : Meter C k p F
  approx {A : ℋ Setting} (ha : Valid k ceiling A) :
    (Cell.view C).Bd (-(s/2)) (bill W C A - unC (F A))
  actual {x : ℝ} (hx : x ∈ Set.Icc ceiling 0.051) {A : ℋ Setting} (ha : Valid k x A) :
    (Cell.view C).Cap (max x (m+a)) (bill W C A)

section

variable {W w : ℋ Witness}

theorem Valid.plant [Ladder] (h : Valid k x A) (hx : x ≤ 0.051) (hw : Cert layout W) :
    PlantOK 0.051 W A.1 A.2 :=
  ⟨hw, ⟨by pay, le_rfl⟩, (h.mono hx).quiet,
    fun o => (h.cuts o).mono (by split; exacts [hx, le_rfl]) (by pay)⟩

theorem Valid.setup [Ladder] (h : Valid k x A) (hx : x ∈ Set.Icc ceiling 0.051)
    (hw : Cert layout W) (hs : Stores W senderLayout w) :
    Lane.SetUp w k x W A.1 A.2 :=
  ⟨hx, hs, h.plant hx.right hw, h.quiet, fun hk => by simpa only [ite_eq_left hk] using h.cuts⟩

private theorem hardware_due [Ladder] (k : Bool) (x : ℝ) :
    stepLoss - gain k x - (Zone.send k).floor ≤ -due (x + (m+a-ceiling)) := by
  cases k <;> simp only [gain, loss, Zone.floor] <;> pay

variable [BeamOK] [Vault]

/-- Match all the way down to the largest tint frequency. -/
theorem Route.match_tree (r : Route k) (h : Mockup C k W F) (hw : Cert layout W)
    (hc : Ev C.Ok) (hz : Ev (C.zone = .send k)) :
    Matches C (bill W C (r.atCap 0.051)) (unC (F (r.atCap p))) := by
  have hx : p ≤ ceiling := by pay
  have hy : ceiling ≤ 0.051 := by pay
  have hl := (front_bounds k).right
  have hm := hl.trans hx
  have tree := h.meter.carry r hx le_rfl
  refine Matches.trans (g := bill W C (r.atCap ceiling)) ?_ (.trans ?_ tree.real)
  · refine Matches.telescope (fun x => bill W C (r.atCap x)) (m+a-ceiling) (by pay) hy ?_ ?_
    · intro x ht
      exact (h.actual ht (r.valid (hm.trans ht.left) ht.right)).mono (by pay [ht.left])
    · intro x ht
      have he := r.near (hm.trans ht.left) ht.right
      have hu := (r.valid (hm.trans hy) le_rfl).plant le_rfl hw
      have hv := (r.valid (hm.trans ht.left) ht.right).plant ht.right hw
      have hd := SupplyKit.lip hu hv he.lf (fun o => (he.cuts o).mono (by pay))
      refine (hd.residue hc ?_).mono (hardware_due k x)
      evt [hz]; rw [hz]
  · have v := r.valid hm hy
    have cap := h.actual ⟨le_rfl, hy⟩ v
    have q := unC_cap (h.meter.cap hx le_rfl v)
    exact Matches.of_paid (x := 0.051) (by pay) ((cap.mono (by pay)).sub (q.mono hy))
      ((h.approx v).mono (by pay))

end

/-! ## Constructing routes from sharp data -/

namespace Route

private theorem approx_loss [Ladder] (lo : front k ≤ y) (hi : y ≤ 0.051) :
    0.11*b - root*y ≤ -gain k y - 0.01*b := by
  have h : s*y ≤ root*y + y := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [abs_lt.mp s_close])
      (by pay [lo, front_bounds k])
  cases k <;> simp only [gain, loss] <;> pay [h, hi]

variable {W : ℋ Witness} (h : PlantSharp x W A.1 A.2)
include h

private theorem paid [Ladder] : Cuts.Paid 0.051 0 A.2 :=
  fun o i => ((h.paid o i).widen h.cap.right).mono (by pay)

private theorem valid_full [Ladder] : Valid k 0.051 A :=
  ⟨h.lf.mono le_rfl h.cap.right le_rfl, by
    rw [ite_self]
    exact fun o i => (paid h o i).ok⟩

private theorem approx_lf [BeamOK] [Vault] (lo : front k ≤ y) (hi : y ≤ 0.051) :
    ∃ g : ℋ LF, LFGood y (0.01*b) g ∧ lfView.Bd (-gain k y - 0.01*b) (A.1 - g) := by
  obtain ⟨g, hg, he⟩ := ExtLFKit.approx h.band (r := y) (by pay [lo, front_bounds k])
  replace he := he.mono (approx_loss lo hi)
  refine ⟨g, (Vault.reg y).renew_bd hg.cap ?_, he⟩
  intro z hz
  exact ((h.lf.bd z hz).sub (he.mono (by pay [gain_rebate k lo]) z hz)).congr
    (.all (sub_sub_cancel ..))

omit h in
private def lowered [Cur] (y : ℝ) (c : Cuts) : Cuts := fun o i => trLow y (c o i)

private theorem lowered_ok [Ladder] (hy : a ≤ y) : Cuts.OK y 0 (lowered y A.2) :=
  fun o i => trLow_ok (paid h o i).ok hy

private theorem lowered_gap [Ladder] (hy : 4*q ≤ y) (hd : d ≤ s*(y-4*q)) (o : ℋ Bus.Out) :
    K.TPays d (A.2 o - lowered y A.2 o) :=
  Scale.TPays.mono (c := 0+s*(y-4*q)) (fun i => (paid h o i).high _ hy) (by price)

private theorem approx [BeamOK] [Vault] (lo : front k ≤ y) (hi : y ≤ 0.051) :
    ∃ B : ℋ Setting, Valid k y B ∧ Link (gain k y) A B := by
  obtain ⟨g, hg, he⟩ := approx_lf h lo hi
  cases k
  · exact ⟨(g, A.2), ⟨hg, (valid_full (k := false) h).cuts⟩, he,
      (Link.refl (A := A)).cuts⟩
  · rw [front] at lo
    refine ⟨(g, lowered y A.2), ⟨hg, lowered_ok (y := y) h (by pay [lo])⟩, he,
      lowered_gap h (by pay [lo]) ?_⟩
    simp only [gain, loss]
    pay

private theorem make [BeamOK] [Vault] {v : ℋ LF} (hv : LFGood z b v)
    (he : lfView.Bd (-(0.45*s*z)) (A.1 - v)) (k : Bool) :
    ∃ r : Route k, Ev (r.ideal = (v, A.2.lowDrive)) ∧ Ev (r.atCap 0.051 = A) := by
  have path (y : ℝ) :
      ∃ B : ℋ Setting, (y = 0.051 → @B = @A) ∧
        (front k ≤ y → y ≤ 0.051 → Valid k y B ∧ Link (gain k y) A B) := by
    by_cases hy : y = 0.051
    · subst y
      exact ⟨A, fun _ => rfl, fun _ _ => ⟨valid_full h, .refl⟩⟩
    by_cases hb : front k ≤ y ∧ y ≤ 0.051
    · obtain ⟨B, hb'⟩ := approx h hb.left hb.right
      exact ⟨B, fun e => (hy e).elim, fun _ _ => hb'⟩
    exact ⟨A, fun _ => rfl, fun hl hr => (hb ⟨hl, hr⟩).elim⟩
  choose P hP using path
  have eqn := (hP _).1 rfl
  have ok := lowered_ok (y := 6*q) h (by pay)
  have hh : 6*q ≤ if k then front k else 0.051 := by
    cases k <;> simp only [Bool.false_eq_true, ↓reduceIte, front] <;> pay
  refine ⟨⟨P, (v, lowered (6*q) A.2), fun hl hr => ((hP _).2 hl hr).1, ?_, ?_, ?_, ?_⟩, .all rfl, ?_⟩
  · intro t hl hr
    rw [eqn]
    exact ((hP _).2 hl hr).2
  · exact ⟨hv.mono le_rfl (by pay [front_bounds k]) (by pay),
      fun o => (ok o).mono hh le_rfl⟩
  · rw [eqn]
    exact ⟨he.mono (by pay), lowered_gap h (by pay) (by pay)⟩
  · exact ⟨hv.mono le_rfl le_rfl (by pay), fun j _ i =>
      ((ok _).mono le_rfl (by pay) i).safe.rapid _⟩
  · change Ev (P 0.051 = A)
    rw [eqn]; exact .all rfl

end Route

/-- Deliver with a tree model, already succeeding at p. -/
def Success (α : ℋ Album) (W : ℋ Witness) (C : ℋ Cell) (k : Bool) : Prop :=
  ∃ F, Mockup C k W F ∧ ∀ r : Route k,
    Matches C (unC (F (r.atCap p))) (cellTarget α r.ideal k C)

/-- A sufficient condition in terms of the modeled hardware at p. -/
theorem program_of_success [BeamOK] [Vault] (α : ℋ Album) (w : ℋ Witness)
    (hw : Cert senderLayout w)
    (test : ∀ W : ℋ Witness, Cert layout W → Stores W senderLayout w →
      ∀ k : Bool, ∀ C : ℋ Cell, Ev C.Ok → Ev (C.zone = .send k) → Success α W C k) :
    SenderProgram α w := by
  refine ⟨hw, ?_⟩
  intro x W f v c hs h hv he k C hc hz
  obtain ⟨r, hr, hf⟩ := Route.make (A := (f, c)) h hv he k
  obtain ⟨F, hF, hm⟩ := test W h.cert hs k C hc hz
  refine ((r.match_tree hF h.cert hc hz).trans (hm r)).error.congr ?_
  evt [hr, hf]
  rw [hr, hf]

/-! ## Single fast letter -/

section
open scoped EvRW

variable {c : Tint} {s : ℋ Spot} {b : Bool} {u : ℋ Glyph}

theorem Lit.radial (hu : Lit c s b u) : Spin c s b 0 (fun t => t • u) :=
  ⟨fun _ ht => hu.smul ht,
    fun w hw e y => (K.plot_id _).smul (hu.spark w hw e y)⟩

/-- Actual fast glyph with extra attenuation. -/
def ink [Cur] (s : Spot) (b : Bool) : Glyph := coin s.tint.extra • s.glyph b

theorem ink_eq (hs : Spot.Ready c s) (b : Bool) :
    Ev (ink s b = coin c.extra • s.glyph b) := by
  evt [hs.tint] with he
  rw [ink, he]

theorem ink_lit [Ladder] (hs : Spot.Ready c s) (b : Bool) :
    Lit c s b (ink s b) := by
  evrw [ink_eq hs b]
  exact (hs.lit b).smul (coin.small (extra_pos c).le)

/-- Gain the extra cost twice, by vanishing of the linear part. -/
theorem ink_gain [Ladder] (hs : Spot.Ready c s)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℋ (Glyph → E)}
    (hb : ∀ J : ℋ Glyph, Lit c s b J → K.Bd (-d) (F J))
    (plot : ∀ δ : ℋ ℝ, K.Bd (-c.x) δ → ∀ U : ℋ (ℝ → Glyph),
      Spin c s b δ U → K.Plot .arc (fun t => F (U t))) :
    K.Bd (-(d+2*c.extra)) (F (ink s b) - F 0) := by
  have G := plot 0 .zero
  let D : ℋ (Glyph → E) := fun J => slope fun t => F (t • J)
  have hz : K.Negl (D (s.glyph b)) := by
    refine hs.quench ?_ ?_
    · intro J J' hJ hJ'
      have hd := Scale.pcoeff_diag (f := fun u v => F (u • J + v • J'))
        (fun _ hv => G _ (hJ.radial.add (hJ'.smul hv).spin))
        (fun _ hu => G _ ((hJ.smul hu).spin.add hJ'.radial))
        (G _ (hJ.radial.add hJ'.radial))
      simp only [zero_smul, zero_add, add_zero, ← smul_add] at hd
      exact hd
    · intro δ hδ U hU
      exact .pcoeff_right (m' := .arc) (fun _ hr => plot δ hδ _ (hU.smul hr.bd)) 1
  refine (coin.second (G _ (hs.lit b).radial)
    (fun _ ht => hb _ ((hs.lit b).smul ht)) hz (extra_pos c).le).congr ?_
  evt [ink_eq hs b] with e
  rw [e, zero_smul]

/-- Testing a beam with a fast glyph. Priced to x if lit,
all the way if off; right at x also allowing spinning tests. -/
structure Solo (C : ℋ Cell) (c : Tint) (s : ℋ Spot) (b : Bool) (x : ℝ)
    (F : ℋ (Glyph → Setting → CTenF)) : Prop where
  meter {J : ℋ Glyph} (hJ : Lit c s b J) : Meter C c.sender x (F J)
  quiet : Meter C c.sender (front c.sender) (F 0)
  spin {A : ℋ Setting} (ha : Valid c.sender x A)
      {δ : ℋ ℝ} (hδ : K.Bd (-c.x) δ) {U : ℋ (ℝ → Glyph)} (hU : Spin c s b δ U) :
    (Cell.view C).Plot .arc (fun t => F (U t) A)

namespace Solo

variable {F G : ℋ (Glyph → Setting → CTenF)}

theorem sub (hf : Solo C c s b x F) (hg : Solo C c s b x G) :
    Solo C c s b x (fun J A => F J A - G J A) :=
  ⟨fun hj => (hf.meter hj).sub (hg.meter hj), hf.quiet.sub hg.quiet,
    fun ha _ hδ _ hu _ hy => (hf.spin ha hδ hu _ hy).sub (hg.spin ha hδ hu _ hy)⟩

variable [BeamOK] [Vault] (r : Route c.sender) (hs : Spot.Ready c s)
include hs

/-- On top of the price d (on this setting disk) we get
the extra price twice. Thus if this pays enough, waive. -/
theorem on (h : Solo C c s b x F) (hd : due x ≤ d + 2*c.extra)
    (hb : ∀ J : ℋ Glyph, Lit c s b J → ∀ A : ℋ Setting, Valid c.sender x A →
      (Cell.view C).Bd (-d) (F J A)) :
    Matches C (F (ink s b) (r.atCap p)) 0 := by
  have m := (h.meter (ink_lit hs b)).sub (h.meter .zero)
  refine Matches.trans ((m.paid r (g := 0) .zero ?_).adjust (.all (sub_zero ..))) (h.quiet.waive r)
  have hx := r.at_meter m.range
  simp only [sub_zero]
  refine cell_bd.mpr fun y hy => ?_
  exact (ink_gain hs (b := b) (F := fun J => F J (r.atCap x) y)
    (fun _ hJ => cell_bd.mp (hb _ hJ _ hx) _ hy)
    (fun _ hδ _ hU => h.spin hx hδ hU _ hy)).mono (neg_le_neg hd)

/-- At the shoulder the ordinary stamp suffices. -/
theorem one (h : Solo C c s b c.shoulder F) :
    Matches C (F (ink s b) (r.atCap p)) 0 :=
  h.on r hs (shoulder_due c) fun _ hj _ ha => (h.meter hj).bd (ha.mono (h.meter hj).range.le_ceiling)

end Solo
end

/-! ## Rectangular differences -/

section
omit [Epoch]

/-- Charged rectangular difference at `coin d` in both variables. -/
def rect [Cur] {E : Type} [AddCommGroup E] (d : ℝ) (f : ℝ → ℝ → E) : E :=
  (f (coin d) (coin d) - f (coin d) 0) - (f 0 (coin d) - f 0 0)

private theorem rect_sub [Cur] {E : Type} [AddCommGroup E]
    (e : ℝ) (f g : ℝ → ℝ → E) :
    rect e (fun x y => f x y - g x y) = rect e f - rect e g := by
  simp only [rect]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Priced on a square and plotting separately. -/
structure Rect (p : ℝ) (f : ℋ (ℝ → ℝ → E)) : Prop where
  bd {u v : ℋ ℝ} (hu : K.Bd 0 u) (hv : K.Bd 0 v) : K.Bd (-p) (f u v)
  left {v : ℋ ℝ} (hv : K.Bd 0 v) : K.Plot .arc (fun u => f u v)
  right {u : ℋ ℝ} (hu : K.Bd 0 u) : K.Plot .arc (f u)

abbrev corner [Cur] (f : ℝ → ℝ → E) : E := slope fun x => slope (f x)

namespace Rect

variable {f : ℋ (ℝ → ℝ → E)} (h : Rect x f) (hd : 0 ≤ d)
include h hd

theorem twice : K.Bd (-(x+2*d)) (rect d f) :=
  (coin.lip ((h.left (coin.small hd)).sub (h.left (v := 0) .zero))
    (fun _ hu => coin.lip (h.right hu) (fun _ => h.bd hu) hd) hd).mono (by price)

theorem four
    (hx : ∀ v : ℋ ℝ, K.Bd 0 v → K.Negl (slope fun u => f u v))
    (hy : ∀ u : ℋ ℝ, K.Bd 0 u → K.Negl (slope (f u))) :
    K.Bd (-(x+4*d)) (rect d f) := by
  have ht := coin.small hd
  have p := (h.left ht).sub (h.left (v := 0) .zero)
  refine (coin.second p
    (fun u hu => coin.second (h.right hu) (fun _ => h.bd hu) (hy u hu) hd)
    ?_ hd).mono (by price)
  simp only [slope, Scale.pcoeff_sub]
  exact (hx _ ht).sub (hx _ .zero)

/-- Taylor after rectangle extraction, without any analyticity assumed
other than separate arcs. -/
theorem taylor : K.Bd (-(x+3*d))
    (rect d f - coin (2*d) • corner f) := by
  unfold corner
  have ht := coin.small hd
  have p : K.Plot .arc (fun u => slope (f u)) :=
    .pcoeff_right (m' := .arc) (fun _ hv => h.left hv) 1
  have q := ((h.left ht).sub (h.left (v := 0) .zero)).sub
    ((Scale.Plot.const (coin.modt d)).smul p)
  have qbd := coin.lip q (fun u hu => coin.linear (h.right hu) (fun _ => h.bd hu) hd) hd
  have pbd := coin.linear p (fun u hu => Scale.pcoeff_bd (m := .arc) (fun _ hv => h.bd hu hv) _) hd
  refine ((qbd.mono (by price)).add (((coin.bd d).smul pbd).mono (by price))).congr ?_
  evt []
  rw [smul_sub, coin.smul, two_mul, smul_sub]
  unfold rect
  abel

end Rect
end

/-! ## Nested rectangles of a print operation

Inner slots are fast; outer slots are biases. For the final Taylor step
we need no estimates of a rectangle with large bias increments; we use
vanishing of the inner mixed coefficient on the bias axes instead.
-/

section
omit [Epoch]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two bias slots, two fast slots. Priced (at zero) and plotting
separately. With no bias contribution in one beam, the corresponding
fast linear coefficient vanishes. -/
structure Nested (f : ℋ (ℝ → ℝ → ℝ → ℝ → E)) : Prop where
  fast {u v : ℋ ℝ} (hu : K.Bd 0 u) (hv : K.Bd 0 v) : Rect 0 (f u v)
  slow {x y : ℋ ℝ} (hx : K.Bd 0 x) (hy : K.Bd 0 y) : Rect 0 (fun u v => f u v x y)
  zero_left {v y : ℋ ℝ} (hv : K.Bd 0 v) (hy : K.Bd 0 y) :
    K.Negl (slope fun x => f 0 v x y)
  zero_right {u x : ℋ ℝ} (hu : K.Bd 0 u) (hx : K.Bd 0 x) :
    K.Negl (slope (f u 0 x))

namespace Nested

variable {f : ℋ (ℝ → ℝ → ℝ → ℝ → E)} (h : Nested f)
include h

theorem bias : Rect 0 (fun u v => corner (f u v)) := by
  constructor
  · intro u v hu hv
    refine Scale.pcoeff_bd (fun _ hx => ?_) _
    exact Scale.pcoeff_bd (fun _ hy => (h.fast hu hv).bd hx.bd hy.bd) _
  · intro v hv
    exact .pcoeff_right (fun _ hx => .pcoeff_right
      (fun _ hy => (h.slow hx.bd hy.bd).left hv) _) _
  · intro u hu
    exact .pcoeff_right (fun _ hx => .pcoeff_right
      (fun _ hy => (h.slow hx.bd hy.bd).right hu) _) _

theorem axis_left {v : ℋ ℝ} (hv : K.Bd 0 v) : K.Negl (corner (f 0 v)) := by
  -- Take slopes in the other order.
  exact (slope_negl (f := fun y => slope (fun x => f 0 v x y))
    (fun _ hy => h.zero_left hv hy)).congr (.all (K.pcoeff_comm ..).symm)

theorem axis_right {u : ℋ ℝ} (hu : K.Bd 0 u) : K.Negl (corner (f u 0)) :=
  slope_negl (fun _ hx => h.zero_right hu hx)

theorem expand (hd : 0 ≤ d) : K.Bd (-(3*d))
    (corner (f (coin d) (coin d)) -
      coin (2*d) • corner (fun u v => corner (f u v))) := by
  have t := h.bias.taylor hd
  rw [zero_add] at t
  have hc := coin.small hd
  have hz := (h.axis_right hc).add ((h.axis_left hc).sub (h.axis_left (v := 0) .zero))
  refine (t.add (hz _)).congr ?_
  evt []
  unfold rect
  abel

/-- With face price d and extra price y, the fast rectangle has just
the mixed term through the claimed accuracy. -/
theorem both (hd : 0 ≤ d) (hy : 2*d ≤ y) : K.Bd (-(4*d + 2*y + d))
    (rect (d+y) (f (coin d) (coin d)) -
      coin (4*d + 2*y) • corner (fun u v => corner (f u v))) := by
  have hc := coin.small hd
  have h₁ := (h.fast hc hc).taylor (d := d+y) (by price)
  have h₂ := (coin.bd (2*(d+y))).smul (h.expand hd)
  refine ((h₁.mono (by price)).add (h₂.mono (by price))).congr ?_
  evt []
  rw [smul_sub, sub_add_sub_cancel, coin.smul, show 2*(d+y)+2*d = 4*d+2*y by ring]

end Nested
end

/-! ## Prices on the last (printing) operation -/

theorem Valid.beam [Ladder] (h : Valid k x A) (hx : x ≤ 0.051) : BeamLF 0.051 A.1 :=
  ⟨⟨by pay, le_rfl⟩, (h.mono hx).lf'⟩

theorem constant_lf {f : ℋ LF} (h : BeamLF 0.051 f) :
    lfView.Plot .arc (fun _ => f) :=
  fun y hy => .const (View.bd_of.mp h.good.bd y hy).modt

section

variable {f : ℋ LF} {u v : ℋ Feed}

/-- Plot staying in the printing disk. -/
structure StringPlot (C : ℋ Cell) (U : ℋ (ℝ → Feed)) : Prop where
  disk (t : ℋ ℝ) : K.Bd 0 t → Disk C (U t)
  plot : FedPlots C.root.inputs .arc U

namespace StringPlot

variable {U V : ℋ (ℝ → Feed)}

theorem const (hu : Disk C u) : StringPlot C (fun _ => u) :=
  ⟨fun _ _ => hu, FedPlots.const hu⟩

theorem radial (hu : Disk C u) : StringPlot C (fun t => t • u) :=
  ⟨fun _ ht => hu.smul_zero ht, (FedPlots.const hu).smul (K.plot_id _)⟩

theorem add (hu : StringPlot C U) (hv : StringPlot C V) : StringPlot C (fun t => U t + V t) :=
  ⟨fun _ ht => (hu.disk _ ht).add (hv.disk _ ht), hu.plot.add hv.plot⟩

theorem scale {z : ℋ ℝ} (hu : StringPlot C U) (hz : K.Bd 0 z) : StringPlot C (fun t => z • U t) :=
  ⟨fun _ ht => (hu.disk _ ht).smul_zero hz, hu.plot.smul (.const hz.modt)⟩

theorem freeze {x : ℋ ℝ} (hu : StringPlot C U) (hx : K.Bd 0 x) :
    StringPlot C (fun _ => U x) :=
  .const (hu.disk _ hx)

end StringPlot

theorem Bench.pool_field [BeamOK] (h : Bench C f) {U : ℋ (ℝ → Feed)} (hu : StringPlot C U) :
    (Cell.view C).Plot .arc (fun t => pool C f (U t)) :=
  pool_plot h.pr.choose_spec (fun _ _ => h.lf) (constant_lf h.lf) hu.disk hu.plot

theorem pool_lip [BeamOK] (hc : OverPrint C k) (hf : BeamLF 0.051 f)
    (hu : Disk C u) (hv : Disk C v)
    (he : ∀ i : ℋ Addr, Ev (i ∈ C.root.inputs) → K.TrPays d (u i - v i)) (hd : 30 ≤ d) :
    (Cell.view C).Bd (-(d-30)) (pool C f u - pool C f v) := by
  have w : Disk C (K.val ^ (d-30) • (u-v)) :=
    fun i hi => ((((hu i hi).sub (hv i hi)).renew (he i hi)).smul
      (K.pow_mag (d-30)).bd).mono le_rfl (by price)
  have line := StringPlot.add (.const hv) (.radial w)
  have g := cell_lip ((bench hc hf).pool_field line)
    (fun t ht => pool_bd hc hf (line.disk t ht)) (sub_nonneg.mpr hd)
  simpa only [coin.pull, zero_smul, add_zero, zero_add] using g

theorem pool_fee [BeamOK] (hc : OverPrint C k) (hf : BeamLF 0.051 f)
    (hu : Fed C.root.inputs 0.051 (fee k) u) : (Cell.view C).Bd (-stamp k) (pool C f u) := by
  have hf0 : 30 ≤ fee k := by price [stamp_fee k]
  have g := pool_lip hc hf (hu.mono le_rfl hf0) .zero
    (fun i hi => by simpa only [Pi.zero_apply, sub_zero] using (hu i hi).pays) hf0
  intro y hy
  exact (((g.mono (by price [stamp_fee k])) y hy).add
    ((pool_zero hc hf).bd _ y hy)).congr (.all (sub_add_cancel ..))

end

/-! ## Last inputs that follow settings -/

/-- The cross effect of two beams. -/
def clash [Cur] (C : Cell) (f : LF) (u v : Feed) : CTenF :=
  (pool C f (u + v) - pool C f u) - (pool C f v - pool C f 0)

theorem clash_comm [Cur] (C : Cell) (f : LF) (u v : Feed) :
    clash C f u v = clash C f v u := by
  unfold clash
  rw [add_comm u v]
  abel

/-- Print input paying the fee, tracking caps down to x. -/
structure Load (C : ℋ Cell) (k : Bool) (x : ℝ) (U : ℋ (Setting → Feed)) : Prop where
  range : Permit k x
  stock {y : ℝ} {A : ℋ Setting} (lo : x ≤ y) (hi : y ≤ ceiling) (ha : Valid k y A) :
    Fed C.root.inputs y (fee k) (U A)
  plot {P : ℋ (ℝ → Setting)} (h : Ribbon k ceiling P) : FedPlots C.root.inputs .arc (fun t => U (P t))

namespace Load
variable {U V : ℋ (Setting → Feed)}

theorem zero (hx : Permit k x) : Load C k x (fun _ => 0) :=
  ⟨hx, fun _ _ _ => .zero, fun _ => .zero⟩

theorem add (hu : Load C k x U) (hv : Load C k x V) : Load C k x (fun A => U A + V A) :=
  ⟨hu.range, fun l h a => (hu.stock l h a).add (hv.stock l h a),
    fun h => (hu.plot h).add (hv.plot h)⟩

theorem fed [Ladder] (hu : Load C k x U) (lo : x ≤ y) (hi : y ≤ ceiling) (ha : Valid k y A) :
    Fed C.root.inputs y 30 (U A) :=
  (hu.stock lo hi ha).mono le_rfl (by pay [stamp_fee k])

theorem disk [Ladder] (hu : Load C k x U) (ha : Valid k ceiling A) : Disk C (U A) :=
  (hu.fed hu.range.le_ceiling le_rfl ha).mono (by pay) le_rfl

theorem pool_meter [BeamOK] [SlideKit] (hu : Load C k x U) (hc : OverPrint C k) :
    Meter C k x (fun A => pool C A.1 (U A)) where
  bd h := pool_fee hc (h.beam (by pay)) ((hu.stock hu.range.le_ceiling le_rfl h).mono (by pay) le_rfl)
  plot h := pool_plot hc (fun _ ht => (h.at_t _ ht).beam (by pay)) h.lf
    (fun _ ht => hu.disk (h.at_t _ ht)) (hu.plot h)
  range := hu.range
  cap lo hi ha := pool_cap hc ⟨hu.range.e_le.trans lo, hi.trans (by pay)⟩ ha.lf' (hu.fed lo hi ha)

theorem clash_meter [BeamOK] [SlideKit] (hu : Load C k x U) (hv : Load C k x V) (hc : OverPrint C k) :
    Meter C k x (fun A => clash C A.1 (U A) (V A)) :=
  (((hu.add hv).pool_meter hc).sub (hu.pool_meter hc)).sub
    ((hv.pool_meter hc).sub ((zero hu.range).pool_meter hc))

end Load

/-! ## Two print inputs -/

section

/-- One beam reaching print. Costed at d in addition to the printing disk. -/
structure Parcel (C : ℋ Cell) (i : ℋ Addr) (d : ℝ) (u : ℋ Feed) : Prop where
  stock : Fed C.root.inputs 0.051 (d + 30) u
  here : Ev (∀ k, k ≠ i → u k = 0)

variable {i j : ℋ Addr} {u v : ℋ Feed}

namespace Parcel

variable (h : Parcel C i d u)
include h

theorem mono (hle : d' ≤ d) : Parcel C i d' u :=
  ⟨h.stock.mono le_rfl (by price), h.here⟩

theorem disk (hd : 0 ≤ d) : Disk C u :=
  h.stock.mono le_rfl (by price)

theorem add (h' : Parcel C i d v) : Parcel C i d (u+v) := by
  refine ⟨h.stock.add h'.stock, ?_⟩
  evt [h.here, h'.here] with e e'
  intro k hk
  rw [Pi.add_apply, e k hk, e' k hk, add_zero]

theorem smul {t : ℋ ℝ} (ht : K.Bd x t) : Parcel C i (d-x) (t • u) := by
  refine ⟨(h.stock.smul ht).mono le_rfl (by price), ?_⟩
  evt [h.here] with e
  intro k hk
  rw [Pi.smul_apply, e k hk, smul_zero]

theorem scale {t : ℋ ℝ} (ht : K.Bd 0 t) : Parcel C i d (t • u) :=
  (h.smul ht).mono (by price)

theorem scale_coin (x : ℝ) : Parcel C i (d+x) (coin x • u) :=
  (h.smul (coin.bd x)).mono (by price)

theorem neg : Parcel C i d (-u) := by
  simpa using h.scale (K.const_bd (-1:ℝ))

theorem sub (h' : Parcel C i d v) : Parcel C i d (u-v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem inflate : Parcel C i 0 (K.val ^ d • u) :=
  (h.smul (K.pow_mag d).bd).mono (by price)

theorem off (hne : Ev (j ≠ i)) : K.TrVanish (u j) :=
  Scale.TrVanish.zero.congr (by evt [h.here, hne] with e hn; exact (e _ hn).symm)

/-- Verify a new price by testing at the parcel's address. -/
theorem reprice (hp : K.TrPays (d'+30) (u i)) : Parcel C i d' u := by
  refine ⟨fun j hj => (h.stock j hj).renew ?_, h.here⟩
  by_cases he : Ev (j = i)
  · exact hp.congr (by evt [he]; rw [he])
  · exact (h.off (Ev.not_iff.mpr he)).pays _

end Parcel

namespace Bench

variable [BeamOK] {f : ℋ LF} (h : Bench C f)
include h

theorem clash_field {U V : ℋ (ℝ → Feed)} (hu : StringPlot C U) (hv : StringPlot C V) :
    (Cell.view C).Plot .arc (fun t => clash C f (U t) (V t)) :=
  fun y hy => ((h.pool_field (hu.add hv) y hy).sub (h.pool_field hu y hy)).sub
    ((h.pool_field hv y hy).sub (h.pool_field (.const .zero) y hy))

variable {z : ℋ (X 4)}

theorem pool_rect (hz : (Cell.view C).has z) {U V : ℋ (ℝ → Feed)}
    (hu : StringPlot C U) (hv : StringPlot C V) :
    Rect 0 (fun x y => pool C f (U x + V y) z) where
  bd hx hy := cell_bd.mp (pool_bd h.pr.choose_spec h.lf ((hu.disk _ hx).add (hv.disk _ hy))) z hz
  left hy := h.pool_field (hu.add (hv.freeze hy)) z hz
  right hx := h.pool_field ((hu.freeze hx).add hv) z hz

/-- No linear coefficient, by charge balance (prior input zero there). -/
theorem no_linear (hz : (Cell.view C).has z) (hne : Ev (i ≠ j))
    (hu : Parcel C i 0 u) (hv : Parcel C j 0 v) :
    K.Negl (slope fun t => pool C f (u + t • v) z) := by
  have hc := h.pr.choose_spec
  have ho (k : ℋ Addr) : K.TrVanish (u k) ∨ K.TrVanish (v k) := by
    by_cases he : Ev (k = i)
    · right
      exact hv.off (by evt [he, hne]; exact he ▸ hne)
    · exact .inl (hu.off (Ev.not_iff.mpr he))
  have hn := cell_negl (Cell.print_no_linear h.ok (hc.vertex.mono fun e => ⟨_, e⟩)
    h.lf (hu.disk le_rfl) (hv.disk le_rfl) (fun i _ => ho i) .rem) hz
  simp only [Scale.pcoeff_apply] at hn
  exact hn

private theorem rect_cost (hz : (Cell.view C).has z) (hne : Ev (i ≠ j))
    (hu : Parcel C i 0 u) (hv : Parcel C j 0 v) (hd : 0 ≤ d) :
    K.Bd (-(4*d)) (clash C f (coin d • u) (coin d • v) z) := by
  have hr := h.pool_rect hz (.radial (hu.disk le_rfl)) (.radial (hv.disk le_rfl))
  have left (y : ℋ ℝ) (hy : K.Bd 0 y) :
      K.Negl (slope fun x => pool C f (x • u + y • v) z) := by
    refine (h.no_linear hz (hne.mono fun h => h.symm) (hv.scale hy) hu).congr ?_
    evt []
    apply congrArg slope
    funext x; rw [add_comm]
  have t := hr.four hd left (fun _ hx => h.no_linear hz hne (hu.scale hx) hv)
  simp only [zero_add, rect, zero_smul, add_zero] at t
  exact t

/-- Cross effect costs four prices. -/
theorem clash_bd (hne : Ev (i ≠ j)) (hu : Parcel C i d u) (hv : Parcel C j d v) (hd : 0 ≤ d) :
    (Cell.view C).Bd (-(4*d)) (clash C f u v) := by
  refine cell_bd.mpr fun z hz => ?_
  simpa only [coin.take] using h.rect_cost hz hne hu.inflate hv.inflate hd

theorem clash_lip {u' v' : ℋ Feed} (hne : Ev (i ≠ j))
    (hu : Parcel C i d u') (hv : Parcel C j d v')
    (h₁ : Parcel C i (d+d') (u-u')) (h₂ : Parcel C j (d+d') (v-v'))
    (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    (Cell.view C).Bd (-(4*d + d')) (clash C f u v - clash C f u' v') := by
  have pow := (K.pow_mag d').bd
  have hu₁ := (h₁.smul pow).mono (d' := d) (by price)
  have hv₁ := (h₂.smul pow).mono (d' := d) (by price)
  have p := h.clash_field (.add (.const (hu.disk hd)) (.radial (hu₁.disk hd)))
    (.add (.const (hv.disk hd)) (.radial (hv₁.disk hd)))
  have g := cell_lip p
    (fun _ ht => h.clash_bd hne (hu.add (hu₁.scale ht)) (hv.add (hv₁.scale ht)) hd) hd'
  simpa only [zero_smul, add_zero, coin.pull] using g

end Bench

end

/-! ## Final-slot Taylor operation -/

section

/-- Four inputs, two on each beam. -/
def Knobs (C : ℋ Cell) (i : Bool → ℋ Addr) (U : ℋ Slots) : Prop :=
  ∀ b r, Parcel C (i b) 0 (U (b, r))

def swatch (U : Slots) (b : Bool) (x y : ℝ) : Feed :=
  x • U (b, false) + y • U (b, true)

/-- Face-priced input pair on one beam; `t` sets the extra
attenuation of the fast input. -/
def model [Cur] (d : ℝ) (U : Slots) (b : Bool) (t : ℝ) : Feed :=
  coin d • (U (b, false) + t • U (b, true))

private def chart [Cur] (C : Cell) (f : LF) (U : Slots) (z : X 4)
    (u v x y : ℝ) : ER.Ten ℂ :=
  pool C f (swatch U false u x + swatch U true v y) z

private theorem chart_corner [Cur] (C : Cell) (f : LF) (U : Slots) (z : X 4) :
    corner (fun u v => corner (chart C f U z u v)) =
      cut C f .rem .lf Finset.univ U z := by
  rw [cut, show (Finset.univ : Finset BrushSlot) =
    {(false, false), (true, false), (false, true), (true, true)} by decide,
    Scale.polarAt_insert _ _ _ (by decide), Scale.polarAt_insert _ _ _ (by decide),
    Scale.polarAt_insert _ _ _ (by decide), Scale.polarAt_singleton]
  unfold chart
  have e (u v x y : ℝ) : swatch U false u x + swatch U true v y =
      u • U (false, false) + v • U (true, false) + x • U (false, true) + y • U (true, true) := by
    unfold swatch
    rw [← add_assoc, add_right_comm _ (x • _)]
  simp only [Scale.polarD, zero_add, e]
  rfl

private theorem rect_clash [Cur] (C : Cell) (f : LF) (U V : ℝ → Feed) (z : X 4) (d : ℝ) :
    rect d (fun x y => clash C f (U x) (V y) z) =
      rect d (fun x y => pool C f (U x + V y) z) := by
  simp only [rect, clash, Pi.sub_apply]
  abel

private theorem chart_rect [Cur] (C : Cell) (f : LF) (U : Slots) (z : X 4) (d y : ℝ) :
    rect y (fun x y => clash C f (model d U false x) (model d U true y) z) =
      rect (d+y) (chart C f U z (coin d) (coin d)) := by
  rw [rect_clash]
  simp only [rect, model, zero_smul, add_zero, smul_add, coin.smul, chart, swatch]

namespace Knobs
variable {i : Bool → ℋ Addr} {U : ℋ Slots} (h : Knobs C i U) {x y : ℋ ℝ}
include h

theorem model_parcel (b : Bool) (d : ℝ) (hx : K.Bd 0 x) :
    Parcel C (i b) d (model d U b x) :=
  (((h b false).add ((h b true).scale hx)).scale_coin d).mono (by price)

theorem model_string (b : Bool) (hd : 0 ≤ d) : StringPlot C (model d U b) :=
  .scale (.add (.const ((h _ _).disk le_rfl)) (.radial ((h _ _).disk le_rfl))) (coin.small hd)

private theorem parcel (b : Bool) (hx : K.Bd 0 x) (hy : K.Bd 0 y) :
    Parcel C (i b) 0 (swatch U b x y) :=
  ((h b false).scale hx).add ((h b true).scale hy)

private theorem fast (b : Bool) (hx : K.Bd 0 x) : StringPlot C (swatch U b x) :=
  .add (.const (((h _ _).disk le_rfl).smul_zero hx)) (.radial ((h _ _).disk le_rfl))

private theorem bias (b : Bool) (hy : K.Bd 0 y) : StringPlot C (fun x => swatch U b x y) :=
  .add (.radial ((h _ _).disk le_rfl)) (.const (((h _ _).disk le_rfl).smul_zero hy))

variable [BeamOK] {f : ℋ LF} {z : ℋ (X 4)}
  (hc : Bench C f) (hz : (Cell.view C).has z) (hne : Ev (i false ≠ i true))
include hc hz hne

private theorem tested : Nested (chart C f U z) := by
  constructor
  · exact fun hu hv => hc.pool_rect hz (h.fast _ hu) (h.fast _ hv)
  · exact fun hx hy => hc.pool_rect hz (h.bias _ hx) (h.bias _ hy)
  · intro v y hv hy
    refine (hc.no_linear hz (hne.mono fun h => h.symm) (h.parcel true hv hy)
      (h false true)).congr ?_
    evt []
    apply congrArg slope
    funext x
    rw [add_comm]
    simp only [chart, swatch, zero_smul, zero_add]
  · intro u x hu hx
    refine (hc.no_linear hz hne (h.parcel false hu hx) (h true true)).congr ?_
    evt []
    apply congrArg slope
    funext y
    simp only [chart, swatch, zero_smul, zero_add]

/-- Rectangular extraction on the two fast inputs of the models,
priced through `4d+2d'` plus a margin d. -/
theorem calibrated (hd : 0 ≤ d) (he : 2*d ≤ d') :
    K.Bd (-(4*d + 2*d' + d))
      (rect d' (fun x y => clash C f (model d U false x) (model d U true y) z) -
        coin (4*d + 2*d') • cut C f .rem .lf Finset.univ U z) := by
  simp only [chart_rect, ← chart_corner]
  exact (h.tested hc hz hne).both hd he

end Knobs
end

/-! ## Rectangle pricing with both beams fast -/

/-- Variable extra attenuation on both inputs, with a low-setting model.
For comparing we've lowered as far as possible on the cap ladder while
still paying for a term with both beams fast. -/
structure Twin (C : ℋ Cell) (c : Tint) (r : Route c.sender) (i : Bool → ℋ Addr)
    (U : ℋ Slots) (T : ℋ (Bool → ℝ → Setting → Feed)) : Prop where
  apart : Ev (i false ≠ i true)
  knobs : Knobs C i U
  load (b : Bool) {t : ℋ ℝ} (ht : K.Bd 0 t) : Load C c.sender c.x (T b t)
  parcel {A : ℋ Setting} (ha : Valid c.sender c.x A)
      (b : Bool) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Parcel C (i b) (face c.sender) (T b t A)
  plot {A : ℋ Setting} (ha : Valid c.sender c.x A) (b : Bool) :
    StringPlot C (fun t => T b t A)
  reduced (b : Bool) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    Parcel C (i b) (face c.sender + rebate) (T b t r.low - model (face c.sender) U b t)

namespace Twin
variable {c : Tint} {r : Route c.sender} {i : Bool → ℋ Addr}
    {U : ℋ Slots} {T : ℋ (Bool → ℝ → Setting → Feed)}
    [BeamOK] [Vault] (h : Twin C c r i U T) (hc : OverPrint C c.sender)
    {x y : ℋ ℝ} {z : ℋ (X 4)}

local notation "d" => (face c.sender)

include hc

omit [Vault] in
private theorem twin_bench (ha : Valid c.sender c.x A) : Bench C A.1 :=
  bench hc (ha.beam (by pay [c.margin]))

include h

variable [SlideKit]

omit [Vault] in
private theorem priced (hx : K.Bd 0 x) (hy : K.Bd 0 y) :
    Priced C c.sender c.x (4*d)
      (fun A => clash C A.1 (T false x A) (T true y A)) :=
  ⟨fun ha => (twin_bench hc ha).clash_bd h.apart
      (h.parcel ha false hx) (h.parcel ha true hy) (face_pos _).le,
    fun p => ((h.load false hx).clash_meter (h.load true hy) hc).plot
      (p.mono (by pay [c.margin]))⟩

local notation "A₁" => (r.atCap c.x)
local notation "A₂" => (r.low)

/-- Comparing clash at tint cap to model clash at low setting (on
the square of fast factors). -/
private theorem gap (hz : (Cell.view C).has z) : Rect (4*d + rebate)
    (fun x y => clash C A₁.1 (T false x A₁) (T true y A₁) z -
      clash C A₂.1 (model d U false x) (model d U true y) z) := by
  have lo := r.quiet.mono (Permit.tint c).lo
  have a := twin_bench hc (r.at_meter (.tint c))
  have b := twin_bench hc lo
  have hd := (face_pos c.sender).le
  have p := h.plot (r.at_meter (.tint c))
  have q := fun b => h.knobs.model_string b hd
  constructor
  · intro x y hx hy
    have l := (h.priced hc hx hy).lip (r.at_meter (.tint c)) lo
      (r.to_low (.tint c)) rebate_pos.le
    have l' := b.clash_lip h.apart (h.knobs.model_parcel false d hx)
      (h.knobs.model_parcel true d hy) (h.reduced false hx) (h.reduced true hy)
      hd rebate_pos.le
    exact ((cell_bd.mp l z hz).add (cell_bd.mp l' z hz)).congr (.all (sub_add_sub_cancel ..))
  · intro y hy
    exact (a.clash_field (p _) ((p _).freeze hy) z hz).sub
      (b.clash_field (q _) ((q _).freeze hy) z hz)
  · intro x hx
    exact (a.clash_field ((p _).freeze hx) (p _) z hz).sub
      (b.clash_field ((q _).freeze hx) (q _) z hz)

/-- Through the target price at the tint cap the actual fast
rectangle outputs exactly the mixed coefficient of the model inputs,
boosted by 2100 per slot under norm restoration. -/
theorem evaluated (hz : (Cell.view C).has z) :
    K.Bd (-due c.x)
      (rect c.extra (fun x y => clash C A₁.1 (T false x A₁) (T true y A₁) z) -
        coin c.price • K.val ^ (8400:ℝ) • cut C A₂.1 .rem .lf Finset.univ U z) := by
  have h₁ := (h.gap hc hz).twice (extra_pos c).le
  simp only [rect_sub] at h₁
  have h₂ := h.knobs.calibrated (twin_bench hc (r.quiet.mono (Permit.tint c).lo)) hz h.apart
    (face_pos _).le (extra_margin c)
  refine ((h₁.mono (by price only [both_due c])).add
    (h₂.mono (by price only [both_due c, rebate_face c.sender]))).congr ?_
  evt []
  unfold coin
  rw [sub_add_sub_cancel, ← mul_smul, ← Real.rpow_add K.pos,
    show -c.price + 8400 = -(4*d + 2*c.extra) by price only]

end Twin

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send
