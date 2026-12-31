module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageRaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAveragePersist

/-!
# Optical averaging theorem

Recall the solver for optical averaging in the exterior argument
(`Average.Core`: homotopy over one block of clock shifts, apart
from incidence regions). It actually defines the generator by iteration,
using an approximate primitive.

Here is the theorem certifying it within the K-based series calculation.
Compare ADS bchirp (optical equation), breact.

* Single step: under closure and inversion hypotheses organized by a
  frame, iteration converges to a generator satisfying the **equation**.
  The step works on grammatical data, producing grammatical fields.
* Thus we can proceed across a stack of axes. Allowed grammars and
  shields for incidence/illumination are abstract; all equations are local
  to the appropriate phase domain.
* Pricing and robustness for the effective Hamiltonian, generator and
  fluxes. See below for tariffs and difference estimates. Overlap
  uniqueness just using the equation (primitives needn't match).
* Evaluating a step (finite series truncation) gives a `Passage`, with
  precision determined by a carry price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Set
open Raw (Above PriceOn)

section

variable [Zoom] {i σ : Type} [Finite i] [Finite σ]

namespace Device

variable (d : Device i) (D : Set (MI σ)) (Ω : Port)

/-- Solution of the coefficient equation on a phase domain. No time-
degree truncation, guard or support conditions are included here. -/
structure Equation (H : Series σ (OP i)) (G : ℕ → Series σ (OP i)) : Prop where
  wellG (ℓ) : ∀ n ∈ D, ∃ w, Well w (over Ω) (G ℓ n)
  boundG (ℓ) : ∀ n ∈ D, ∃ p, Above Ω p (G ℓ n)
  fault (ℓ) : ∀ n ∈ D, EqOn (d.fault H G ℓ n) 0 (over Ω)

/-- Data hypotheses for iteration, not yet including conditions on
which specific profiles are admissible. `w` is a working cost. -/
structure Prepared (w ε : ℝ) (B : Guard i) (Q : OH) (H : Series σ (OP i)) : Prop where
  ε_pos : 0 < ε
  ε_le : ε ≤ w
  down : MI.Down D
  wide : Wide w Ω
  secure : B.Secures Ω w ε d Q
  well_χ : Well w Ω d.χ
  well_M (j k) : Well w Ω (d.M j k)
  well : ∀ n ∈ D, Well w (over Ω) (H n)
  bound : ∀ n ∈ D, ∃ p, Above Ω p (H n)
  lead : EqOn (H 0) (inert Q) (over Ω)
  price : PriceOn Ω (-w) Q

/-- Inductive properties of a series of generator coefficients and
the corresponding fluxes. -/
structure Valid (w : ℝ) (B : Guard i) (H : Series σ (OP i))
    (G : ℕ → Series σ (OP i)) : Prop where
  wellG (ℓ) : ∀ n ∈ D, Well w (over Ω) (G ℓ n)
  boundG (ℓ) : ∀ n ∈ D, ∃ p, Above Ω p (G ℓ n)
  tailG (ℓ) : ∀ n ∈ D, n.size ≤ ℓ → EqOn (G ℓ n) 0 (over Ω)
  admitG (ℓ) : ∀ n ∈ D, B.Admit Ω (G ℓ n)
  well_flux (ℓ) : ∀ n ∈ D, Well w Ω (flux H G ℓ n)
  tail_flux (ℓ) : ∀ n ∈ D, n.size ≤ ℓ → EqOn (flux H G ℓ n) 0 Ω
  well_fault (ℓ) : ∀ n ∈ D, Well w (over Ω) (d.fault H G ℓ n)
  admit_fault (ℓ) : ∀ n ∈ D, B.Admit Ω (d.fault H G ℓ n)

/-- Solved through a downset of degrees. We expose both the equation
and facts about the Picard iterates. The latter are useful e.g. in
certifying calculations on representatives. -/
structure Session (w ε : ℝ) (B : Guard i) (Q : OH) (H : Series σ (OP i)) : Prop
    extends d.Prepared D Ω w ε B Q H where
  gen : d.Valid D Ω w B H (d.gen H)
  fault (ℓ) : ∀ n ∈ D, EqOn (d.fault H (d.gen H) ℓ n) 0 (over Ω)
  well_turn : ∀ n ∈ D, Well w Ω (d.turn H n)
  lead_turn : EqOn (d.turn H 0) Q Ω
  trial (k) : d.Valid D Ω w B H (d.trial H k)
  limit (ℓ) : ∀ n ∈ D, ∀ x ∈ over Ω,
    Convs (fun k => d.trial H k ℓ n x) (d.gen H ℓ n x)

/-- Conclusions for comparisons on overlaps. -/
structure Matches (H : Series σ (OP i)) (G : ℕ → Series σ (OP i))
    (d' : Device i) (H' : Series σ (OP i)) (G' : ℕ → Series σ (OP i)) : Prop where
  gen (ℓ) : ∀ n ∈ D, EqOn (G ℓ n) (G' ℓ n) (over Ω)
  flux (ℓ) : ∀ n ∈ D, EqOn (flux H G ℓ n) (flux H' G' ℓ n) Ω
  result : ∀ n ∈ D, EqOn (d.result H G n) (d'.result H' G' n) Ω

end Device

end

/-! ## Pricing -/

/-- A tariff on positive multi-degrees, with sum law required to have slack
(`reserve`). This largely governs the gain on nonlinear terms like flux.
`w` is a working cost that can itself overestimate the actual one. -/
structure PayScale (σ : Type) where
  degrees : Set (MI σ)
  fee : MI σ → ℝ
  reserve : ℝ
  w : ℝ

section

variable {σ : Type}

namespace PayScale

variable (T : PayScale σ)

/-- Tariff conditions, given the downset `D` and base cost `w` of a session. -/
structure Fits (D : Set (MI σ)) (w : ℝ) : Prop where
  down : MI.Down T.degrees
  subset : T.degrees ⊆ D
  cost : w ≤ T.w
  reserve : 100 * T.w ≤ T.reserve
  split {m n : MI σ} : m ≠ 0 → n ≠ 0 → m + n ∈ T.degrees →
    T.fee (m+n) + T.reserve ≤ T.fee m + T.fee n

variable [Zoom] {X : Type} (S : Set X)

/-- All positive degrees through tariff pay the fee. -/
def Pays (F : Series σ (X → KC)) : Prop :=
  ∀ n ∈ T.degrees, n ≠ 0 → PriceOn S (T.fee n) (F n)

/-- Difference hypothesis, with extra bulk at the head.
There is no sign condition on the price increment `δ`. -/
structure Delta (δ : ℝ) (F F' : Series σ (X → KC)) : Prop where
  left : T.Pays S F
  right : T.Pays S F'
  head : PriceOn S (δ + 100 * T.w) (F 0 - F' 0)
  pos : ∀ n ∈ T.degrees, n ≠ 0 → PriceOn S (T.fee n + δ) (F n - F' n)

end PayScale

namespace Device

variable [Zoom] {i : Type} [Finite i] [Finite σ]
variable (d : Device i) (Ω : Port) (T : PayScale σ)

structure Paid (ε : ℝ) (H : Series σ (OP i)) : Prop where
  turn : T.Pays Ω (d.turn H)
  gen (ℓ) : ∀ n ∈ T.degrees, n ≠ 0 →
    Above Ω (T.fee n - 10 * T.w) (d.gen H ℓ n)
  flux (ℓ) : ∀ n ∈ T.degrees, n ≠ 0 →
    PriceOn Ω (T.fee n + T.reserve - 15 * T.w) (flux H (d.gen H) ℓ n)
  correction : ∀ n ∈ T.degrees, n ≠ 0 →
    PriceOn Ω (T.fee n + T.reserve - 25 * T.w) (d.turn H n - meanS H n)
  rate (k ℓ : ℕ) : ∀ n ∈ T.degrees, n ≠ 0 →
    Above Ω (T.fee n - 100 * T.w + k * ε) (d.trial H k ℓ n - d.gen H ℓ n)

structure PaidLip (δ : ℝ) (H H' : Series σ (OP i)) : Prop where
  turn : T.Delta Ω δ (d.turn H) (d.turn H')
  gen (ℓ) : ∀ n ∈ T.degrees, n ≠ 0 →
    Above Ω (T.fee n - 10 * T.w + δ) (d.gen H ℓ n - d.gen H' ℓ n)
  flux (ℓ) : ∀ n ∈ T.degrees, n ≠ 0 →
    PriceOn Ω (T.fee n + T.reserve - 15 * T.w + δ)
      (flux H (d.gen H) ℓ n - flux H' (d.gen H') ℓ n)
  correction : ∀ n ∈ T.degrees, n ≠ 0 →
    PriceOn Ω (T.fee n + T.reserve - 25 * T.w + δ)
      ((d.turn H n - meanS H n) - (d.turn H' n - meanS H' n))

end Device

end

/-! ## Evaluation -/

section

variable [Zoom] {σ : Type} [Finite σ]

/-- Tariff for evaluation, with slope `c` and raw reserve `r`. -/
def PayScale.linear (m : ℕ) (w r c : ℝ) : PayScale σ where
  degrees := { n | n.size ≤ m }
  fee n := c * n.size + r + 1000 * w
  reserve := r + 1000 * w
  w := w

/-- Evaluation through degree `m`, giving a passage to precision `c * (m+1)`. -/
structure Device.Evaluates {i : Type} [Finite i] (d : Device i)
    (Ω : Port) (B : Guard i) (m : ℕ) (w r c : ℝ) (H : Series σ (OP i)) : Prop where
  claim : (d.passage m H).Claim Ω w r (c * (m+1)) d B (H.eval m) ((d.turn H).eval m)
  priceG (ℓ : ℕ) : Above Ω ((ℓ+1) * c) ((d.passage m H).G ℓ)
  priceV (ℓ : ℕ) : PriceOn Ω ((ℓ+1) * c) ((d.passage m H).V ℓ)

end

/-! ## Grammatical solver -/

section

variable [Zoom] {β σ : Type} [Finite σ]

/-- Single-axis conclusion. -/
structure Frame.Solved {i : Type} [Finite i] (A : Frame β σ (Clock i))
    (d : β → Device i) (B : β → Guard i) (Q : β → OH)
    (H : β → Series σ (OP i)) : Prop where
  session (b) : (d b).Session A.degrees (A.Ω b) A.w A.ε (B b) (Q b) (H b)
  gen (ℓ) : ∀ n ∈ A.degrees, A.G n (fun b => (d b).gen (H b) ℓ n)
  flux (ℓ) : ∀ n ∈ A.degrees, A.G n (fun b => inert (flux (H b) ((d b).gen (H b)) ℓ n))
  turn : A.Start Q (fun b => ((d b).turn (H b)).map inert)

variable {α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]

/-- Input to an axis along the stack, with other shifts frozen. -/
def Rig.input (L : Rig ι) (H : Series σ (GO ι)) (a : α) (θ : Clocks ι) :
    Series σ (OP (ι a)) := focusS a (L.cut H (Iio a)) θ

/-- Conclusion for a stack. -/
structure Frame.Averaged (A : Frame β σ (Clocks ι))
    (L : β → Rig ι) (B : β → Guards ι) (Q : β → OH)
    (H : β → Series σ (GO ι)) : Prop where
  session (b a θ) :
    ((L b).dev a θ).Session A.degrees (A.Ω b) A.w A.ε (B b a θ) (Q b) ((L b).input (H b) a θ)
  gen (a ℓ) : A.Script (fun b => (L b).chainGen (H b) a ℓ)
  flux (a ℓ) : A.Script (fun b => (L b).chainFlux (H b) a ℓ)
  cut {s} : IsLowerSet s → A.Start Q (fun b => (L b).cut (H b) s)
  free {s} : IsLowerSet s → ∀ b n, Clocks.Free s ((L b).cut (H b) s n)

section At

variable (a : α) (d : Clocks ι → Device (ι a)) (H : Series σ (GO ι))

/-- Axis update singling out just the device at that axis (like `Rig.step`). -/
def axisTurn : Series σ (GO ι) :=
  ⟨fun n (θ, z) => (d θ).turn (focusS a H θ) n z⟩

def axisGen (ℓ : ℕ) : Series σ (GO ι) :=
  ⟨fun n (θ, z) => (d θ).gen (focusS a H θ) ℓ n (θ a, z)⟩

def axisFlux (ℓ : ℕ) : Series σ (GO ι) :=
  ⟨fun n (θ, z) => flux (focusS a H θ) ((d θ).gen (focusS a H θ)) ℓ n z⟩

end At

/-- Conclusion for a single axis in a stack. -/
structure Frame.AxisAverage (A : Frame β σ (Clocks ι)) (a : α)
    (d : β → Clocks ι → Device (ι a)) (B : β → Clocks ι → Guard (ι a))
    (Q : β → OH) (H : β → Series σ (GO ι)) : Prop where
  session (b θ) :
    (d b θ).Session A.degrees (A.Ω b) A.w A.ε (B b θ) (Q b) (focusS a (H b) θ)
  gen (ℓ) : A.Script (fun b => axisGen a (d b) (H b) ℓ)
  flux (ℓ) : A.Script (fun b => axisFlux a (d b) (H b) ℓ)
  turn : A.Start Q (fun b => axisTurn a (d b) (H b))
  free (b n) : Clocks.Free (Iic a) (axisTurn a (d b) (H b) n)

end

class SolverTheory : Prop where
  /-- Solve a single axis from the frame hypotheses. -/
  solve [Zoom] {β σ i : Type} [Finite σ] [Finite i]
    {A : Frame β σ (Clock i)} {d B Q H} :
    A.Single d B Q → A.Start Q H → A.Solved d B Q H

  /-- Solve along the stack from the frame hypotheses. -/
  average [Zoom] {β σ α : Type} [Finite σ] [LinearOrder α] [Finite α]
    {ι : α → Type} [∀ a, Finite (ι a)]
    {A : Frame β σ (Clocks ι)} {L B Q H} :
    A.Armed L B Q → A.Start Q H → A.Averaged L B Q H

  /-- Solve at an individual axis in the stack. -/
  average_at [Zoom] {β σ α : Type} [Finite σ] [LinearOrder α] [Finite α]
    {ι : α → Type} [∀ a, Finite (ι a)]
    {A : Frame β σ (Clocks ι)} {a d B Q H} :
    A.At a d B Q → A.Master → A.Start Q H →
    (∀ b n, Clocks.Free (Iio a) (H b n)) → A.AxisAverage a d B Q H

  /-- Prices given a tariff. -/
  pay [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {d : Device i} {D Ω w ε B Q H} {T : PayScale σ} :
    d.Session D Ω w ε B Q H → T.Fits D w → T.Pays (over Ω) H → d.Paid Ω T ε H

  /-- Prices for differences; the head is allowed to vary. -/
  lip [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {d : Device i} {D Ω w ε B Q Q' H H' δ} {T : PayScale σ} :
    d.Session D Ω w ε B Q H → d.Session D Ω w ε B Q' H' →
    T.Fits D w → T.Delta (over Ω) δ H H' → d.PaidLip Ω T δ H H'

  /-- Evaluation with explicit passage. -/
  eval [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {d : Device i} {D : Set (MI σ)} {Ω v ε B Q H} {m : ℕ} {w r c : ℝ} :
    d.Session D Ω v ε B Q H → (∀ n : MI σ, n.size ≤ m → n ∈ D) →
    v ≤ w → 100 * w ≤ r → 0 ≤ c → (PayScale.linear m w r c).Pays (over Ω) H →
    d.Evaluates Ω B m w r c H

  /-- Local uniqueness from a common guard. -/
  unique [Zoom] {σ i : Type} [Finite σ] [Finite i]
    {d d' : Device i} {D : Set (MI σ)} {Ω H H' G G' Q} {w ε : ℝ} {B : Guard i} :
    d.Equation D Ω H G → d'.Equation D Ω H' G' →
    MI.Down D → Wide w Ω → 0 < ε → B.Secures Ω w ε d Q →
    EqOn (H 0) (inert Q) (over Ω) →
    EqOn d.χ d'.χ Ω → (∀ j k, EqOn (d.M j k) (d'.M j k) Ω) →
    (∀ n ∈ D, EqOn (H n) (H' n) (over Ω)) →
    (∀ ℓ, ∀ n ∈ D, B.Admit Ω (G ℓ n)) →
    (∀ ℓ, ∀ n ∈ D, B.Admit Ω (G' ℓ n)) →
    d.Matches D Ω H G d' H' G'

  /-- Companion to `PassageTheory.stability`: also the fluxes match to
  high accuracy. -/
  stabilityV [Zoom] {i : Type} [Finite i] {d : Device i} {B : Guard i} {P P' : Passage i}
    {H H' : OP i} {J J' Q : OH} {Ω : Port} {w r e p ε : ℝ} :
    P.Claim Ω w r e d B H J → P'.Claim Ω w r e d B H' J' →
    Passage.Room Ω w r →
    (∀ z ∈ Ω, Hol Q (disc (10 * w) z)) →
    PriceOn Ω r (Clock.mean H - Q) →
    B.Secures Ω w ε d Q → 0 < ε →
    Above Ω p (H - H') →
    ∀ ℓ, PriceOn Ω (min e (p + r - 40 * w)) (P.V ℓ - P'.V ℓ)

namespace Frame.Single
export SolverTheory (solve)
end Frame.Single

namespace Frame.Armed
export SolverTheory (average)
end Frame.Armed

namespace Frame.At
export SolverTheory (average_at)
end Frame.At

namespace Device.Session
export SolverTheory (pay lip eval)
end Device.Session

namespace Device.Equation
export SolverTheory (unique)
end Device.Equation

namespace Passage.Claim
export SolverTheory (stabilityV)
end Passage.Claim

/-! ## Restriction -/

namespace Device

variable [Zoom] {i σ : Type} [Finite i] [Finite σ]
  {d : Device i} {D : Set (MI σ)} {Ω : Port}
  {H : Series σ (OP i)} {G : ℕ → Series σ (OP i)}

theorem Session.equation {w ε B Q} (h : d.Session D Ω w ε B Q H) :
    d.Equation D Ω H (d.gen H) where
  wellG ℓ n hn := ⟨_, h.gen.wellG ℓ n hn⟩
  boundG := h.gen.boundG
  fault := h.fault

theorem Equation.restrict (h : d.Equation D Ω H G) {D' Ω'}
    (hd : D' ⊆ D) (hΩ : Ω' ⊆ Ω) :
    d.Equation D' Ω' H G where
  wellG ℓ n hn := (h.wellG ℓ n (hd hn)).imp fun _ hw => hw.restrict (preimage_mono hΩ) le_rfl
  boundG ℓ n hn := (h.boundG ℓ n (hd hn)).imp fun _ hb => hb.subset (preimage_mono hΩ)
  fault ℓ n hn := (h.fault ℓ n (hd hn)).mono (preimage_mono hΩ)

theorem Matches.turn {d' H'} (h : d.Matches D Ω H (d.gen H) d' H' (d'.gen H')) :
    ∀ n ∈ D, EqOn (d.turn H n) (d'.turn H' n) Ω := by
  rw [turn_eq, turn_eq]
  exact h.result

end Device

/-! ## Pricing the stack -/

variable [Zoom] {β σ α : Type} [LinearOrder α] {ι : α → Type}
variable {T : PayScale σ} {δ : ℝ}

namespace PayScale

omit [Zoom] in
theorem linear_fits [Finite σ] {D : Set (MI σ)} {m : ℕ} {v w r c : ℝ}
    (hm : ∀ n : MI σ, n.size ≤ m → n ∈ D)
    (hw : 0 ≤ w) (hv : v ≤ w) (hr : 100 * w ≤ r) :
    (linear m w r c).Fits D v where
  down := ⟨by simp [linear], fun hn h => (MI.size_mono h).trans hn⟩
  subset := fun _ hn => hm _ hn
  cost := hv
  reserve := by simp only [linear]; linarith
  split := by
    intros
    simp only [linear, MI.size_add, Nat.cast_add, mul_add]
    exact le_of_eq (by abel)

variable {Ω : Port} {H H' : Series σ (GO ι)}

theorem Pays.focus (h : T.Pays (over Ω) H) (a) (θ) :
    T.Pays (over Ω) (focusS a H θ) :=
  fun n hn hn' _ hz => h n hn hn' _ hz

theorem Delta.focus (h : T.Delta (over Ω) δ H H') (a) (θ) :
    T.Delta (over Ω) δ (focusS a H θ) (focusS a H' θ) where
  left := h.left.focus a θ
  right := h.right.focus a θ
  head _ hz := h.head _ hz
  pos n hn hn' _ hz := h.pos n hn hn' _ hz

variable [Finite σ] [∀ a, Finite (ι a)] {L : Rig ι}

theorem Pays.step {a}
    (h : ∀ θ, T.Pays Ω ((L.dev a θ).turn (focusS a H θ))) :
    T.Pays (over Ω) (L.step a H) :=
  fun n hn hn' x hz => h x.1 n hn hn' x.2 hz

theorem Delta.step {a}
    (h : ∀ θ, T.Delta Ω δ ((L.dev a θ).turn (focusS a H θ))
      ((L.dev a θ).turn (focusS a H' θ))) :
    T.Delta (over Ω) δ (L.step a H) (L.step a H') where
  left := .step (fun θ => (h θ).left)
  right := .step (fun θ => (h θ).right)
  head x hz := (h x.1).head x.2 hz
  pos n hn hn' x hz := (h x.1).pos n hn hn' x.2 hz

end PayScale

namespace Frame.Averaged

variable [SolverTheory] [Finite σ] [Finite α] [∀ a, Finite (ι a)]
variable {A : Frame β σ (Clocks ι)}
  {L : β → Rig ι} {B : β → Guards ι} {Q Q' : β → OH} {H H' : β → Series σ (GO ι)}
variable (h : A.Averaged L B Q H)

include h

theorem pay_cut (b : β) (ht : T.Fits A.degrees A.w) (hp : T.Pays (over (A.Ω b)) (H b))
    {s} (hs : IsLowerSet s) :
    T.Pays (over (A.Ω b)) ((L b).cut (H b) s) := by
  induction s, hs using Clocks.cutInduction with
  | empty => rwa [Rig.cut_empty]
  | step a ih =>
    rw [Rig.cut_Iic]
    exact .step fun θ => ((h.session b a θ).pay ht (ih.focus a θ)).turn

theorem lip_cut (h' : A.Averaged L B Q' H')
    (b : β) (ht : T.Fits A.degrees A.w) (hp : T.Delta (over (A.Ω b)) δ (H b) (H' b))
    {s} (hs : IsLowerSet s) :
    T.Delta (over (A.Ω b)) δ ((L b).cut (H b) s) ((L b).cut (H' b) s) := by
  induction s, hs using Clocks.cutInduction with
  | empty => rwa [Rig.cut_empty, Rig.cut_empty]
  | step a ih =>
    rw [Rig.cut_Iic, Rig.cut_Iic]
    exact .step fun θ =>
      ((h.session b a θ).lip (h'.session b a θ) ht (ih.focus a θ)).turn

theorem pay (b : β) (ht : T.Fits A.degrees A.w) (hp : T.Pays (over (A.Ω b)) (H b))
    (a) (θ) :
    ((L b).dev a θ).Paid (A.Ω b) T A.ε ((L b).input (H b) a θ) :=
  (h.session b a θ).pay ht ((h.pay_cut b ht hp (isLowerSet_Iio a)).focus a θ)

theorem lip (h' : A.Averaged L B Q' H')
    (b : β) (ht : T.Fits A.degrees A.w) (hp : T.Delta (over (A.Ω b)) δ (H b) (H' b))
    (a) (θ) :
    ((L b).dev a θ).PaidLip (A.Ω b) T δ ((L b).input (H b) a θ) ((L b).input (H' b) a θ) :=
  (h.session b a θ).lip (h'.session b a θ) ht ((h.lip_cut h' b ht hp (isLowerSet_Iio a)).focus a θ)

theorem eval (b : β) {m : ℕ} {w r c : ℝ}
    (hm : ∀ n : MI σ, n.size ≤ m → n ∈ A.degrees)
    (hw : A.w ≤ w) (hr : 100 * w ≤ r) (hc : 0 ≤ c)
    (hp : (PayScale.linear m w r c).Pays (over (A.Ω b)) (H b))
    (a) (θ) :
    ((L b).dev a θ).Evaluates (A.Ω b) (B b a θ) m w r c ((L b).input (H b) a θ) := by
  have s := h.session b a θ
  have hw' := s.ε_pos.le.trans (s.ε_le.trans hw)
  exact s.eval hm hw hr hc
    ((h.pay_cut b (PayScale.linear_fits hm hw' hw hr) hp (isLowerSet_Iio a)).focus a θ)

end Frame.Averaged

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
