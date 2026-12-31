module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg.OAverageCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory

/-!
# Raw optical passage across one step

Companion to `Raw` vacuum rules. See also ADS (bchirp “Optical equation”,
breact). To reuse a layer through different calculations, we have a
certificate for its optical behaviour. In particular it allows us to
certify the desired accuracy **without** having to match generators
exactly across such calculations.

The certificate consists of explicit witnesses to the averaging equations
(see `Core`) through an error price. It works with analytic profiles on a
phase domain Ω. There is no formal series or grading in the proposition
itself. `Passage` is the witness data; `Passage.Claim` says it checks out.
We also expose the witness data used with the series solver.

`PassageTheory` has homotopy and Lipschitz consequences. In particular,
even in comparing two certificates with different errors, we have a
stability estimate for the **gain over just taking the mean**. Another
estimate applies this to compare two metric passes, for `Raw.Step.Light`.
As in the vacuum case, a Lipschitz gain can then be maintained across layers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Raw (PriceOn Above)
open Set

section

variable [Zoom]

/-- Witness data for a passage across a single axis. Coefficients for
`G` (generator) and `V` (mean correction) in powers `t^ℓ` and `t^(ℓ+1)`
of homotopy time, respectively. -/
structure Passage (i : Type) where
  cap : ℕ
  G : ℕ → OP i
  V : ℕ → OH

variable {i : Type}

namespace Passage

/-- Generator at time `t`. -/
def gen (P : Passage i) (t : K) : OP i :=
  ∑ ℓ ∈ Finset.range P.cap, t^ℓ • P.G ℓ

/-- Mean correction at time `t`. -/
def addend (P : Passage i) (t : K) : OH :=
  ∑ ℓ ∈ Finset.range P.cap, t^(ℓ+1) • P.V ℓ

/-- Trace adjustment at the end. -/
def tax (P : Passage i) (D : Device i) : OH :=
  trace D.M (P.addend 1)

variable [Finite i]

/-- Moving Hamiltonian: mean + (1-t) oscillation + mean correction. -/
def ham (P : Passage i) (H : OP i) (t : K) : OP i :=
  inert (Clock.mean H) + (1 - t) • Clock.osc H + inert (P.addend t)

theorem ham_zero (P : Passage i) (H : OP i) : P.ham H 0 = H := by
  rw [ham, sub_zero, one_smul, Clock.osc, add_sub_cancel, addend]
  simp only [zero_pow (Nat.succ_ne_zero _), zero_smul, Finset.sum_const_zero,
    inert_zero, add_zero]

theorem ham_one (P : Passage i) (H : OP i) :
    P.ham H 1 = inert (Clock.mean H + P.addend 1) := by
  rw [ham, sub_self, zero_smul, add_zero]
  rfl

/-- Equation right side for the V-coefficients. -/
def flux (P : Passage i) (H : OP i) (ℓ : ℕ) : OH :=
  ((ℓ : KC) + 1)⁻¹ • Clock.mean (br (Clock.osc H) (diff P.G ℓ))

/-- Equation left side (target 0) for the G-coefficients. -/
def fault (P : Passage i) (D : Device i) (H : OP i) (ℓ : ℕ) : OP i :=
  br (inert (Clock.mean H)) (P.G ℓ) +
  (∑ j ∈ Finset.range ℓ, br (inert (P.V j)) (P.G (ℓ - 1 - j))) +
  inert D.χ * ((if ℓ = 0 then Clock.osc H else 0) + Clock.osc (br (Clock.osc H) (diff P.G ℓ)))

/-- Optical certificate. It relates the new effective Hamiltonian `J` to
the preceding `H` by the averaging equations for the device `D`.

* `Ω` : phase domain (using all shifts over it).
* `w` : width / crude cost parameter.
* `r` : reserve, a price for witness data and the oscillation; also an
  extra price on the flux error (this helps handle the trace cost).
* `e` : precision, a price for errors.
* `B` : guard; in particular the generator is admitted for its inverse bound.
-/
structure Claim (P : Passage i) (Ω : Port) (w r e : ℝ) (D : Device i) (B : Guard i)
    (H : OP i) (J : OH) : Prop where
  short : ∀ ℓ, P.cap ≤ ℓ → P.G ℓ = 0 ∧ P.V ℓ = 0
  admitG : ∀ ℓ, B.Admit Ω (P.G ℓ)
  well : Well w (over Ω) H
  wellG : ∀ ℓ, Well w (over Ω) (P.G ℓ)
  wellV : ∀ ℓ, Well w Ω (P.V ℓ)
  price : Above Ω (-w) H
  priceM : ∀ j k, PriceOn Ω (-w) (D.M j k)
  osc : Above Ω r (Clock.osc H)
  smallG : ∀ ℓ, Above Ω r (P.G ℓ)
  smallV : ∀ ℓ, PriceOn Ω r (P.V ℓ)
  flux : ∀ ℓ, PriceOn Ω (e + r) (P.V ℓ - P.flux H ℓ)
  fault : ∀ ℓ, Above Ω e (P.fault D H ℓ)
  result : PriceOn Ω e (J - (1 - P.tax D) * (Clock.mean H + P.addend 1))

end Passage

/-! ## Changing domains etc. -/

theorem Well.restrict {X R Y S : Type} [Sub X] [Prices X] [Arcs X] [Arcs Y]
    [Reps X R] [Reps Y S] {w w' : ℝ} {U U' : Set X} {f : X → Y}
    (h : Well w U f) (hU : U' ⊆ U) (hw : w ≤ w') :
    Well w' U' f where
  lifts := by
    obtain ⟨F, hF⟩ := h.lifts
    exact ⟨F, fun _ hx => hF (hU hx)⟩
  hol x hx := by
    intro u ha hd
    exact h.hol x (hU hx) ha (fun _ ht => disc_anti hw (hd ht))

variable {Ω Ω' : Port}

theorem Guard.Admit.restrict [Finite i] {B : Guard i} {F : OP i} (h : B.Admit Ω F)
    (hs : Ω' ⊆ Ω) : B.Admit Ω' F where
  good := h.good
  hard := ⟨fun _ hz => h.hard.mean (hs hz), fun _ hz => h.hard.support ⟨hs hz.1, hz.2⟩⟩

namespace Passage.Claim

variable [Finite i] {D : Device i} {B : Guard i} {H : OP i} {J : OH}
variable {P : Passage i} {w r e : ℝ}

theorem restrict (h : P.Claim Ω w r e D B H J) {w' r' e' : ℝ}
    (hs : Ω' ⊆ Ω) (hw : w ≤ w') (hr : r' ≤ r) (he : e' ≤ e) :
    P.Claim Ω' w' r' e' D B H J :=
  let hs' : (over Ω' : Set (Clock i × OpticK.Phase 4)) ⊆ over Ω := fun _ hz => hs hz
  { short := h.short
    admitG ℓ := (h.admitG ℓ).restrict hs
    well := h.well.restrict hs' hw
    wellG ℓ := (h.wellG ℓ).restrict hs' hw
    wellV ℓ := (h.wellV ℓ).restrict hs hw
    price := (h.price.subset hs').mono (neg_le_neg hw)
    priceM j k := ((h.priceM j k).subset hs).mono (neg_le_neg hw)
    osc := (h.osc.subset hs').mono hr
    smallG ℓ := ((h.smallG ℓ).subset hs').mono hr
    smallV ℓ := ((h.smallV ℓ).subset hs).mono hr
    flux ℓ := ((h.flux ℓ).subset hs).mono (add_le_add he hr)
    fault ℓ := ((h.fault ℓ).subset hs').mono he
    result := (h.result.subset hs).mono he }

theorem switch (h : P.Claim Ω w r e D B H J)
    {D' : Device i} {B' : Guard i}
    (hχ : EqOn D.χ D'.χ Ω) (hm : ∀ j k, EqOn (D.M j k) (D'.M j k) Ω)
    (ha : ∀ ℓ, B'.Admit Ω (P.G ℓ)) :
    P.Claim Ω w r e D' B' H J :=
  { h with
    admitG := ha
    priceM j k := (h.priceM j k).congr (hm j k)
    fault ℓ := (h.fault ℓ).congr <| by
      intro z hz
      simp only [Passage.fault, Pi.add_apply, Pi.mul_apply, inert]
      rw [hχ (show z.2 ∈ Ω from hz)]
    result := h.result.congr <| by
      intro z hz
      simp only [Pi.sub_apply, Pi.mul_apply, tax, trace, show ∀ j k, D.M j k z = D'.M j k z from
        fun j k => hm j k hz] }

end Passage.Claim

/-! ## Series recipe -/

variable {σ : Type} [Finite σ]

/-- Passage data at a given degree of truncation. -/
def Device.passage [Finite i] (D : Device i) (d : ℕ) (H : Series σ (OP i)) :
    Passage i where
  cap := d
  G ℓ := if ℓ < d then (D.gen H ℓ).eval d else 0
  V ℓ := if ℓ < d then (flux H (D.gen H) ℓ).eval d else 0

/-- Recipe for peeling across axis `a` in a stack, given the full input `H`.
Here `θ` gives the shifts at slower axes. -/
def Rig.passage {α : Type} [LinearOrder α] [Finite α] {ι : α → Type} [∀ a, Finite (ι a)]
    (L : Rig ι) (d : ℕ) (H : Series σ (GO ι)) (a : α) (θ : Clocks ι) :
    Passage (ι a) :=
  (L.dev a θ).passage d (focusS a (L.cut H (Iio a)) θ)

end

/-! ## Properties

Homotopy: the moving Hamiltonian `ham` has high-priced drift at uncut
points.


Lipschitz properties:

1. `quiet`: gain over mean is small when oscillation is small.
2. `stability`: stability of the gain, using the guard estimate with respect
   to an unperturbed `Q`; we require the input mean in one calculation
   still close to `Q`.
3. `light_skip`: version of (1) for comparison to the metric momentum square.
4. `light`: version of (2) as needed for `Raw.Step.Light`. If we already have
   the Lip gain over bare momentum square in the preceding layer, the
   new step maintains it. In particular, this uses the fact that averaging
   on the metric drops `Y`.
-/

section

variable [Zoom] {i : Type} [Finite i]

/-- Price and domain parameters for stability estimates. -/
structure Passage.Room (Ω : Port) (w r : ℝ) : Prop where
  pos : 0 < w
  wide : Wide w Ω
  le : 100 * w ≤ r

/-- Bare momentum square. -/
def MetricForm (Q : MF → OH) : Prop :=
  ∀ g z, Q g z =
    ∑ j, ∑ k, (g z.1)⁻¹ j k * (z.2 j : KC) * (z.2 k : KC)

/-- Assumptions on metric and oscillatory correction over the comparison domain.
One can take for `U` just the projection of the phase domain. -/
structure Passage.Fit (U : Set K4) (w r : ℝ) (g : MF) (Y : MP i) : Prop where
  patch : ∀ x ∈ U, Raw.Patch w g x
  mean_zero : Clock.mean Y = 0
  lifts : Lifts Y
  small : Above U r Y

end

open Passage (Room Fit)

class PassageTheory : Prop where
  /-- Hamiltonian drift at a phase point where the device cutoff is one,
  or where the oscillation actually vanishes. -/
  homotopy :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P : Passage i}
      {H : OP i} {J : OH} {Ω : Port} {w r e : ℝ},
      P.Claim Ω w r e D B H J → Room Ω w r →
      ∀ {t : K}, Price 0 t → ∀ θ z, z ∈ Ω →
      (D.χ z = 1 ∨ EqOn (Clock.osc H) 0 (over (disc w z))) →
      Price e (difZ (fun s => P.ham H s (θ, z)) t 1 +
        br (P.gen t) (P.ham H t) (θ, z))

  quiet :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P : Passage i}
      {H : OP i} {J : OH} {Ω : Port} {w r e p : ℝ},
      P.Claim Ω w r e D B H J → Room Ω w r →
      Above Ω p (Clock.osc H) →
      PriceOn Ω (min e (p + r - 50 * w)) (J - Clock.mean H)

  tax_price :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P : Passage i}
      {H : OP i} {J : OH} {Ω : Port} {w r e : ℝ},
      P.Claim Ω w r e D B H J → Room Ω w r →
      PriceOn Ω (r - 10 * w) (P.tax D)

  stability :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P P' : Passage i}
      {H H' : OP i} {J J' Q : OH} {Ω : Port} {w r e p ε : ℝ},
      P.Claim Ω w r e D B H J → P'.Claim Ω w r e D B H' J' →
      Room Ω w r →
      (∀ z ∈ Ω, Hol Q (disc (10 * w) z)) →
      PriceOn Ω r (Clock.mean H - Q) →
      B.Secures Ω w ε D Q → 0 < ε →
      Above Ω p (H - H') →
      (∀ ℓ, Above Ω (min e p - 20 * w) (P.G ℓ - P'.G ℓ)) ∧
      PriceOn Ω (min e (p + r - 50 * w)) ((J - Clock.mean H) - (J' - Clock.mean H'))

  small :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P : Passage i}
      {H : OP i} {J Q : OH} {Ω : Port} {w r e p ε : ℝ},
      P.Claim Ω w r e D B H J → Room Ω w r →
      (∀ z ∈ Ω, Hol Q (disc (10 * w) z)) →
      PriceOn Ω r (Clock.mean H - Q) →
      B.Secures Ω w ε D Q → 0 < ε →
      Above Ω p (Clock.osc H) →
      (∀ ℓ, Above Ω (min e p - 20 * w) (P.G ℓ)) ∧
      (∀ ℓ, PriceOn Ω (min e p + r - 10 * w) (P.V ℓ)) ∧
      PriceOn Ω (min e p + r - 20 * w) (P.tax D)

  light_skip :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P : Passage i}
      {H : OP i} {J Z : OH} {Q : MF → OH} {g : MF} {Y : MP i}
      {U : Set K4} {Ω : Port} {w r e p gain : ℝ},
      P.Claim Ω w r e D B H J →
      Room Ω w r → MapsTo Prod.fst Ω U → PriceOn Ω (-w) Prod.snd →
      MetricForm Q → Fit U w r g Y →
      0 ≤ gain → gain ≤ r - 100 * w →
      p + gain ≤ e → Above U p Y →
      (∀ θ, PriceOn Ω (p + gain) (freeze H θ - Q (g + freeze Y θ) - Z)) →
      PriceOn Ω (p + gain) (J - Q g - Z)

  light :
    ∀ [Zoom] {i : Type} [Finite i] {D : Device i} {B : Guard i} {P P' : Passage i}
      {H H' : OP i} {J J' : OH} {Q : MF → OH} {g g' : MF} {Y Y' : MP i}
      {U : Set K4} {Ω : Port} {w r e p gain ε : ℝ},
      P.Claim Ω w r e D B H J → P'.Claim Ω w r e D B H' J' →
      Room Ω w r → MapsTo Prod.fst Ω U → PriceOn Ω (-w) Prod.snd →
      MetricForm Q → Fit U w r g Y → Fit U w r g' Y' →
      PriceOn Ω r (Clock.mean H - Q g) →
      B.Secures Ω w ε D (Q g) → 0 < ε →
      0 ≤ gain → gain ≤ r - 100 * w →
      p + gain ≤ e → PriceOn U p (g - g') → Above U p (Y - Y') →
      (∀ θ, PriceOn Ω (p + gain)
        ((freeze H θ - Q (g + freeze Y θ)) - (freeze H' θ - Q (g' + freeze Y' θ)))) →
      PriceOn Ω (p + gain) ((J - Q g) - (J' - Q g'))

namespace Passage.Claim
export PassageTheory (homotopy quiet tax_price stability small light_skip light)
end Passage.Claim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Avg
