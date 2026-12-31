module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsBands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsLamp

/-!
# Slot estimates and forecasts

Analysis of a single ordinary slot for the critical action (ADS
Xflat, Xray).

* In addition to size estimates on a band we need good models,
  applicable in particular for freezing, comparing to flat Fourier
  series, and for computing in moving frames.
* The `Forecast` gives this via a common "wave plus elliptic"
  representation for various band-filtered fields. We allow the
  action of the Hessian itself before filtering.
* We also need estimates in the breach regime (band above a time
  frequency cutoff). These include the overflow band.
* Finally, we localize the estimates for use in ray tubes on
  crossing sessions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Micro Ultra RM Years Action Front
open scoped Matrix

variable {I : Type}

/-- Rake resolution operator (square of spatial cutoff). -/
def rakeSquare (p : ℝ) : COp WaveIx WaveIx :=
  MatOp.diag fun j => rakeDiag p j.1.2

inductive Turn where
  | plain
  | struck

namespace Turn

/-- Slot field (possibly acted upon by the Hessian). -/
def field [KitPt] (w : Turn) : RunField → RawField :=
  match w with
  | .plain => fun x => injectPair x
  | .struck => fun x => opK (injectPair x)

variable [StagePt] [KitSym]

/-- Transform selector symbol accordingly. -/
def baseSym (w : Turn) (a : FSym RawIx I) : FSym RawIx I :=
  match w with
  | .plain => a
  | .struck => fun y ξ => a y ξ * stageSym symK y ξ

def waveSym (w : Turn) (a : FSym RawIx I) : FSym WaveIx I :=
  fun y ξ => w.baseSym a y ξ * stageSym symU y ξ

end Turn

variable [Request] [Design] [Scene]

structure Modest [Kit] (x : Hy RunField) : Prop extends Acceptable x where
  bound : DNorm x ≲[faint] 1

theorem Player.modest [Kit] {i : HPane} {x : Hy RunField}
    (h : Player i x) : Modest x :=
  ⟨h.toAcceptable, h.bound⟩

/-- To get a discount on the elliptic remainder it suffices to have
no significant elliptic spectrum except at sufficiently low frequencies.
We package here the cases of a pure wave or a soft full input. -/
def Discount (p : Hy ℝ) (x : Hy RunField) : Prop :=
  Moot (ellPart x) ∨
    ∃ q : Hy ℝ, (q ≲[faint] p ^ (0.5 : ℝ)) ∧ Confined lam q x

/-- Price for a band-filtered ordinary slot. -/
abbrev SlotPrice [Fintype I] (p : Hy ℝ) (y : Hy (CField I)) : Prop :=
  Mixed faint (p ^ (0.5 : ℝ)) (p ^ (0.5 : ℝ)) (p ^ (1.5 : ℝ)) (p ^ 2) y

/-- Estimates at elliptic size `Z` at band `p`. -/
abbrev EllPrice [Fintype I] (p Z : Hy ℝ) (y : Hy (CField I)) : Prop :=
  Mixed faint Z (p ^ (0.5 : ℝ) * Z) (p ^ (1.5 : ℝ) * Z) (p ^ 2 * Z) y

/-- One prediction. -/
structure Predict [Stage] [KitSym] [Kit] [Fintype I]
    (p : Hy ℝ) (x : Hy RunField) (g : Hy RawField)
    (w : Turn) (O : Hy (COp RawIx I)) (a : Hy (FSym RawIx I))
    (A : Hy (COp WaveIx I)) (B : Hy (COp RawIx I)) : Prop where
  wave (n : ℕ) :
    Snap .cyl .base (p ^ (0.5 : ℝ)) p 1 n 1 A (expand p (w.waveSym a))
  ell (n : ℕ) :
    Snap .cyl .base 1 p 1 n 1 B (expand p (w.baseSym a))
  error : EllPrice p p⁻¹ (O (w.field x) - (A (wavePart x) + B g))
  price : SlotPrice p (A (wavePart x))
  narrow : Ev (∀ y, (∀ i, slam i.1.2 ∈ Set.Icc (p / 65536) (65536 * p) →
    y i = wavePart x i) → Function.support y ⊆ Function.support (wavePart x) →
    A y = A (wavePart x))
  square : Ev (A (rakeSquare p (wavePart x)) = A (wavePart x))

/-- Common elliptic input and simultaneous representations. -/
structure Forecast [Stage] [KitSym] [Kit]
    (p : Hy ℝ) (x : Hy RunField) (g : Hy RawField) : Prop where
  price : EllPrice p 1 g
  discounted (dsc : Discount p x) : wnorm 1 g ≲[faint] p ^ (-0.5 : ℝ)
  finite : Ev (FinSupp g)
  predict {I : Type} [Fintype I]
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (w : Turn) :
    ∃ A B, Predict p x g w O a A B

/-- Ordinary estimates. Frequencies for forecasts and mixed-norm
bounds should be polynomial. -/
class SlotAPI [Stage] [KitSym] [Kit] : Prop where
  forecast {x : Hy RunField} (hx : Modest x) {p : Hy ℝ} (hp : Ev (1 ≤ p))
    (hp' : p ≲[coarse] 1) : ∃ g, Forecast p x g

  price {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (hp : p ≲[coarse] 1) (w : Turn) :
    SlotPrice p (O (w.field x))

  square_finite {x : Hy RunField} (hx : Modest x) (p : Hy ℝ) :
    Ev (FinSupp (rakeSquare p (wavePart x)))
  square_lit {x : Hy RunField} (hx : Modest x) (p : Hy ℝ) :
    Ev (Lit (rakeSquare p (wavePart x)))
  square_slice {x : Hy RunField} (hx : Modest x) (p t : Hy ℝ) :
    wnorm 1 (atTime (rakeSquare p (wavePart x)) t) ≲[faint] 1

  -- Very little wave in a high band for a low input.
  square_soft {x : Hy RunField} (hx : Modest x) {p q : Hy ℝ} (hp : Ev (1 ≤ p))
    (lo : q ≺[faint] p) (hf : Confined lam q (wavePart x)) :
    Moot (rakeSquare p (wavePart x))
  square_soft_pair {x : Hy RunField} (hx : Modest x) {p q : Hy ℝ} (hp : Ev (1 ≤ p))
    (lo : q ≺[faint] p) (hf : Confined lam q x) :
    Moot (rakeSquare p (wavePart x))
  price_soft {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p q : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (hp : p ≲[coarse] 1) (hp' : 1 ≺[faint] p)
    (lo : q ≲[faint] p ^ (0.5 : ℝ)) (hf : Confined lam q x) (w : Turn) :
    EllPrice p (p ^ (-0.5 : ℝ)) (O (w.field x))

  -- Negative Sobolev bounds.
  half {x : Hy RunField} (hx : Modest x) (w : Turn) :
    OBall faint (full (-0.5)) (w.field x) 1
  time_half {x : Hy RunField} (hx : Modest x) (w : Turn) :
    OBall faint (temp (-0.5)) (w.field x) 1
  fast {x : Hy RunField} (hx : Modest x) {q : Hy ℝ} (hq : Ev (1 ≤ q)) (poly : q ≲[coarse] 1)
    (hf : Confined (fun j => -(lam j)) (-q) x) (w : Turn) :
    OBall faint (full (-1)) (w.field x) (q ^ (-0.5 : ℝ))

  price_fast {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p q : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (hq : Ev (1 ≤ q)) (poly : q ≲[coarse] 1)
    (hf : Confined (fun j => -(lam j)) (-q) x) (w : Turn) :
    EllPrice p (p * q ^ (-0.5 : ℝ)) (O (w.field x))

  -- Little low-band field for a high wave.
  fast_wave {I : Type} [Fintype I] {x : Hy RunField} (hx : Modest x)
    {p q : Hy ℝ} {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (hq : Ev (1 ≤ q)) (poly : q ≲[coarse] 1) (lo : p ≺[faint] q)
    (hf : Confined (fun j => -(lam j)) (-q) (wavePart x)) (hℓ : Moot (ellPart x))
    (w : Turn) :
    EllPrice p (q ^ (-1/6 : ℝ)) (O (w.field x))

namespace Modest

export SlotAPI (forecast price square_finite square_lit square_slice square_soft square_soft_pair
  price_soft half time_half fast price_fast fast_wave)

end Modest

/-- Breach price: at most elliptic size in L², with temporal estimates
suitable for this size (even better for e.g. a pure wave). -/
structure BreachPrice (Q Z : Hy ℝ) (y : Hy (CField I)) : Prop where
  l2 : OBall faint 1 y Z
  temp_one : OBall faint (temp 1) y (Q * Z)
  slice (t : Hy ℝ) : OBall faint 1 (atTime y t) (Q ^ (0.5 : ℝ) * Z)

/-- Breach regime: high filters, even with no upper frequency bound.
Temporal leakage is negligible. -/
structure Breach [Kit] (Q : Hy ℝ) (x : Hy RunField) (w : Turn) : Prop where
  through : ∃ q : Hy ℝ, Ev (0 < q) ∧ (q ≺[faint] Q) ∧ TimeConfined q (w.field x)
  price {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp RawIx I)}
    (sel : Topper p O) (hi : Q ≲[faint] p) :
    BreachPrice Q 1 (O (w.field x))
  discounted {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp RawIx I)}
    (sel : Topper p O) (hi : Q ≲[faint] p) (dsc : Discount Q x) :
    BreachPrice Q (Q ^ (-0.5 : ℝ)) (O (w.field x))
  cutT {p : Hy ℝ} (hp : Ev (1 ≤ p)) (hi : Q ≲[faint] p) :
    Moot (Null.cutT p (w.field x))

  interior {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp RawIx I)}
    (sel : Topper p O) (hi : Q ≲[faint] p)
    (hw : ∃ l q : Hy ℝ, (q ≺[faint] Q) ∧ Leak.Bw l q x)
    (y : Hy ESU) (hy : Ev (0.1 ≤ |ESU.z y|)) :
    coarse.Little ‖toFn (O (w.field x)) y‖ 1

class BreachAPI [Kit] [Pace] : Prop where
  breach [Span] [GoodSpan] {i : HPane} {x : Hy RunField}
    (hx : Tested i x) (w : Turn) : Breach (P (mark i)) x w

namespace Tested

export BreachAPI (breach)

end Tested

end

section

/-! ### Localization for tube estimates

We use for the gain the radius `ρ = R * N ^ (-δ)`.
An estimate on a set of samples in the shell is charged to curves
meeting the samples within `ρ / 8`. We have a square sum estimate
in terms of incidence. This supports the one-ray estimate with a
dispersed high input. For a dispersed low input, we instead use
a direct gain for the sample being in a tube.
-/

open Micro Ultra RM Years Action Front
variable [Request] [Design]

namespace LocalScale

/-- Sample domain. -/
def patch (s : LocalScale) : Set ESU := {z | dist z s.c ≤ 0.0003 * s.R}

variable [Moment]

def meets (s : LocalScale) (δ : ℝ) (G : Set ESU) (q : ℝ → S3) : Prop :=
  ∃ z ∈ G, dist z.2 (q z.1) ≤ s.R * N ^ (-δ) / 8

def inTube (s : LocalScale) (δ : ℝ) (G : Set ESU) (q : ℝ → S3) : Prop :=
  ∀ z ∈ G, dist z.2 (q z.1) ≤ s.R * N ^ (-δ) / 2

variable [RakePt]

/-- Test curves: relevant rake labels and constants. -/
def traces (s : LocalScale) (p : ℝ) (q : ℝ → S3) : Prop :=
  (∃ x, q = fun _ => x) ∨
    (∃ l ∈ s.relevant (s.frame p), q = fun t => (s.frame p).pos t l.2.1 l.1)

open Classical in
def toll {J : Type} (s : LocalScale) (δ : ℝ) (u : Finset J)
    (G : J → Set ESU) (w : J → ℝ) (q : ℝ → S3) : ℝ :=
  ∑ j ∈ u.filter (fun j => s.meets δ (G j) q), w j

def charges (s : LocalScale) (p δ : ℝ) (coin : Set ESU → ℝ) (C : ℝ) : Prop :=
  ∀ (J : Type) (u : Finset J) (G : J → Set ESU) (w : J → ℝ) (E : ℝ),
    (∀ j ∈ u, G j ⊆ s.patch) → (∀ j ∈ u, 0 ≤ w j) →
    (∀ q, s.traces p q → s.toll δ u G w q ≤ E) →
    ∑ j ∈ u, w j * coin (G j) ^ 2 ≤ C * (E + (∑ j ∈ u, w j) / p ^ 2)

end LocalScale

variable [Scene] [Pace] [Kit] [RakeData]

/-- Prices for extensions from sample sets. -/
structure Vigil [Span] (i : HPane) (s : Hy LocalScale) (p : Hy ℝ)
    (δ : ℝ) (x : Hy RunField) (coin : Hy (Set ESU → ℝ)) : Prop where
  lower : Ev (∀ G, p⁻¹ ≤ coin G)
  upper (G : Hy (Set ESU)) (hG : Ev (G ⊆ s.patch)) : coin G ≲[faint] 1
  charges : ∃ C : Hy ℝ, Ev (0 < C) ∧ (C ≲[faint] 1) ∧ Ev (s.charges p δ coin C)
  dispersed (hd : Dispersed i (wavePart x)) (hℓ : Moot (ellPart x))
    (G : Hy (Set ESU)) (hG : Ev (G ⊆ s.patch))
    (q : Hy (ℝ → S3)) (ht : Ev (s.inTube δ G q)) (hq : Ev (s.Speed q δ)) :
    coin G ≲[faint] N ^ (-δ / 10^8)
  extend {I : Type} [Fintype I]
    {O : Hy (COp RawIx I)} {a : Hy (FSym RawIx I)}
    (sel : Selector p O a) (w : Turn)
    (G : Hy (Set ESU)) (hG : Ev (G ⊆ s.patch)) :
    ∃ v : Hy (CField I),
      Ev (Set.EqOn (toFn (O (w.field x))) (toFn v) G) ∧
      Mixed faint (p ^ (0.5 : ℝ) * coin G) (p ^ (0.5 : ℝ) * coin G)
        (p ^ (1.5 : ℝ) * coin G) (p^2 * coin G) v

class VigilAPI : Prop where
  vigil [Span] [GoodSpan] {x : Hy RunField} (hx : Modest x)
    {i : HPane} {s : Hy LocalScale} {p : Hy ℝ} (hs : Session i s p)
    (δ : ℝ) (hδ : δ = cross₁ ∨ δ = cross₂) : ∃ coin, Vigil i s p δ x coin

namespace Modest

export VigilAPI (vigil)

end Modest

end

open Micro Ultra RM Years Action Front

/-! ## Packet coefficients -/

variable [Request] [Design] [Scene] [Kit] [RakeData]
open scoped Real
open MeasureTheory

/-- Convenience estimates on analyzing the wave part of a modest input. -/
class AlphaAPI : Prop where
  coeff_path {x : Hy RunField} (hx : Modest x)
    {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    ∃ a : [UIdx] → ℝ → (rake p R tc).Fiber,
      Ev (Tpath a) ∧ (T R a ≲[faint] 1) ∧
      Ev (∀ t, |t - tc| ≤ 0.003 * R → a t = (rake p R tc).coeff (wavePart x) t)
  coeff_max {x : Hy RunField} (hx : Modest x)
    {p R : Hy ℝ} (h : RakeScale p R) (tc : Hy ℝ) :
    ∃ c : [UIdx] → (rake p R tc).Label → ℝ,
      (√(∑ j, c j ^ 2) ≲[faint] 1) ∧
      Ev (∀ t, |t - tc| ≤ 0.003 * R → ∀ j, ‖(rake p R tc).coeff (wavePart x) t j‖ ≤ c j)
  packet {x : Hy RunField} (hx : Modest x)
    {p : Hy ℝ} (s : Hy LocalScale) (h : RakeScale p s.R)
    (L : [UIdx] → Set (s.frame p).Label) :
    Ev (Tpath (s.packet (s.frame p) (wavePart x) L)) ∧
    T s.R (s.packet (s.frame p) (wavePart x) L) ≲[faint] 1
  packet_deriv {x : Hy RunField} (hx : Modest x)
    {p : Hy ℝ} (s : Hy LocalScale) (h : RakeScale p s.R)
    (L : [UIdx] → Set (s.frame p).Label) :
    lpNorm (deriv (s.packet (s.frame p) (wavePart x) L)) 2 volume ≲[coarse] 1

namespace Modest
export AlphaAPI (coeff_path coeff_max packet packet_deriv)
end Modest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
