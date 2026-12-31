module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.CoreIncidence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Model

/-!
# Spectral estimates in the core

Profile estimates for **arbitrary** Fourier coefficients, with costs
multiplicative in their weighted ℓ² norms (fare). This is the part
of the frozen estimates not asserting any gain from dispersion.
Compare ADS Xflat, Fourier estimates on a patch, trilinear cancellation,
quartic exchange, and estimates of products.

* `Level` describes the estimates of a display, including endpoint
  sup and RMS estimates.
* `Spectral` gives bounds for the three forms and for displays.
  Also required: a null-triangle condition on `formA` (for dispersion
  gain later).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra RM Years Action MeasureTheory
open scoped Real Matrix
open scoped FastInstances FastInstances.Normed

/-! ## Display costs -/

/-- RMS on spatial scale k⁻¹. -/
def boxRms (k : ℝ) (f : PaneView) (t : ℝ) (x : V 3) : ℝ :=
  k * √k * lpNorm (fun y => f (vecT t y)) 2
    (volume.restrict (Metric.closedBall x (10 / k)))

/-- Spectra localized to an annulus. -/
def Color (H : Head) (p : ℝ) (f : PaneView) : Prop :=
  ∃ a : Λ 4 → Display,
    (∀ X, f X = ∑ j ∈ modes p, osc j X • a j) ∧
    (∀ j ∈ modes p, a j ≠ 0 → rad (H.zeta j) ∈ Set.Icc (p / 2) (2 * p))

def twoTimes : Measure ℝ := volume.restrict (Set.Icc (-1) 1)

variable [Request] [Design]

def Peak [Scene] (f : Hy (ℝ → V 3 → ℝ)) (cost : Hy ℝ) : Prop :=
  ∃ g : Hy (ℝ → ℝ), Ev (MemLp g 2 twoTimes ∧ ∀ t x, f t x ≤ g t) ∧
    (lpNorm g 2 twoTimes ≲[faint] cost)

structure Level [Scene] (C : Hy Cell) (H : Hy Head) (p : Hy ℝ) (f : Hy PaneView)
    (correction : Bool) (cost : Hy ℝ) : Prop where
  color : Ev (Color H p f)
  continuous : Ev (Continuous f)
  per : Ev (TPer f)
  point (X : Hy (V 4)) : ‖f X‖ ≲[faint] cost * p ^ 2
  slice (t : Hy ℝ) : lpNorm (fun x => f (vecT t x)) 2 tvol ≲[faint] cost * √p
  l2 (h : correction = true) : lpNorm f 2 tvol ≲[faint] cost * √(C.P / p)
  endpoint : Peak (fun t x => ‖f (vecT t x)‖) (cost * p * √(if correction then C.P else p))
  rms {k : Hy ℝ} (hk : High C k) (h : Ev (k ≤ p)) :
    Peak (boxRms k f) (cost * √k * C.P)

/-! ## Spectral estimates -/

variable [Scene]

/-- Frequency and radius conditions for a correction source. -/
structure Source (C : Hy Cell) (e : Hy Event) (w : Hy Shade) : Prop where
  k : High C e.k
  pos : Ev (0 < e.tile.R)
  radius : e.tile.R ≐[faint] C.R
  window : Window C w

structure Pairing (e : Hy Event) (p q : Hy ℝ) : Prop where
  rule : Ev (e.tile.Active e.k ∧ e.k ≤ min p q ∧ max p q ≤ e.tile.G)

variable [KitSym] [TieSym]

structure Spectral (C : Hy Cell) (H : Hy Head) : Prop where
  single {p : Hy ℝ} (hp : High C p) (x : Hy Clip) :
    Level C H p (plain H p x) false (fare C.R p x)
  correction {p q : Hy ℝ} {e : Hy Event} {w : Hy Shade}
    (he : Source C e w) (hp : High C p) (hq : High C q) (x y : Hy Clip) :
    Level C H e.k (C.P⁻¹ • tied H e w p q x y) true (fare C.R p x * fare C.R q y)
  mismatch {p q r : Hy ℝ} {w : Hy Shade} (hw : Window C w)
    (hp : High C p) (hq : High C q) (hr : High C r)
    (h : p ≺ r) (h' : q ≺ r)
    {x y z : Hy PaneView} (hc : Ev (Color H p x ∧ Color H q y ∧ Color H r z)) :
    Ev (cubic H w p q r x y z = 0)
  trilinear {p q : Hy ℝ} {e : Hy Event} {w : Hy Shade}
    (he : Source C e w) (hp : High C p) (hq : High C q)
    (h : Pairing e p q) (x y z : Hy Clip) :
    ‖formA H e w p q x y z‖ ≲[faint]
      C.P * fare C.R e.k x * fare C.R p y * fare C.R q z
  resonance {p q : Hy ℝ} {e : Hy Event} {w : Hy Shade}
    (he : Source C e w) (hp : High C p) (hq : High C q)
    (h : Pairing e p q)
    {x y z : Hy Clip} {l m n : Hy (V 3)}
    (cx : Cap e.k x l) (cy : Cap p y m) (cz : Cap q z n)
    (hx : fare C.R e.k x ≲[faint] 1) (hy : fare C.R p y ≲[faint] 1) (hz : fare C.R q z ≲[faint] 1)
    (hne : ¬ ‖formA H e w p q x y z‖ ≺[coarse] 1) :
    resonant l m n
  quarticB {p q r s : Hy ℝ} {f : Hy Event} {w u : Hy Shade}
    (hw : Window C w) (hf : Source C f u)
    (hp : High C p) (hq : High C q) (hr : High C r) (hs : High C s)
    (h : Ev (f.k ≤ min p q)) (x y z t : Hy Clip) :
    ‖formB H w p q f u r s x y z t‖ ≲[faint]
      C.P ^ 2 * fare C.R p x * fare C.R q y * fare C.R r z * fare C.R s t
  quarticC {p q r s : Hy ℝ} {e f : Hy Event} {w u : Hy Shade}
    (he : Source C e w) (hf : Source C f u)
    (hp : High C p) (hq : High C q) (hr : High C r) (hs : High C s)
    (h : e.k ≐[.base] f.k) (x y z t : Hy Clip) :
    ‖formC H e w p q f u r s x y z t‖ ≲[faint]
      C.P ^ 2 * fare C.R p x * fare C.R q y * fare C.R r z * fare C.R s t

class SpectralAPI : Prop where
  spectral {C : Hy Cell} {H : Hy Head} (hc : BasicScale C) (hh : Round H) : Spectral C H
  plain_add (H p x y) : plain H p (x + y) = plain H p x + plain H p y
  tied_add_left [Moment] (H e w p q x x' y) :
    tied H e w p q (x + x') y = tied H e w p q x y + tied H e w p q x' y
  tied_add_right [Moment] (H e w p q x y y') :
    tied H e w p q x (y + y') = tied H e w p q x y + tied H e w p q x y'
  formA_add [Moment] (H e w p q) : Add3 (formA H e w p q)
  formB_add [Moment] (H w p q f u r s) : Add4 (formB H w p q f u r s)
  formC_add [Moment] (H e w p q f u r s) : Add4 (formC H e w p q f u r s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
