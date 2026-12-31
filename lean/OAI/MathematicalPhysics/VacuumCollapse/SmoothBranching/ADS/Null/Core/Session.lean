module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIBlocks

/-!
# High exchanges in the core

Interface for the estimates at high exchange frequencies on core patches.
Compare ADS Xflat ("Reduction at the core" through "Higher products and mixed
scales", and the dispersion gain argument).

* `blockA` is a matched interaction: a localized cubic together with
  coupling to the quadratic correction from this source tile. We require the
  tile active and the upper frequency cutoff respected, so when there is
  strong frequency separation the correction really is included.
* `blockB` and `blockC` are quartic exchanges.
* A `Token` is a field: either an ordinary band of a tested slot, or a
  correction from a pair of tested slots (divided by the gear). Token
  magnitude includes phase values and the frequency times the connection.
  We also give gain estimates at the level of tokens and products of tokens;
  these are useful e.g. for estimating higher products.

We work after possible reflection, on patches near marks in the
northern hemisphere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra RM Years Action MeasureTheory

/-! ## Geometry and bands -/

structure Cell where
  c : ESU
  chart : Patch
  R : ℝ
  P : ℝ

def Cell.times (C : Cell) : Set ℝ := {t | |t - C.c.1| ≤ 0.0002 * C.R}

def Cell.zone [Period] (C : Cell) : Set ESU := {y | cdist y C.c ≤ 0.0002 * C.R}

def Cell.scale (C : Cell) : LocalScale := ⟨C.c, C.R⟩

variable [Request] [Design] [Scene]

structure Valid [Pace] [Span] (i : HPane) (C : Hy Cell) : Prop where
  visit : Visit i C.scale
  base : (C.R * P (mark i) ≲[faint] N) ∨ Ev (0.08 * C.R ≤ Leak.width C.c)
  pos : Ev (0 < C.P)
  gear : C.P ≐[faint] P (mark i)
  high : C.R * C.P ≲[faint] N ^ (Bcore + 2)
  chart : Ev (C.chart.valid C.c ∧ ‖C.chart.focus C.c‖ ≤ 0.11)
  pole : Ev (0.4 ≤ S3.z C.c.2)

structure Home [Mosaic] (C : Hy Cell) (e : Hy Event) : Prop where
  k : Ev (1 ≤ e.k)
  flip : Ev (e.flip = false)
  tile : Ev (e.tile ∈ tiles e.k)
  near : Ev (cdist e.tile.center C.c ≤ 0.00005 * C.R)
  chart : Ev (e.tile.chart = C.chart)
  small : Ev (e.tile.R ≤ 2 * C.R)
  large : C.R ≲[faint] e.tile.R

structure High (C : Hy Cell) (p : Hy ℝ) : Prop where
  one_le : Ev (1 ≤ p)
  low : N ^ (0.9 * dFlat) ≲[faint] p * C.R
  high : p ≲[faint] C.P

structure Band (C : Hy Cell) (p : Hy ℝ) : Prop extends High C p where
  band : Ev (p ∈ dyads)

/-- Temporary gain stronger than `N^{-nullGain}`. -/
structure Cost (gain : Prop) (a b : Hy ℝ) : Prop where
  bound : a ≲[faint] b
  improved : gain → a ≲[faint] b * N ^ (-10 * nullGain)

/-! ## Tokens -/

inductive Token [Mosaic] [Pace] [Span] [Kit] [Stage] [TieSym] [Front.RakeData]
    (i : HPane) (C : Hy Cell) : Hy ℝ → Hy RawField → Bool → Prop → Prop where
  /-- A band of an ordinary input. -/
  | single {p : Hy ℝ} {x : Hy RunField} {gain : Prop}
      (hp : Band C p) (hx : Tested i x) (hg : gain → Lively i x) :
      Token i C p (band p x) false gain
  /-- The field tied from a high pair. -/
  | pair {e : Hy Event} {p q : Hy ℝ} {x y : Hy RunField} {gain : Prop}
      (he : Home C e) (hk : Band C e.k)
      (hp : Band C p) (hq : Band C q)
      (hx : Tested i x) (hy : Tested i y)
      (hg : gain → Lively i x ∨ Lively i y) :
      Token i C e.k (C.P⁻¹ • e.correction p q x y) true gain

/-! ## Tube geometry -/

/-- Test path from the second crossing condition. -/
def Admits (C : Hy Cell) (q : Hy (ℝ → S3)) : Prop :=
  Ev (C.scale.Speed q cross₂)

def Cell.viewport [Moment] (C : Cell) (q : ℝ → S3) (t : ℝ) : Set S3 :=
  {y | dist y C.c.2 ≤ 0.0002 * C.R ∧ dist y (q t) ≤ C.R * N ^ (-cross₂) / 2}

def ballRms (k : ℝ) (f : ESU → ℝ) (t : ℝ) (y : S3) : ℝ :=
  k * Real.sqrt k * lpNorm (fun v : S3 => f (t, v)) 2
    (area3.restrict (Metric.closedBall y k⁻¹))

/-! ## Estimates -/

open scoped Real

/-- Prices for one token. Here `v` is the token value, `p` its
frequency, `gain` indicates whether there is a lively input, and
`tied` whether it comes from the correction. -/
structure TokenEstimate [RawKit] (C : Hy Cell) (p : Hy ℝ) (v : Hy RawField)
    (tied : Bool) (gain : Prop) : Prop where
  point {y : Hy ESU} (hy : Ev (y ∈ C.zone)) :
    Cost gain (fieldMag p v y) (p ^ 2)
  outside (ht : tied = true) {y : Hy ESU} (hy : Ev (y ∉ C.zone)) :
    fieldMag p v y ≺[coarse] 1
  slice (ht : tied = true) (t : Hy ℝ) :
    lpNorm (fun y : S3 => fieldMag p v (t, y)) 2 area3 ≲[faint] √p
  volume (ht : tied = true) :
    Cost gain (lpNorm (fieldMag p v) 2 cylVol) √(C.P / p)
  tube_slice {q : Hy (ℝ → S3)} (hq : Admits C q) {t : Hy ℝ} (ht : Ev (t ∈ C.times)) :
    Cost gain (lpNorm (fun y : S3 => fieldMag p v (t, y)) 2
      (area3.restrict (C.viewport q t))) √p
  tube_peak {q : Hy (ℝ → S3)} (hq : Admits C q) :
    ∃ b : Hy (ℝ → ℝ), Ev (MemLp b 2) ∧ Cost gain (lpNorm b 2 MeasureTheory.volume) (p * √(C.P)) ∧
      Ev (∀ t ∈ C.times, ∀ y ∈ C.viewport q t, fieldMag p v (t, y) ≤ b t)
  tube_rms {q : Hy (ℝ → S3)} (hq : Admits C q) {k : Hy ℝ} (hk : High C k) (h : Ev (k ≤ p)) :
    ∃ b : Hy (ℝ → ℝ), Ev (MemLp b 2) ∧ Cost gain (lpNorm b 2 MeasureTheory.volume) (√k * C.P) ∧
      Ev (∀ t ∈ C.times, ∀ y ∈ C.viewport q t, ballRms k (fieldMag p v) t y ≤ b t)

variable [Pace] [Mosaic] [Kit] [Stage] [TieSym] [RawKit] [Front.RakeData]

structure Estimates [Span] (i : HPane) (C : Hy Cell) : Prop where
  token {p : Hy ℝ} {v : Hy RawField} {tied : Bool} {gain : Prop}
    (hv : Token i C p v tied gain) :
    TokenEstimate C p v tied gain

  pair_bound {p q : Hy ℝ} {v w : Hy RawField} {tv tw : Bool} {g h : Prop}
    (hv : Token i C p v tv g) (hw : Token i C q w tw h) :
    Cost (g ∨ h) (lpNorm (fieldMag p v * fieldMag q w) 2 (cylVol.restrict C.zone))
      (√p * q * √(if tw then C.P else q))

  mismatch {e : Hy Event} (he : Home C e) (trim : Hy Bool)
    {p q r : Hy ℝ} {x y z : Hy RawField} {t u v : Bool} {g h l : Prop}
    (hx : Token i C p x t g) (hy : Token i C q y u h) (hz : Token i C r z v l)
    (hp : p ≺ r) (hq : q ≺ r) :
    ‖e.cube trim x y z‖ ≲[faint] C.P * N ^ (-10 * nullGain)

  blockA_bound {e : Hy Event} {p q : Hy ℝ} {x y z : Hy RunField}
    (he : Home C e) (hk : Band C e.k) (hp : Band C p) (hq : Band C q)
    (h : Ev (e.tile.Active e.k ∧ e.k ≤ min p q ∧ max p q ≤ e.tile.G))
    (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (trim : Hy Bool) :
    Cost (Lively i x ∨ Lively i y ∨ Lively i z)
      ‖blockA e p q trim x y z‖ C.P

  blockB_bound {e f : Hy Event} {p q r s : Hy ℝ} {x y z t : Hy RunField}
    (he : Home C e) (hf : Home C f) (hk : Band C f.k)
    (hp : Band C p) (hq : Band C q) (hr : Band C r) (hs : Band C s)
    (h : Ev (f.k ≤ min p q))
    (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) (trim : Hy Bool) :
    Cost (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t)
      ‖blockB e p q f r s trim x y z t‖ (C.P ^ 2)

  blockC_bound {e f : Hy Event} {p q r s : Hy ℝ} {x y z t : Hy RunField}
    (he : Home C e) (hf : Home C f) (hke : Band C e.k) (hkf : Band C f.k)
    (hp : Band C p) (hq : Band C q) (hr : Band C r) (hs : Band C s)
    (h : e.k ≐[.base] f.k)
    (hx : Tested i x) (hy : Tested i y) (hz : Tested i z) (ht : Tested i t) :
    Cost (Lively i x ∨ Lively i y ∨ Lively i z ∨ Lively i t)
      ‖blockC e p q f r s x y z t‖ (C.P ^ 2)

class SessionAPI : Prop where
  estimates [Span] [GoodSpan] {i : HPane} {C : Hy Cell} :
    Valid i C → Estimates i C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
