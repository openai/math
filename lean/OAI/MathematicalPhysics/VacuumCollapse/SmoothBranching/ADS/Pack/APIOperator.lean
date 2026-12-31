module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuarticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Mixer.APIMixerDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Plane.APIPlaneDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth

/-!
# Kernel formula; angle-scale comparisons

Tools towards the column estimates (ADS, Two waves in one chart and
Two separated charts).

* `KernelTheory`: the actual quartic in terms of the angular kernel.
* `AngleTheory`: zoom regularity and leading terms for angular matrix elements.
  For separation asymptotics, approximate by plane oscillation in both angular
  variables (which gives Bessel functions). For a common chart, keep the exact
  rotation in X and approximate in Y.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Mixer
open scoped ComplexConjugate

namespace Mixer

variable [Zoom]

/-- Install the two legs separately, before reflection. -/
def prePair (q u r v : K) (x y : Rad) : Twin :=
  pair (pre q u x) (pre r v y)

/-- The kernel formula and two foldings, using reflection symmetry. -/
structure Kernel [OptNorm] [SecNorm] (c : K) : Prop where
  price : Price 0 c
  formula {x y z w : WallOsc} (hx : Pos x) (hy : Pos y) (hz : Pos z) (hw : Pos w) :
    B x y z w = koKip c (pair (double x) (double y)) (pairS (double z) (double w))
  /-- For weak asymptotics, fold in one leg. -/
  one (q : K) {u : K} (hu : 0 < u) (q' : K) {u' : K} (hu' : 0 < u')
      {x x' : Rad} (hx : ess x) (hx' : ess x')
      {y y' : WallOsc} (hy : Pos y) (hy' : Pos y') :
    let a := pair (pre q u x) (double y)
    let f := pre q' u' x'
    let g := double y'
    2 * B (inst q u x) y (inst q' u' x') y' =
      koKip c a (pair f g + pair (mirror f) g + pair g f + pair g (mirror f))
  /-- For strong asymptotics, fold in both legs. -/
  two (q : K) {u : K} (hu : 0 < u) (r : K) {v : K} (hv : 0 < v)
      {x y : Rad} (hx : ess x) (hy : ess y)
      {z w : WallOsc} (hz : Pos z) (hw : Pos w) :
    let a := prePair q u r v x y
    2 * B (inst q u x) (inst r v y) z w =
      koKip c a (prePair q u r v (instAdj q u z) (instAdj r v w)) +
      koKip c a (prePair q u r v (instAdj q u w) (instAdj r v z))

/-- Leading term, general charts. -/
def farWave (q r : K) (a b : Twin) (s t : K) : KC :=
  kip2 b (fun z =>
    let Z := twBroad q z.1
    let W := twBroad r z.2
    (Plane.J (s * (twX Z W).abs) * Plane.J (t * (twY Z W).abs)) • a z)

/-- Leading term, common chart. -/
def nearWave (u : K) (a b : Twin) (s t : K) : KC :=
  kip2 b (fun z =>
    Plane.J (t * K.sqrt (detSq z)) • mixAvg a (bend false (u*s)) z)

end Mixer

class KernelTheory [OptNorm] [SecNorm] : Prop where
  kernel [Zoom] : ∃ c : K, Kernel c

class AngleTheory : Prop where
  /-- Regularity in angular variables at the scaled width. -/
  regular_bent_prePair [Zoom] {p U V : ℝ} (hp : 0 ≤ p)
      (q r : K) {u v : K} (hu : Narrow 0 U u) (hv : Narrow 0 V v)
      {x y : Rad} (hx : Band p x) (hy : Band p y)
      {b : Twin} (hb : SoftZ b) :
    RegularZ (2*p)
      (Function.uncurry (bent false (K.sqrt (u*v)) (prePair q u r v x y) b)) Set.univ

  /-- Unscaled horizontal width for a common chart. -/
  regular_mixShell_horiz [Zoom] {p U : ℝ} (hp : 0 ≤ p)
      (q : K) {u : K} (hu : Narrow 0 U u)
      {x y : Rad} (hx : Band p x) (hy : Band p y)
      {b : Twin} (hb : SoftZ b) (τ : K) :
    RegularZ (2*p) (fun θ => mixShell (prePair q u q u x y) b θ τ) Set.univ

  /-- Plane approximation. -/
  price_bent_far [Zoom] {p U V : ℝ} (hp : 0 ≤ p)
      (q r : K) {u v : K} (hu : Narrow 0 U u) (hv : Narrow 0 V v)
      {x y x' y' : Rad} (hx : RadSmall p x) (hy : RadSmall p y)
      (hx' : SoftZ x') (hy' : SoftZ y')
      {a : ℝ} (hb : Price a (knorm2 (pair x' y')))
      {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ min U V)
      {s t : K} (hs : Price (-h) s) (ht : Price (-h) t) :
    Price (a + min U V - 3*h - 1000*p)
      (bent false (K.sqrt (u*v)) (prePair q u r v x y) (prePair q u r v x' y') s t -
        farWave q r (pair x y) (pair x' y') s t)

  /-- Refined approximation in a common chart; the horizontal angle is unrestricted. -/
  price_bent_near [Zoom] {p U : ℝ} (hp : 0 ≤ p)
      (q : K) {u : K} (hu : Narrow 0 U u)
      {x y x' y' : Rad} (hx : RadSmall p x) (hy : RadSmall p y)
      (hx' : SoftZ x') (hy' : SoftZ y')
      {a : ℝ} (hb : Price a (knorm2 (pair x' y')))
      {h : ℝ} (hl : 0 ≤ h) (hr : h ≤ U)
      (s : K) {t : K} (ht : Price (-h) t) :
    Price (a + 2*U - 3*h - 1000*p)
      (bent false u (prePair q u q u x y) (prePair q u q u x' y') s t -
        nearWave u (pair x y) (pair x' y') s t)

export AngleTheory (regular_bent_prePair regular_mixShell_horiz price_bent_far price_bent_near)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
