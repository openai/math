module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Core

/-!
# Stress from a packet — contract

Estimates needed for the physical response. See ADS bchirp on computing
the screen moment (and F on interaction amplitudes). This part concerns
the response *before* synthesis and matching.

The questions here are about the actual phase mean in a single packet
experiment (or a difference of such experiments), with data as in
`Solo.Line`. We read the stress with indices down, as well as its trace
and the ruling derivative of its screen block. For transactions, note the
accuracy: although complementary fields are enhanced and waves can be
detuned, the derivative of the difference agrees with precisely a
moment-weighted payoff formula up to small (*not* enhanced) error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Solo ZoomCalc
open SW.Rosen (Vec2 Mat2)
open scoped Matrix

namespace Stress

variable [Zoom] {σ : Type} [Fintype σ]

def y (a : Fin 2) : Fin 4 := a.succ.castSucc

def stress (c : Scene) (T : MF) : MF := fun z => c.m z * T z * c.m z

def trace (c : Scene) (T : MF) : K4 → KC := fun z => EE.pair (c.m z) (T z)

def tilt (c : Scene) (v : Vec2 KC) (T : MF) (z : K4) : Mat2 KC :=
  Matrix.of fun a b => stress c T z (y a) (y b) - v b * stress c T z (y a) 0

def turn (c : Scene) (T : MF) (s : K) : Mat2 KC :=
  Matrix.of fun a b => difZ (fun t => stress c T (axis t) (y a) (y b)) s 1

def pay (w : Gen.Word σ) (l : Line σ) (z : K4) : KC :=
  l.payment z * ∏ i, l.input i z (w i)

def meanPay (w : Gen.Word σ) (L : Lane σ) (z : K4) : KC :=
  L.avg fun t => pay w (L.line t) z

/-- The region of recovery; also, axis estimates can be tested through
longitudinal width $p$. -/
structure Aperture (c : Scene) (A : Set K4) : Prop where
  quiet : c.Quiet A (10^8 * c.N)
  stable : Stable A c.R c.p

def Flat (A : Set K4) (L : Lane σ) : Prop :=
  ∀ t ∈ L.window, (L.line t).Flat A

/-! ## Transaction -/

def screen (b : Band σ) (hz : σ → KC) : Mat2 KC :=
  ∑ i, hz i • Matrix.vecMulVec (b.v i) (b.v i)

def moment (c : Scene) (b : Band σ) (l : Line σ) : Mat2 KC :=
  c.n • screen b l.hz

def meanMoment (c : Scene) (b : Band σ) (w : Gen.Word σ) (L : Lane σ) (z : K4) : Mat2 KC :=
  L.avg fun t => pay w (L.line t) z • moment c b (L.line t)

/-- Amplitude coefficient at *reference* momenta. -/
def kappa (c : Scene) (b : Band σ) (w : Gen.Word σ) (z : K4) : KC :=
  KC.I / 2 * c.amp z ^ 22 * Gen.row (c.Γ z) (c.G z) (c.pol z) b.v b.refHz Finset.univ w

structure Side (c : Scene) (b : Band σ) (w : Gen.Word σ) (A : Set K4)
    (L : Lane σ) : Prop where
  rich : L.Rich c b
  flat : Flat A L
  single : ∀ t ∈ L.window, ∀ i, ∃ a, ∀ s, axis s ∈ A →
    (L.line t).input i (axis s) = Pi.single (w i) a

structure Pairing (c : Scene) (b : Band σ) (w : Gen.Word σ) (A : Set K4)
    (L R : Lane σ) (ε : ℝ) : Prop where
  size : Fintype.card σ = 24
  conserve : screen b b.refHz = 0
  aperture : Aperture c A
  chord : ∀ s, axis s ∈ A → Set.MapsTo axis (c.chord (axis s)) A
  left : Side c b w A L
  right : Side c b w A R
  large : 10^90 * c.p ≤ ε
  small : ε ≤ c.w / 10
  pay : ∀ s, axis s ∈ A → Price ε (meanPay w L (axis s) - meanPay w R (axis s))

structure Reading (c : Scene) (b : Band σ) (w : Gen.Word σ)
    (L R : Lane σ) (ε : ℝ) (s : K) : Prop where
  stress : Price (-c.N + ε / 2) (stress c (L.mean c - R.mean c) (axis s))
  trace : Price (ε / 2) (trace c (L.mean c - R.mean c) (axis s))
  turn : Price (ε / 2) (turn c (L.mean c - R.mean c) s -
    kappa c b w (axis s) • (meanMoment c b w L (axis s) - meanMoment c b w R (axis s)))

/-! ## Iso -/

structure Iso (c : Scene) (b : Band (Fin 2)) (v : Vec2 KC) (L : Lane (Fin 2)) : Prop where
  good : L.Good c b
  velocity : ∀ i, b.v i = v
  hz : b.refHz 0 ^ 2 = 1

end Stress

open Stress

/-- Stress from packet experiments. -/
class StressTheory : Prop where
  transaction [Zoom] {σ : Type} [Fintype σ] {c : Scene} {b : Band σ} {w : Gen.Word σ}
      {A L R ε} (h : Pairing c b w A L R ε) {s} (hs : axis s ∈ A) :
    Reading c b w L R ε s
  iso [Zoom] {c : Scene} {b v L} (h : Iso c b v L) {z : K4}
      (hz : z ∈ c.D) (ht : c.taper z = 1)
      (hp : ∀ t ∈ L.window, ∀ i, (L.line t).input i z 1 = 0) :
    Price (c.h / 4) (stress c (L.mean c) z -
      (-2 * meanPay 0 L z) • Matrix.vecMulVec (c.mom v 1 z) (c.mom v 1 z))
  hold [Zoom] {c : Scene} {b v L} (h : Iso c b v L) {A}
      (ha : Aperture c A) (hf : Flat A L) {s} (hs : axis s ∈ A) :
    Price (c.N - 10^80 * c.p) (trace c (L.mean c) (axis s)) ∧
    Price (c.N - 10^80 * c.p) (tilt c v (L.mean c) (axis s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
