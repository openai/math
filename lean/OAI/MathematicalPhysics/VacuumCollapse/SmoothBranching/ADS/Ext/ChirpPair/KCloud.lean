module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KPair

/-!
# Cloud of slots

Pass from the chirp-pair algebra in `K.Pair` to waveforms in a
mask clock. See bchirp, in particular the use of slots.

We can use an interval of clock time to encode a slope coordinate
`v`, i.e., a dummy position on the ruling. We'll want to sample or
average continuously in this coordinate, but also allow all sorts
of fine-scale variations such as a slotting (micro lattice and its
fast rotations). The ingredients for this here are micro frequencies
(`Key`); the phases have constant speed in `v`, with a nonresonance
hypothesis.

`Cloud.Wave` is the waveform class. This describes how chirps and
microstructure interact. It will also make precise why it all still
works with slots (including in inversion and in interactions of waves).
The atoms are:

* Smooth modulation (at the available width) times a one-point profile.
* Localized on one of the intervals. There the waveform has the shape
  `wave_micro · Y(w, v)` where `Y` is in the paired class, `w`
  the real slope position. The **debt** is
  `(micro weight) - (paired charge)`. The important averaging and
  convolution steps are for debt zero. Thus, for example, in the debt-zero
  case at *trivial* micro frequency we are authorized to average the
  paired profile. On the other hand at *nontrivial* micro frequency we
  can use nonstationary phase.

`CloudTheory` gives the closure properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

structure Interval where
  center : K
  step : K

namespace Interval

variable (I : Interval)

def time (v : K) : K := I.center + I.step * v

def region : Set K := I.time '' {v | |v| < 8}

/-- Read slope from clock time, outside the region as well.
(The localized atom will be zero outside, modulo the period.) -/
def read (t : K) : K := (t - t.floor - I.center) / I.step

structure Valid : Prop where
  step : ExactPrice 0 I.step
  inner : I.region ⊆ Set.Ioo 0 1

end Interval

/-- A micro carrier frequency. The weight will be used in computing
the debt. -/
structure Key (β X : Type) where
  freq : K
  offset : β → X → K
  weight : ℤ

namespace Key

variable {β X : Type}

instance : Zero (Key β X) := ⟨⟨0,0,0⟩⟩

instance : Add (Key β X) := ⟨fun k l =>
  ⟨k.freq + l.freq, k.offset + l.offset, k.weight + l.weight⟩⟩

def wave (k : Key β X) (i : β) (x : X × K) : KC :=
  KC.wave (k.offset i x.1 + k.freq * x.2)

end Key

/-- A primitive on the circle on mean-zero functions. -/
def circlePrimitive (f : K → KC) (θ : K) : KC :=
  ∫ᶻ t : K in 0..1, ((t : KC) - 1/2) * f (θ + t)

structure Cloud (σ β X : Type) where
  q : Request σ β X
  lanes : Set Interval
  keys : Interval → Set (Key β X)

variable {σ β X R : Type}

namespace Cloud

/-- Profiles here are on `TwoPt X`, with the last factor either
dummy slope (inputs to the waveform) or clock time
(the waveform itself). -/
abbrev Profile (β X : Type) := FieldOn β (TwoPt X)

/-- Slope localization for input pairs. The dummy slope stays inside
the encoding region with a margin. -/
structure Inside (Y : Profile β X) : Prop where
  w (i p) : Y i p ≠ 0 → Price 0 p.1.2
  margin : ∃ n : ℕ, ∀ i p, Y i p ≠ 0 → |p.2| ≤ 8 - 1 / ((n : K) + 1)

def low (χ : K → KC) (f : FieldOn β (OnePt X)) : Profile β X :=
  fun i p => χ p.2 * f i p.1

def slot (I : Interval) (k : Key β X) (Y : Profile β X) : Profile β X :=
  fun i p => k.wave i (p.1.1, I.read p.2) * Y i (p.1, I.read p.2)

/-- Circle mean. -/
def mean (f : Profile β X) : FieldOn β (OnePt X) :=
  fun i z => ∫ᶻ t, f i (z,t) ∂unitZ

/-- Circle convolution. -/
def pan (χ : K → KC) (d : K) (f : Profile β X) : Profile β X :=
  fun i p => ∫ᶻ t, χ t * f i (p.1, p.2 + d * t)

def stream (s : Side) (D : K) (f : Profile β X) : Profile β X :=
  fun i p => ∫ᶻ t in 0..(3 * D), f i ((p.1.1, p.1.2 + s.sign * t), p.2)

def periodic (f : Profile β X) : Prop :=
  ∀ i z, PeriodicZ (fun t => f i (z,t))

variable [AddCommGroup X] [Module K X] [Prices X] [Reps X R]
variable (c : Cloud σ β X)

/-- Exact waveform atom with degree `a`. -/
inductive Atom (a : MI σ) : ℤ → Profile β X → Prop
  | low {χ f} : UniformZ c.q.U χ → PeriodicZ χ → c.q.Ret a f →
      Atom a 0 (low χ f)
  | slot {I k μ Y} : I ∈ c.lanes → k ∈ c.keys I → c.q.Paired a μ Y → Inside Y →
      Atom a (k.weight - μ) (slot I k Y)

/-- Waveforms of given degree and debt. -/
def Wave (a : MI σ) (j : ℤ) : Profile β X → Prop :=
  Hull (c.Atom a j)

theorem mono {Ret Program : MI σ → FieldOn β (OnePt X) → Prop}
    (hr : ∀ ⦃a f⦄, a ∈ c.q.D → c.q.Ret a f → Ret a f)
    (hp : ∀ ⦃a f⦄, a ∈ c.q.D → c.q.Program a f → Program a f)
    {a j f} (ha : a ∈ c.q.D) (hf : c.Wave a j f) :
    { c with q := { c.q with Ret, Program } }.Wave a j f := by
  refine Hull.mono hf ?_
  intro g hg
  cases hg with
  | low hu hper hret => exact .low hu hper (hr ha hret)
  | slot hI hk hy hinside =>
    exact .slot hI hk (c.q.mono hr hp hy) hinside

variable [Arcs X]

/-- Conditions for cloud closure. The paired algebra must already
work with dummy width `W`. -/
structure Setup (W : ℝ) : Prop extends DSL.Alg c.q.D c.q.Ret where
  dirs : 0 ∈ c.q.dirs
  u_nonneg : 0 ≤ c.q.U
  u_le_w : c.q.U ≤ W
  dif {a f} {u : OnePt X} : a ∈ c.q.D → c.q.Ret a f → u.1 ∈ c.q.dirs →
    c.q.Ret a (fun i z => difZ (f i) z u)
  g (i) : Lifts (c.q.g i)
  guard {s p} : c.q.Guard s p → c.q.Ret 0 p
  edge {a f s χ d p} : a ∈ c.q.D → c.q.Ret a f →
    Ann c.q.U s χ → 0 < d → c.q.Guard s p →
    c.q.Ret a (Request.oneEdge c.q.g χ d (p * f))
  pair : c.q.Works W
  valid {I} : I ∈ c.lanes → I.Valid
  disjoint {I J t} : I ∈ c.lanes → J ∈ c.lanes → t ∈ I.region → t ∈ J.region → I = J
  key_zero {I} : I ∈ c.lanes → 0 ∈ c.keys I
  key_add {I k l} : I ∈ c.lanes → k ∈ c.keys I → l ∈ c.keys I → k + l ∈ c.keys I
  key_steep {I k} : I ∈ c.lanes → k ∈ c.keys I → k ≠ 0 → ¬Price (-(W + c.q.U)) k.freq
  offset {I k} : I ∈ c.lanes → k ∈ c.keys I →
    ∀ i, Lifts (k.offset i)
  common (i : β) (p : ℝ) : ∃ w, ∀ ⦃I k⦄, I ∈ c.lanes → k ∈ c.keys I →
    ∀ x, Price p x → Price (-w) k.freq ∧ Hol (k.offset i) (disc w x) ∧
      Hol (k.wave i) (disc w (x, 0))
  dif_offset {I k u} : I ∈ c.lanes → k ∈ c.keys I → u ∈ c.q.dirs →
    c.q.Ret 0 (fun i z => (difZ (k.offset i) z.1 u : K))

structure Works : Prop where
  of_atom {a j f} : a ∈ c.q.D → c.Atom a j f → c.Wave a j f
  stable {a j} : a ∈ c.q.D → Hull.Stable (c.Wave a j)
  atW {a f} : a ∈ c.q.D → c.q.Ret a f → c.Wave a 0 (Request.atW f)
  periodic {a j f} : a ∈ c.q.D → c.Wave a j f → periodic f
  common (i : β) (p : ℝ) : ∃ w, ∀ ⦃a j f⦄, a ∈ c.q.D → c.Wave a j f →
    ∀ z, Price p z → Hol (f i) (disc w z)
  /-- Local width test; marker and paired inputs at the
  specific real point must already be tame. -/
  hol {a j f} (i z) {w} : a ∈ c.q.D → c.Wave a j f → c.q.U ≤ w →
    (∀ g, c.q.Ret a g → Hol (g i) (disc w z)) →
    (∀ μ g, c.q.Paired a μ g → ∀ v, Price 0 v → Hol (g i) (disc w (z,v))) →
    (∀ I ∈ c.lanes, ∀ k ∈ c.keys I, Hol (k.wave i) (disc w (z.1, 0))) →
    ∀ t, Hol (f i) (disc w (z,t))
  mul {a b j k f f'} : a + b ∈ c.q.D → c.Wave a j f → c.Wave b k f' →
    c.Wave (a + b) (j + k) (f * f')
  dif {a j f} {u : TwoPt X} : a ∈ c.q.D → c.Wave a j f → u.1.1 ∈ c.q.dirs →
    c.Wave a j (fun i z => difZ (f i) z u)
  mean {a f} : a ∈ c.q.D → c.Wave a 0 f → c.q.Ret a (mean f)
  pan {a f χ} (d) : a ∈ c.q.D → c.Wave a 0 f → UniformZ c.q.U χ →
    (∀ t, χ t ≠ 0 → |t| ≤ 2) →
    c.Wave a 0 (pan χ d f)
  circle {a f} : a ∈ c.q.D → c.Wave a 0 f →
    c.Wave a 0 (fun i p => circlePrimitive (fun t => f i (p.1,t)) p.2)
  w {a j f s χ d p y} : a ∈ c.q.D → c.Wave a j f →
    Ann c.q.U s χ → 0 < d → c.q.Guard s p →
    c.q.Ret 0 y → (∀ i z, y i z ≠ 0 → Price 0 z.2) →
    c.Wave a j (Request.atW y *
      Request.edgeW c.q.g χ d (Request.atW p * f))
  stream {a j f s D p y} : a ∈ c.q.D → c.Wave a j f →
    c.q.Guard s p → c.q.Ret 0 y →
    0 < D → Price 0 D →
    (∀ i z, f i z ≠ 0 → |z.1.2| ≤ D ∧ p i z.1 = 1) →
    (∀ i z, y i z ≠ 0 → |z.2| ≤ D) →
    c.Wave a j (Request.atW y * stream s D f)

end Cloud

class CloudTheory : Prop where
  cloud :
    ∀ [Zoom] {σ β X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
      [Cart X] [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
      {c : Cloud σ β X} {W},
    c.Setup W → c.Works
  coeff_circle :
    ∀ [Zoom] {f : K → KC} {k}, Lifts f → PeriodicZ f → IntK k →
    fourierCoeffZ (circlePrimitive f) k =
      (KC.I * 2 * K.pi * k)⁻¹ * fourierCoeffZ f k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair
