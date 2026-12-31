module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Emission

/-!
# Choosing frequencies for emission

ADS demit, F.F2, F.F5. Arithmetic selection of glider pitches. See also
`Glider.Gem` for ray compatibility. We record the frequency labels
including the twist (actual key in the Penrose gauge), the physical
frequencies, and:

* `Court`: station arithmetic data for the choice, beyond kiosk properties.
* `Guard`: the bias probe. In picking needles we require the score it
  measures to be very small.
* `Vivid`: chosen frequency properties for mode applications. In the
  broad band of the oscillator we can solve for a glider word, shifted
  on the inherited time mesh and also allowing a very small drift.
  A ground note is retained only for a single primary (or its negative)
  with zero mesh shift. Those choices also work in the narrow band.
* `Folio`: chosen pitches.
* `Choice`: for some threshold on the circuit, a selection with
  these properties, compatible with the given pilots and bias, with
  charges adding and time pitches adding onto the coarse mesh.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast]

section
variable [Zoom]

namespace Kiosk

abbrev slope (k : Kiosk) (i : k.Stop) := k.emission.frame i

abbrev base (k : Kiosk) (i : k.Stop) := (k.slope i).toPlane

end Kiosk

namespace Glider
open J

variable (k : Kiosk)

/-- Information on scalar frame parameters. -/
structure Seated (f : J.Frame) (ω : ℝ) : Prop where
  drift : f.toDrift.Valid (ω * 1e-12)
  cu : 0 < f.cu
  c : Bright f.c
  Φ : Limited f.Φ
  Ω : Limited f.Ω
  grid : ∃ g : T.Glide.Grid K, g.Gap f.τ f.Ω (ω * 0.0005) ∧
    Price (ω * 0.2749) (g.dx f.Φ) ∧ Low (ω * 0.2751) (g.dx f.Φ)

/-- Basic conditions on all stations, quantities and meshes. -/
structure Court : Prop where
  G : 0 < k.c.G
  mz : 0 < k.c.mz
  small : Price (-(k.c.ω * 1e-12)) k.c.mz
  bright (i) : Bright ((k.slope i).α ^ 2 * (k.slope i).cu * (k.c.G * k.c.mz))
  time : ∃ l, k.c.y.Timing l
  seat (i) : Seated (k.slope i) k.c.ω
  ct : Lifts fun i => (k.slope i).ct
  cz : Lifts fun i => (k.slope i).cz
  cu : Lifts fun i => (k.slope i).cu
  dz : Lifts fun i => (k.slope i).dz
  τ : Lifts fun i => (k.slope i).τ
  c : Lifts fun i => (k.base i).c
  Φ : Lifts fun i => (k.base i).Φ
  Ω : Lifts fun i => (k.base i).Ω

/-! ## Bias probe -/

/-- Spin at a primary (also negative primary). -/
def pinSpin (l : Label) : K := if 0 < l.q then 1 else -1

def firstVoice (l : Label) : Voice := (pinSpin l, 0, l.ell)

abbrev firstNote (l : Label) := l.note (firstVoice l)

structure Trial (i : k.Stop) (l : Label) : Prop where
  positive : 0 < l.q
  bright : Bright l.q
  key : Price 0 l.ell
  ground : Emission.Ground k.c.ω (k.base i) (firstNote l)

structure Guard (D : k.Stop → Label → K) : Prop where
  lifts : LiftsOn (Function.uncurry D) {x | Trial k x.1 x.2}
  arc {i} {l : K → Label} : (∀ t ∈ delta, Trial k i (l t)) → Arc l →
    Arc fun t => D i (l t)
  estimate {i l} : Trial k i l →
    let r := D i l - 2 * l.q * (k.base i).Λ (firstNote l)
    Price (k.c.ω * 0.47) r ∧
      (Price (k.c.ω * 0.38) l.b → Price (k.c.ω * 0.85) r)

/-! ## Word separation -/

section
variable (i : k.Stop) (l : Label)

/-- Note suitable to retain in broad band. -/
structure Touched : Prop where
  ground : Emission.Ground k.c.ω (k.base i) (firstNote l)
  gap {v : Voice} : v.Valid l → v ≠ firstVoice l → Price (-(0.201 * k.c.ω)) v.level →
    Emission.Clear k.c.ω (k.base i) (l.note v)

/-- No note need be retained: regular gaps, or a freeable ground note. -/
def Untouched : Prop :=
  (∀ v : Voice, v.Valid l → Price (-(0.201 * k.c.ω)) v.level →
    Emission.Clear k.c.ω (k.base i) (l.note v)) ∨
  (Touched k i l ∧ Low (0.77 * k.c.ω) ((k.base i).Λ (firstNote l)))

end

/-- A label on which to retain a note. -/
def OnePin (w : Word k.Glider) : Prop :=
  ∃ j, w = .single j 1 ∨ w = .single j (-1)

/-- Slide in temporal frequency, in Penrose label. -/
def shift (f : J.Frame) (l : Label) (d : K) : Label := l + f.lab (d, 0)

/-- Word usable in broad band, including temporal shift. -/
structure Ringable (i : k.Stop) (w : Word k.Glider) (l : Label) : Prop where
  bright : Bright l.q
  key : Price 0 l.ell
  pitch : Price (k.c.ω * 0.38) l.b
  shifted {m d} : IntK m → Price (-(k.c.ω * 1e-9)) m → Price k.c.ω d →
    let l' := shift (k.slope i) l (k.c.y.time.inherited * m + d)
    Price (k.c.ω * 0.38) l'.b ∧
    ((OnePin k w ∧ m = 0) → Touched k i l') ∧
    (¬ (OnePin k w ∧ m = 0) → Untouched k i l')

/-! ## Pitches -/

structure Folio where
  lab : k.Glider → Label
  freq : k.Glider → K
  tone : k.Glider → K

variable {k}

namespace Folio
variable (f : Folio k)

structure Vivid : Prop where
  lab : Lifts f.lab
  freq : Lifts f.freq
  tone : Lifts f.tone
  mesh (i) : IntK (f.freq i / k.c.mz)
  fine (i) : IntK (f.tone i / k.c.y.time.fine)
  block (s b) :
    ∑ i : Fin k.c.singers, f.freq (s, b, i) = k.c.mz * k.circuit.qty (s, b)
  coarse (s b) :
    IntK ((∑ i : Fin k.c.singers, f.tone (s, b, i)) / k.c.y.time.coarse)
  cost (i) : Price (-2 * k.c.ω) (f.tone i)
  linked (j) :
    let l := (k.slope j.1).lab (f.tone j, f.freq j)
    (f.lab j).1 = l.1 ∧ IntK ((f.lab j).ell - l.ell)
  trial (j) : Trial k j.1 (f.lab j)
  pitch (j) : Price (k.c.ω * 0.38) (f.lab j).b
  words {i w} : LocalWord k i w → w.len ≤ k.c.m.v 242.1 → w ≠ 0 →
    Ringable k i w (w.dot f.lab)

def Tuned (D : k.Stop → Label → K) : Prop :=
  ∀ j, Price (k.c.f * (2.1 * k.c.m.v 232.2)) (D j.1 (f.lab j))

end Folio
end Glider
end

namespace Glider

/-- Emission pitch selection. -/
class Choice : Prop where
  choose [Zoom] (c : Chance) :
    ∃ H : ℝ, 1 ≤ H ∧
      ∀ k : Kiosk, k.c = c → k.Good H → Court k →
      ∀ A, k.emission.Priced A →
      ∀ D, Guard k D →
      ∃ f : Folio k, f.Vivid ∧ f.Tuned D ∧ ∀ i, Captures k f.freq f.tone i (A i)

end Glider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
