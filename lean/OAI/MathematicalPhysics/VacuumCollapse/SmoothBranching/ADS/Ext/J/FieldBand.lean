module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldSpectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage

/-!
# Hard bands

See ADS jbelt ("bands") and F E2. We express bands of angular
and oscillator energy localization using exact support and widths
in K.

* `Window P R` uses the energy exponents P (radial) and R (angular).
  `Wide`: one broad spectral range.
* `Hard`: finer band after centering at pitch. This includes both
  small-q and large-q bands of jbelt. In particular at small q
  we allow full radial frequencies at the center.
* `Rest.Pass`: inverting within a band, with cost.
* Junction parameters for spectral inversions. We only need note
  keys and levels within a fixed power range, as in jfabric. The
  slot modes used are near resonance, with level of order at most n
  in prices.

This file gives vocabulary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-! ## Bands -/

section
variable {A T : Type}

/-- Zero section field in two variables. -/
def onSlice (f : K4 → A) (z : K × K) : A := f (section4 z.1 z.2)

/-- Field in the frame at offset y (scalar change of variables;
no tensor transformation). -/
def Plane.centered (p : Plane) (y : K) (f : K4 → A) : K4 → A :=
  fun X => f (p.site y X)

/-- Energy extent in the normal direction. -/
def Within [Zero A] (P : ℝ) (q : K) (f : K4 → A) : Prop :=
  ∀ X, f X ≠ 0 → Price (-P) (q * X 2 ^ 2)

variable [Arcs A] [Reps A T] [Zero A] [SMul KC A]

/-- Oscillator window. -/
structure Window (P R : ℝ) (l : Label) (f : K4 → A) : Prop extends Profile l f where
  within : Within P l.q f
  hol (x s : K) : Hol (onSlice f) ({t | High P (l.q * (t - x) ^ 2)} ×ˢ disc R s)

abbrev Wide (R : ℝ) (l : Label) (f : K4 → A) : Prop := Window R R l f

/-- Normal disc of width proportional to one plus distance. -/
def ratioDisc (N : ℝ) (x : K) : Set K :=
  {t | High N ((t - x) / (1 + |x|))}

/-- Junction hard band. -/
structure Hard (p : Plane) (N : ℝ) (l : Label) (f : K4 → A) : Prop extends Profile l f where
  within : Within N l.q (p.centered l.pitch f)
  hol (x s : K) : Hol (onSlice (p.centered l.pitch f)) (ratioDisc N x ×ˢ disc N s)

end

namespace Rest

/-- Inversion on a space, with a price loss. -/
structure Pass (G : Rest) (l : Label) (Y : MF) (S : MF → Prop) (loss : ℝ) : Prop where
  slot : S Y
  slot_light : Light Y
  solves ⦃f : MF⦄ ⦃a : KC⦄ : S f → SymF f → (Y = 0 → a = 0) →
    G.Clean l Y f a (G.answer Y f a).1 (G.answer Y f a).2
  maps ⦃f : MF⦄ ⦃a : KC⦄ : S f → SymF f → (Y = 0 → a = 0) → S (G.answer Y f a).1
  price ⦃f : MF⦄ ⦃a : KC⦄ ⦃p : ℝ⦄ : S f → SymF f → (Y = 0 → a = 0) →
    Price p f → Price p a → Price (p - loss) (G.answer Y f a)

end Rest

/-! ## Junction ranges -/

variable [Request] [Design] [Forecast]

namespace Params

variable (p : Params)

/-- Price cost corresponding to `n`. -/
abbrev bandN := p.fy p.β

/-- Price range of pitches. -/
abbrev pitchR := p.ny (p.v 230.30)

/-- Broad oscillator energy range. -/
abbrev bandR := p.ny (p.v 230.34)

/-- Isolation threshold for retained slots. -/
abbrev pinR := p.ny (p.v 230.45001)

/-- Cost allowance for hard no-slot inversions **in addition** to
a possible divisor. -/
abbrev overhead := p.ny (p.v 230.38)

/-- Cost allowance for hard inversions with a retained slot. -/
abbrev pinLoss := p.ny (p.v 230.450005)

end Params

namespace Stage

variable (s : Stage)

/-- Admissible pitch and charge. -/
structure Audible (l : Label) : Prop where
  top : Price (-s.bandN) l.q
  low : Low 0 l.q
  pitch : Price (-s.pitchR) l.pitch

/-- Plane spectral gap through the indicated band. -/
def Gap (l : Label) (g : ℝ) : Prop :=
  ∀ i : Voice, i.Valid l → Price (-s.bandR) i.level → Low g (s.Λ (l.note i))

/-- Near-resonant note. -/
structure Tuned (n : Note) : Prop where
  valid : n.Valid
  audible : s.Audible n.lab
  level : Price (-s.bandN) n.level
  near : Price s.pinR (s.Λ n)

/-- Isolated frequency indices to be tested. -/
def TestReed (r : Reed) : Prop := s.Tuned (s.baseNote r)

/-- Stage pilot condition, without reversal or vacuum. -/
abbrev Timber (G : Rest) : Prop :=
  Pilot s.toPlane (s.fy s.b') (s.fy ((1 - s.β) / 2)) G

def keys (G : Rest) : Keyboard := ⟨s.frame, G.pen s.α⟩

abbrev hard {A T : Type} [Arcs A] [Reps A T] [Zero A] [SMul KC A]
    (l : Label) (f : K4 → A) : Prop :=
  Hard s.toPlane s.bandN l f

end Stage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
