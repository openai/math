module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPISprig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Octave.TensorLow

/-!
# Washing transition profiles

The raw conditions on full scalar fields: a good ambient algebra for
the color-by-color argument. Most importantly, we can use scalar ruling
transport in a pure sector and stay in it. This uses the pose hypothesis
about the hinge.

We also get an *exact* formula for the washed field in position space,
not just a statement about Fourier coefficients. It involves a tilt of
the clocks that matches song (singular representative phase) differences
on the chord. See also ADS `dann`, F.C12.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical
open ChirpPair (Side)

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom]

namespace Lyre.Skin

variable (s : Skin m) (h : Hue m)

/-- Factor at a child (in affine coordinates), including the
Jacobian for using slope as integration variable. -/
def factor (o : Axis.Use) (side : Side) (a : Coord K) : K :=
  let w := s.b.wing h
  w.warp.stretch (w.warp.bend a) *
    match side with
    | .plus => w.aboveFactor a.1 o a.2
    | .minus => w.belowFactor a.1 o a.2

variable [E.Size]

/-- Tilt law, at a fixed set of knots in this color. -/
structure Tilt (knots : Knots m K)
    (tilt : Coord K → Coord K → Mode m K) : Prop where
  hard (a d) : ∃ p, p .mask = 0 ∧ tilt a d = Yard.embed h p
  dot (a d) (k : Mode m K) : ((score k).hard h).knot = knots →
    k ⬝ᵥ tilt a d =
      (s.b.song h ((score k).hard h) a - s.b.song h ((score k).hard h) d) / (2 * K.pi)

end Lyre.Skin

namespace Octave

variable [E.Size] {α β ρ : Type} {ι : α → Type} [LinearOrder α]

namespace Console

variable (c : Console m β ρ) (u : Stop m ι)

section

variable (h : Hue m)

/-- Evaluate on the sheet at chart coordinates.
The clocks include the focus clocks. -/
def atChart (f : Sheet β ι ρ) (b : β) (θ : Clocks ι) (v : ρ → K)
    (a : Coord K) : KC :=
  f b (θ, v, (c.b.chart h).pos a)

/-- One side of the transport, in slope variables. Includes a
child flare to make a through-light formula possible even
off the occupancy. -/
def branch (tilt : Coord K → Coord K → Tone m) (o : Axis.Use) (side : Side)
    (f : Sheet β ι ρ) (b : β) (θ : Clocks ι) (v : ρ → K) (a : Coord K) : KC :=
  let w := c.b.wing h
  ∫ᶻ t in 0..3,
    let d := w.warp.unbend (a.1, w.warp.slope a + side.sign * t)
    (c.skin.factor h o side d : KC) *
      (flare 3 ((c.b.chart h).light d) *
       c.atChart h f b (θ + u.point (tilt a d)) v d)

/-- Exact transport formula through light, with a compatible tilt. -/
def Rinse (k : Tone m) (o : Axis.Use) (f g : Sheet β ι ρ) : Prop :=
  ∃ tilt, c.skin.Tilt h ((score k).hard h).knot tilt ∧
    ∀ b θ v a, c.b.Lit h a →
      c.atChart h g b θ v a =
        (c.kit.cut ((c.b.chart h).pos a) : KC) *
        (c.branch u h tilt o .minus f b θ v a +
          c.branch u h tilt o .plus f b θ v a)

end

variable (l : Sleeve β ι ρ)

abbrev patch (h : Hue m) : Set K4 := {x | c.skin.enjoys h ∧
  x ∈ c.skin.shutter ∧ x ∈ c.skin.footprint h}

/-- One-color raw requirements, including support even on the mean. -/
structure VRaw (h : Hue m) (y : Sheet β ι ρ) : Prop where
  mild : c.Mild l y
  uniform : Stop.Wide l.fee y
  free (b) : Clocks.Free l.pre (y b)
  uses : u.Uses {h} y
  support (b z) : y b z ≠ 0 → z.2.2 ∈ c.patch h

variable (yards : β → Yard m ρ)

/-- Positive seed as field. -/
def shoots (P : Post m K) (e : Leaf m) (I : β → Ink ρ) (i j : Fin 4) : Sheet β ι ρ :=
  fun b z => (yards b).seed P e (I b) (u.dialAt z.1, z.2) i j

variable [Finite ρ]

/-- Ambient algebra predicate. -/
structure Breeze (f : Sheet β ι ρ) : Prop where
  good : Hull.Good f
  grows (b θ) : (yards b).Grows (u.focus f b θ)

structure Fits [Flute] : Prop where
  proper (b) : (yards b).Proper
  skin (b) : (yards b).skin = c.skin
  pre : u.note ∉ l.pre
  cost : c.skin.cost ≤ l.fee
  bulk : l.fee ≤ l.bulk
  breeze : l.breeze = Breeze u yards

/-- Laws for the ambient algebra and its one-color raw profiles. -/
structure Wax : Prop where
  calm : c.Calm u l
  coeffs : Coeffs (c.Mild l)
  mild_star {f} : c.Mild l f → c.Mild l (star f)
  mild_dx {f} : c.Mild l f → ∀ i, c.Mild l (f.dx i)
  mild_panel (h) : u.Panel c.band h (c.Mild l)
  stable (h) : Hull.Stable (c.VRaw u l h)
  mul {h f g} : c.Mild l f → (∀ b, Clocks.Free l.pre (f b)) → u.Uses {h} f →
    c.VRaw u l h g → c.VRaw u l h (f * g)
  star {h f} : c.VRaw u l h f → c.VRaw u l h (star f)
  dx {h f} : c.VRaw u l h f → ∀ i, c.VRaw u l h (f.dx i)
  panel (h) : u.Panel c.band h (c.VRaw u l h)
  marker {P e I} : (∀ b, (yards b).Launches P e (I b)) →
    ∀ i j, c.VRaw u l e.hue (shoots u yards P e I i j)
  pure {f k h} : Pure k → (score k).anchor = h →
    c.Mild l f → (∀ b, Clocks.Free l.pre (f b)) → Sector u k f →
      c.VRaw u l h f
  wash {h k} : c.Has k → Pure k → (score k).anchor = h →
    ∀ {f}, c.VRaw u l h f → Sector u k f →
      ∀ o, ∃ g, c.VRaw u l h g ∧ Sector u k g ∧
        c.Carries u k o f g ∧ c.Rinse u h k o f g

variable {c u l yards}
omit [Finite ρ]

theorem Wax.raw_stream (w : c.Wax u l yards) (h) :
    c.Stream u 0 h (c.VRaw u l h) := by
  intro k hk _ p a f hf s o
  obtain ⟨g, hg, sg, r, _⟩ := w.wash hk p a hf s o
  exact ⟨g, hg, sg, r⟩

theorem Wax.stream (w : c.Wax u l yards) (pre : l.pre = ∅) (h) :
    c.Stream u 0 h (c.Mild l) := by
  intro k hk n p a f hf s o
  have v := w.pure p a hf (by rw [pre]; exact fun _ _ ha => ha.elim) s
  obtain ⟨g, hg, sg, r⟩ := w.raw_stream _ k hk n p a f v s o
  exact ⟨g, hg.mild, sg, r⟩

/-- The full criterion if all ground coefficients are mild. -/
theorem Wax.blue (w : c.Wax u l yards) (pre : l.pre = ∅)
    (air : ∀ p, c.air p → c.Mild l p.inert) :
    c.Blue u 0 (c.Mild l) where
  crew :=
    { toStable := w.coeffs.toStable
      mul := fun hp => w.coeffs.mul (air _ hp)
      dx := w.mild_dx
      hol := fun hf b z => ⟨_, (hf.uniform b).hol z⟩ }
  coat hf := w.calm.coat hf.breeze
  panel := w.mild_panel
  stream := w.stream pre

end Console
end Octave

open Octave

class Wash [Request] [Design] [Forecast] [Flute] [E.Size] : Prop where
  wax [Zoom] {m : Menu} {α β ρ : Type} {ι : α → Type}
      [LinearOrder α] [Finite α] [∀ a, Finite (ι a)] [Finite ρ]
      {c : Console m β ρ} {u : Stop m ι} {l yards} :
    c.Fits u l yards → c.Wax u l yards

namespace Octave.Console.Fits
alias wax := Wash.wax
end Octave.Console.Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
