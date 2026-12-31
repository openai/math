module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Depth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAlmanac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Annulus chamber placements

Geometric vocabulary in the compact iteration, cf. ADS `dann`
(apertures and the radial and angular itinerary). `D.Dial` packages the
main lengths of one era, indexed as for ordinary packets. Except for a
special startup rule,
`W` is the squared D₀ from **one era earlier**; the first actuating tier,
H, has radial scale a constant times `W`. `δ` is likewise for emission leading
into this era. H is followed by O then L, at radial scales two different
constant multiples of δ². The actuators use short chords on each aperture;
the radial scales give chord length squared. There's also a lip at its own
much finer scale. `pi` gives a pitch scale (unrelated to Real.pi).

Angle ranges progress in concert with depth. Inside one era's chambers,
apertures telescope in units of `Δ`, in normalized pocket angle Y. This
unit is much larger than typical angular motions across a chamber but much
smaller than the geometry widths. Successive eras get wider apertures.
In the case of a full ring, the angular tests are bypassed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc T.Glide

namespace D

/-- Dimensions of an era's chambers. -/
@[ext] structure Dial (R : Type) where
  /-- Base depth unit of lip -/
  a : R
  /-- Squared D₀, from preceding stage (or startup rule) -/
  W : R
  /-- δ from preceding stage (or startup rule) -/
  δ : R
  /-- Chord pitch scale -/
  pi : R
  /-- Aperture unit -/
  Δ : R
  /-- Auxiliary width -/
  χ : R

namespace Dial

section
variable {R : Type} [Field R] (d : Dial R)

abbrev Hdiam [Request] [Design] : R := ((c 42 : R) / 2) * d.W

abbrev Odiam : R := d.δ ^ 2

abbrev Ldiam : R := 1e-14 * d.Odiam

abbrev lipDiam : R := 20 * d.a

/-- Radius of an aperture at rung `t`, pocket units. Apertures expand
by *decreasing* t; in practice t is positive and limited. -/
def edge (b : Ann R) (t : R) : R := b.a * b.door / 2 - t * d.Δ

end

section

variable [Zoom] (d : Dial K)

/-- Aperture test with halo: allow an infinitesimal (in rung units).
This keeps the test stable under short motions. `y` is a Y coordinate,
not s; offsets by turns (converted to Y) allowed. -/
def Ap (b : Ann K) (t y : K) : Prop :=
  b.orient = 1 ∨
    ∃ i v, Turn v ∧
      ∀ r : ℝ, 0 < r → |y - b.a * (b.center i + v)| ≤ d.edge b t + K.real r * d.Δ

def Admit (b : Ann K) (t : K) (X : Fin 4 → K) : Prop :=
  ∃ q, b.Wide (q 2) ∧ b.chart q = X ∧ d.Ap b t (b.a * q 3)

end

/-! ## Rendering -/

section
variable [Zoom]

structure Renders (d : Dial K) (u : Hy (Dial ℝ)) : Prop where
  a : Reads d.a u.a
  W : Reads d.W u.W
  δ : Reads d.δ u.δ
  pi : Reads d.pi u.pi
  Δ : Reads d.Δ u.Δ
  χ : Reads d.χ u.χ

instance : Reps (Dial K) (Dial ℝ) where
  Reads := Renders
  exists_reads d :=
    ⟨⟨rep d.a, rep d.W, rep d.δ, rep d.pi, rep d.Δ, rep d.χ⟩,
     ⟨.rep _, .rep _, .rep _, .rep _, .rep _, .rep _⟩⟩
  unique {x u v} h k := by
    exact Dial.ext (h.a.uniq k.a) (h.W.uniq k.W) (h.δ.uniq k.δ)
      (h.pi.uniq k.pi) (h.Δ.uniq k.Δ) (h.χ.uniq k.χ)
  congr h e :=
    ⟨h.a.congr (e.mono fun f => congrArg a f),
     h.W.congr (e.mono fun f => congrArg W f),
     h.δ.congr (e.mono fun f => congrArg δ f),
     h.pi.congr (e.mono fun f => congrArg pi f),
     h.Δ.congr (e.mono fun f => congrArg Δ f),
     h.χ.congr (e.mono fun f => congrArg χ f)⟩

end

variable [Request] [Design] [Forecast]

/-! ## Reading off a pair of frequencies and a menu -/

abbrev room (m : Menu) : ℝ := 1 / (m.v 244.8 : ℝ)

abbrev buffer (m : Menu) : ℝ := 1 / (m.v 244.95 : ℝ)

abbrev startupW (m : Menu) := 1 / (m.v 244.55 : ℝ)
abbrev startupWidth (m : Menu) := 1 / (m.v 244.5 : ℝ)
abbrev startupPitch (m : Menu) := 1 / (m.v 244.6 : ℝ)

/-- Prices in powers of the zoom unit. -/
def fees (startup : Bool) (m : Menu) (old x : ℝ) : Dial ℝ where
  a := Depth.lip x
  W := if startup then x * startupW m else Depth.W old
  δ := if startup then x * startupWidth m else x * db m
  pi := if startup then x * startupPitch m else Depth.pitch old
  Δ := x * room m
  χ := x * buffer m

def real (startup : Bool) (m : Menu) (oldX X : ℝ) : Dial ℝ where
  a := X ^ (-(10 : ℝ))
  W := if startup then X ^ (-startupW m) else oldX ^ (-(2 * (Depth.U : ℝ)))
  δ := if startup then X ^ (-startupWidth m) else X ^ (-db m)
  pi := if startup then X ^ (-startupPitch m) else oldX ^ (-((Depth.U : ℝ) / 10))
  Δ := X ^ (-room m)
  χ := X ^ (-buffer m)

variable [Zoom]

def atPrices (p : Dial ℝ) : Dial K :=
  ⟨mon p.a, mon p.W, mon p.δ, mon p.pi, mon p.Δ, mon p.χ⟩

omit [Request] [Design] [Forecast] in
private theorem reads_pow (x p : ℝ) : Reads (mon (x * p)) (stepR (-x) ^ (-p)) := by
  refine (Reads.mon _).congr (.of_forall ?_)
  intro i
  rw [stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul_neg]

theorem reads_clock (startup : Bool) (m : Menu) (old x : ℝ) :
    Reads (fees startup m old x).atPrices (real startup m (stepR (-old)) (stepR (-x))) := by
  cases startup
  case true =>
    exact ⟨reads_pow x 10, reads_pow x (startupW m), reads_pow x (startupWidth m),
      reads_pow x (startupPitch m), reads_pow x (room m), reads_pow x (buffer m)⟩
  refine ⟨reads_pow x 10, ?_, reads_pow x (db m), ?_, reads_pow x (room m),
    reads_pow x (buffer m)⟩
  · have h : Depth.W old = old * (2 * (Depth.U : ℝ)) := mul_left_comm ..
    change Reads (mon (Depth.W old)) _
    rw [h]
    exact reads_pow ..
  · have h : Depth.pitch old = old * ((Depth.U : ℝ) / 10) :=
      mul_div_assoc old (Depth.U : ℝ) 10
    change Reads (mon (Depth.pitch old)) _
    rw [h]
    exact reads_pow ..

end Dial

end D

variable [Request] [Design] [Forecast]

/-- Dial for the current era (incoming squared D₀). -/
def Almanac.dial (a : Almanac ℝ) : D.Dial ℝ :=
  D.Dial.real (a.age == 0) a.oldPage a.oldX a.X

/-- Dial leading out of this era; doesn't rely on the successor menu. -/
def Almanac.nextDial (a : Almanac ℝ) : D.Dial ℝ :=
  D.Dial.real false a.page a.X (a.X ^ a.page.ratio)

variable [Zoom]

def Slip.dialPrices (s : Slip) : D.Dial ℝ :=
  D.Dial.fees (s.age == 0) s.oldPage s.old s.x

def Slip.nextDialPrices (s : Slip) : D.Dial ℝ :=
  D.Dial.fees false s.page s.x s.f

def Slip.dial (s : Slip) : D.Dial K := s.dialPrices.atPrices

def Slip.nextDial (s : Slip) : D.Dial K := s.nextDialPrices.atPrices

theorem Slip.reads_dial {a : Hy (Almanac ℝ)} (s : Slip)
    (hage : Ev (a.age = s.age))
    (hm : Ev (a.oldPage = s.oldPage)) (hx : Ev (a.X = stepR (-s.x)))
    (hy : Ev (a.oldX = stepR (-s.old))) : Reads s.dial a.dial := by
  refine (D.Dial.reads_clock ..).congr ?_
  filter_upwards [hage, hm, hx, hy] with i e j f g
  rw [Almanac.dial, e, j, f, g]

theorem Slip.reads_nextDial {a : Hy (Almanac ℝ)} (s : Slip)
    (hm : Ev (a.page = s.page)) (hx : Ev (a.X = stepR (-s.x))) :
    Reads s.nextDial a.nextDial := by
  refine (D.Dial.reads_clock ..).congr ?_
  filter_upwards [hm, hx] with i e f
  rw [Almanac.nextDial, e, f, Slip.f, ← neg_mul, stepR_eq, stepR_eq,
    Real.rpow_mul_natCast Zoom.pos.le]

/-- The incoming prices match the outgoing prices. -/
theorem Slip.dialPrices_step (s t : Slip)
    (ha : t.age ≠ 0) (hm : t.oldPage = s.page) (ho : t.old = s.x) (hf : t.x = s.f) :
    t.dialPrices = s.nextDialPrices := by
  rw [dialPrices, nextDialPrices, hm, ho, hf, show (t.age == 0) = false by simpa using ha]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
