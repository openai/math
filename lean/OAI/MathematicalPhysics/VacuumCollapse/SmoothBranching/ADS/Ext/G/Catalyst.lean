module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Calendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# G iteration: reserving the waves

Definitions for the frequency palettes and interpolation tables, which are
chosen at each scale *in advance*. These serve two purposes:

* letting us extract particular Laurent coefficients of the cubic
  response by interpolation;
* flexibility at launch to match moments between the two colors
  (needed for the quadratic "prepayment").

### Organization

A `Catalyst` is a choice of certain scalar arrays. From it and the frequency
scale, **all** the slots and wave labels can be computed (given the basic
geometric data, e.g. chords and wall coordinates). This file defines these
objects, without the geometry.

We index slots by integer vectors (`WSlot`), in a rectangular box; likewise
wave labels (`Label`). This includes the discrete Fourier indices to allow
the control in the cubic lemma to vary from ray to ray, as well as along
the rays.

See the black-hole manuscript. Our use of (hyperfinite) interpolation allows several
simplifications, including in the cubic matching. As in the manuscript we have slots
with three leaves, varying phases at fixed absolute amplitudes, allowing
the variation of cubic interactions without changing the quadratic means.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Ultra

/-- A table of scalars. See `Catalyst.Good`, `Catalyst.Sharp`. -/
structure Catalyst (α : Type) where
  /-- Carrier offset unit -/
  offset : α
  /-- Number of dilations -/
  count : α
  /-- Number of mirrors per color -/
  mirrors : α
  /-- Fourier index cutoff -/
  cap : α
  /-- Clock index cutoff -/
  band : α
  /-- Dilation factors -/
  factor : α → α
  /-- Dilation weights to extract a^(-2) -/
  weight : α → α
  /-- Amplitudes by mirror ID (z) and leaf -/
  amp : α → Fin 3 → α

variable [Zoom]

/-! ## Two colors

Red = true, odd chords. -/

open Classical in
def color (j : K) : Bool := decide (¬ IntK (j/2))

/-- Clock frequency. Opposite colors use separated frequencies. -/
def clockHz (r : ℝ) (p : Bool) : K :=
  mon (r * (if p then (-102/1000) else (-1/10)))

/-! ## Geometry of triads -/

/-- Carrier ratios. -/
def lambda (i : Fin 3) : K :=
  let x := K.sqrt 2
  if i = 0 then 1 else if i = 1 then x else -(1+x)

/-- Weighted slope λB, normalized. -/
def slope (i : Fin 3) : K :=
  let b := K.sqrt (1 / (1 + 1 / K.sqrt 2))
  if i = 0 then b else if i = 1 then -b else 0

def LambdaComb : Set K :=
  {x | ∃ p q : ℤ, x = ↑p + ↑q * K.sqrt 2}

variable {α : Type}

def mirrorID [Field α] (p : Bool) (i : α) : α := 2*i + (if p then 1 else 0)

namespace Catalyst

/-- Every basic carrier, before adding a sideband, will be `λ * rate * F`.
Here z is mirror ID, n the dilation index. -/
def rate [Field α] (c : Catalyst α) (z n : α) : α :=
  1 / (c.factor n)^2 + c.offset * z

variable (c : Catalyst K)

def dilations : MeasureZ K := gridBoxZ 0 (c.count-1)

def rows : MeasureZ K := gridBoxZ 0 (c.mirrors-1)

def idSet : Set K := (gridBoxZ 0 (2*c.mirrors-1)).set

def harmonics : MeasureZ K := gridBoxZ (-c.band) c.band

/-- Requirements on the table when used just for the *input* waves
(i.e. pending for next time). -/
structure Good (r : ℝ) : Prop where
  offset_nonneg : 0 ≤ c.offset
  count_ge : 1 ≤ c.count
  count_int : IntK c.count
  mirrors_ge : 1 ≤ c.mirrors
  mirrors_int : IntK c.mirrors
  cap_pos : 0 < c.cap
  cap_int : IntK c.cap
  cap_size : ExactPrice (-(r * (3 * σG))) c.cap
  band_pos : 0 < c.band
  band_int : IntK c.band
  band_size : ExactPrice (-(r / 1000)) c.band
  factor_mem : ∀ n ∈ c.dilations.set, c.factor n ∈ Set.Icc 1 2
  factor_lifts : LiftsOn c.factor c.dilations.set
  weight_lifts : LiftsOn c.weight c.dilations.set
  amp_lifts : LiftsOn c.amp c.idSet
  amp_zero : ∀ t, c.amp 0 t = 1
  offset_price : Price (-(r * τG)) c.offset
  count_price : Price (-(r * τG)) c.count
  mirrors_price : Price (-(r * τG)) c.mirrors
  weight_price : ∀ n ∈ c.dilations.set, Price (-(r * τG)) (c.weight n)
  amp_price : ∀ z ∈ c.idSet, Price (-(r * τG)) (c.amp z)

def spectrum (p : Bool) : Set K :=
  {x | ∃ i ∈ c.rows.set, ∃ n ∈ c.dilations.set, ∃ m ∈ LambdaComb,
    x = m * c.rate (mirrorID p i) n}

/-- Additional requirements when activating these waves. -/
structure Sharp (slack : K) : Prop where
  offset_price : Price 0 c.offset
  count_price : Price 0 c.count
  mirrors_price : Price 0 c.mirrors
  weight_price : ∀ n ∈ c.dilations.set, Price 0 (c.weight n)
  amp_price : ∀ z ∈ c.idSet, Price 0 (c.amp z)
  interp : ∀ p : ℤ, (∫ᶻ n, c.weight n * c.factor n ^ p ∂c.dilations)
    = (if p = -2 then 1 else 0)
  gap : ∀ p, ∀ x ∈ c.spectrum p, ∀ y ∈ c.spectrum (!p),
    2 * slack * (|x| + |y|) ≤ |x+y|

end Catalyst

/-! ## Slots and labels -/

/-- ℓ, e, (v_i). ℓ for choosing slightly tilted wall pencils; e for
triad tilt phases; v's to specify polarizations. All used through linear
functionals in ℝ³, and ranging over {-1,0,1} per component. -/
abbrev Taste (α : Type) :=
  (Fin 3 → α) × (Fin 3 → α) × (Fin 3 → Fin 3 → α)

/-- Frequencies in W and launch Fourier indices (u,Y). -/
abbrev Bandlet (α : Type) :=
  α × α × (Fin 3 → α)

/-- The axes are:

* (activation group, chord, taste)
* Fourier indices
* (mirror row, dilation, copy).
-/
abbrev WSlot (α : Type) :=
  (α × α × Taste α) × Bandlet α × α × α × α

/-- Additional coordinates: leaf (of 3), clock harmonic. -/
abbrev Label (α : Type) :=
  WSlot α × α × α

namespace Catalyst

section Box
variable [Field α] (c : Catalyst α)

def loBandlet : Bandlet α := (0, -c.cap, fun _ => -c.cap)

def hiBandlet : Bandlet α := (c.cap, c.cap, fun _ => c.cap)

def loSlot : WSlot α :=
  ((0, 0, -1), c.loBandlet, 0, 0, 0)

def hiSlot (beats : α) : WSlot α :=
  (((nAct : α)-1, beats-1, 1), c.hiBandlet, c.mirrors-1, c.count-1, 1)

def loLabel : Label α := (c.loSlot, 0, -c.band)

def hiLabel (beats : α) : Label α := (c.hiSlot beats, 2, c.band)

end Box

def slots (c : Catalyst K) (beats : K) : MeasureZ (WSlot K) :=
  gridBoxZ c.loSlot (c.hiSlot beats)

def labels (c : Catalyst K) (beats : K) : MeasureZ (Label K) :=
  gridBoxZ c.loLabel (c.hiLabel beats)

end Catalyst

namespace WSlot

abbrev group (s : WSlot α) : α := s.1.1
abbrev chord (s : WSlot α) : α := s.1.2.1
abbrev taste (s : WSlot α) : Taste α := s.1.2.2

/-- Wall slope perturbation. -/
abbrev ell (s : WSlot α) : Fin 3 → α := s.taste.1

/-- Triad tilt direction. -/
abbrev tilt (s : WSlot α) : Fin 3 → α := s.taste.2.1

abbrev pol (s : WSlot α) : Fin 3 → Fin 3 → α := s.taste.2.2
abbrev bandlet (s : WSlot α) : Bandlet α := s.2.1
abbrev mirror (s : WSlot α) : α := s.2.2.1
abbrev dil (s : WSlot α) : α := s.2.2.2.1
abbrev copyNum (s : WSlot α) : α := s.2.2.2.2

def index [NatCast α] (s : WSlot α) : ℕ :=
  Classical.epsilon (fun n => s.group = (n : ℕ))

def z (s : WSlot K) : K := mirrorID (color s.chord) s.mirror

end WSlot

namespace Label

abbrev slot (l : Label α) : WSlot α := l.1
abbrev clock (l : Label α) : α := l.2.2

def leaf [NatCast α] (l : Label α) : Fin 3 :=
  Classical.epsilon (fun i : Fin 3 => l.2.1 = i.val)

end Label

/-! ## Masks -/

/-- Characteristic half-width of a slot in the clock variable. -/
def maskWidth (r : ℝ) : K := mon (r * (500 * σG))

/-- Center of a slot's mask in the clock variable. Use positional notation
for an arbitrary ordering of the axes. -/
def WSlot.mark (s : WSlot K) (r : ℝ) : K :=
  letI := Fintype.ofFinite (Cart.Index (WSlot K))
  1/2 + ∑ j, Cart.coord s ((Fintype.equivFin _).symm j) *
    (mon (r * (5 * σG))) ^ (j.val+1)

/-- Bump near the integers, of width less than `maskWidth`. -/
def mask (r : ℝ) (θ : K) : K :=
  K.smoothTransition (2-2*(K.sin (K.pi*θ) / maskWidth r)^2)

def maskHat (r : ℝ) : K → KC :=
  fourierCoeffZ (fun x => KC.ofK (mask r x))

/-- Common cubic mask factor. -/
def maskCube (r : ℝ) : K :=
  ∫ᶻ x, mask r x ^ 3 ∂unitZ

/-! ## Wall phase recipe

Phases are in cycles (for `KC.wave`). u is the offset
from the chord center, and Y the (co-rotating) angular coordinate.
The wall waveform of a leaf in the slot is given by

* the factor `wave (phase ..)`;
* the mask `mask r (slotClock .. - s.mark r)`;
* an imaginary constant `I * strength`;
* a windowing factor and a spatial tensor `v ⊗ v`, specified
  later.

One can also shift this waveform by clock and hard angles. A constant
phase may be assigned per leaf to adjust cubic outputs.

The quantities for **labels** use no shift by `mark`. This is because for
a single monochromatic input (one clock harmonic) this is just a constant
of modulus one, irrelevant in the quadratic output.
-/

def leanU (r : ℝ) (ell : Fin 3 → K) (u : K) (Y : Fin 3 → K) : K :=
  u + mon (r * 2) * (ell ⬝ᵥ Y)

/-- Common Fourier box period for group n. -/
def boxTime (r : ℝ) (n : ℕ) : K :=
  mon (r * (pitchRate n - 3 * σG))

namespace WSlot

def wavenumber (s : WSlot K) (r : ℝ) : K :=
  s.bandlet.1 / boxTime r s.index

/-- Secondary launch phase on the sloped cut. -/
def launchPhase (s : WSlot K) (r : ℝ) (u' : K) (Y : Fin 3 → K) : K :=
  (s.bandlet.2.1 * u' + s.bandlet.2.2 ⬝ᵥ Y) / boxTime r s.index

/-- Tilt numerator (divided by a in the phase). -/
def tiltPhase (s : WSlot K) (r : ℝ) (i : Fin 3) (Y : Fin 3 → K) : K :=
  slope i * K.sqrt (s.wavenumber r) * (s.tilt ⬝ᵥ Y)

def slotClock (s : WSlot K) (r : ℝ) (u : K) (Y : Fin 3 → K) : K :=
  clockHz r (color s.chord) * leanU r s.ell u Y

end WSlot

namespace Catalyst

variable (c : Catalyst K) (r : ℝ)

/-- Dilation parameter a. -/
def alpha (s : WSlot K) : K :=
  c.factor s.dil * mon (r/2)

/-- Relative carrier frequency (`hz` divided by F). -/
def tone (s : WSlot K) (i : Fin 3) : K :=
  c.rate s.z s.dil * lambda i

def hz (s : WSlot K) (i : Fin 3) : K :=
  mon (-r) * c.tone s i

def phase (s : WSlot K) (i : Fin 3) (u : K) (Y : Fin 3 → K) : K :=
  let u' := leanU r s.ell u Y
  c.hz r s i * u' + s.tiltPhase r i Y / c.alpha r s +
    if i = 0 then s.launchPhase r u' Y else 0

def strength (k : ℕ) (s : WSlot K) (i : Fin 3) : K :=
  mon (r * stake k s.index) * c.alpha r s ^ 2 * c.amp s.z i

def labelPhase (l : Label K) (u : K) (Y : Fin 3 → K) : K :=
  c.phase r l.slot l.leaf u Y + l.clock * l.slot.slotClock r u Y

def labelHz (l : Label K) : K :=
  c.hz r l.slot l.leaf

def labelWeight (k : ℕ) (l : Label K) : KC :=
  maskHat r l.clock * KC.I * (c.strength r k l.slot l.leaf : KC)

end Catalyst

/-! ## Real certificates

In a real checkpoint we carry a table meeting the basic size tests
`GoodR`. When moving from one checkpoint to the next, we are free
to require additional tests on the table for the **current** scale;
the waves there are about to be activated. For the table to go into
the **next** checkpoint, we accept *any* table meeting just the basic
tests. This flexibility is helpful in implementing the iteration.

`FineR` below gives additional tests for the current table (at level n).
When executing the step at K level we would like to have these for all
standard n.
-/

namespace Catalyst

variable (c : Catalyst ℝ)

def dilationsR : Finset ℤ := Finset.Icc 0 (⌊c.count⌋-1)
def rowsR : Finset ℤ := Finset.Icc 0 (⌊c.mirrors⌋-1)
def idsR : Finset ℤ := Finset.Icc 0 (2*⌊c.mirrors⌋-1)

structure BoundR (b : ℝ) : Prop where
  offset_le : c.offset ≤ b
  count_le : c.count ≤ b
  mirrors_le : c.mirrors ≤ b
  weight_le : ∀ n ∈ c.dilationsR, |c.weight n| ≤ b
  amp_le : ∀ z ∈ c.idsR, ∀ t, |c.amp z t| ≤ b

structure GoodR (F : ℝ) : Prop where
  offset_nonneg : 0 ≤ c.offset
  count_ge : 1 ≤ c.count
  count_int : ∃ n : ℤ, ↑n = c.count
  mirrors_ge : 1 ≤ c.mirrors
  mirrors_int : ∃ n : ℤ, ↑n = c.mirrors
  cap_int : ∃ n : ℤ, ↑n = c.cap
  cap_mem : c.cap ∈ Set.Icc (F ^ (3 * σG)) (2 * F ^ (3 * σG))
  band_int : ∃ n : ℤ, ↑n = c.band
  band_mem : c.band ∈ Set.Icc (F ^ (1/1000 : ℝ)) (2 * F ^ (1/1000 : ℝ))
  factor_mem : ∀ n ∈ c.dilationsR, c.factor n ∈ Set.Icc 1 2
  amp_zero : ∀ t, c.amp 0 t = 1
  bound : c.BoundR (F ^ τG)

def spectrumR (N : ℕ) (p : Bool) : Set ℝ :=
  {x | ∃ i ∈ c.rowsR, ∃ n ∈ c.dilationsR, ∃ a b : ℤ,
    a.natAbs ≤ N ∧ b.natAbs ≤ N ∧
    x = (a + b * Real.sqrt 2) * c.rate (mirrorID p (i : ℝ)) n}

structure FineR (N : ℕ) (F slack : ℝ) : Prop where
  bound : c.BoundR (F ^ (1/(N+1 : ℝ)))
  interp : ∀ p : ℤ, p.natAbs ≤ N →
    (∑ n ∈ c.dilationsR, c.weight n * c.factor n ^ p) =
      (if p = -2 then 1 else 0)
  gap : ∀ p, ∀ x ∈ c.spectrumR N p, ∀ y ∈ c.spectrumR N (!p),
    2 * slack * (|x| + |y|) ≤ |x+y|

end Catalyst

def snapZ (x : ℝ) : ℝ := ⌊x+1/2⌋

/-- Compatibility of a real catalyst with a semantic one. -/
structure Catalyst.Fits (c : Catalyst K) (raw : Hy (Catalyst ℝ)) : Prop where
  offset : Reads c.offset raw.offset
  count : Reads c.count raw.count
  mirrors : Reads c.mirrors raw.mirrors
  cap : Reads c.cap raw.cap
  band : Reads c.band raw.band
  factor : ModelsOn c.factor (raw.factor ∘ snapZ) c.dilations.set
  weight : ModelsOn c.weight (raw.weight ∘ snapZ) c.dilations.set
  amp : ModelsOn c.amp (raw.amp ∘ snapZ) c.idSet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
