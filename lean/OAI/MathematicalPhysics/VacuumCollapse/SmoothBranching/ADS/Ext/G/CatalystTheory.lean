module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Catalyst.Recipe

/-!
# Tools for catalysts

Contract `ADS.Ext.G.Catalyst.Theory`. Includes:
* calculus on the grid of slots and the related grid of monochromatic labels
* frequency bounds
* facts about masks
* moment matching (launch catalyst)
* coefficient extraction by interpolation.

For orientation see also `G.Catalyst`. As usual, prices need not be positive;
we give a price bound in the convention "valuation at least".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

/-- The slot interval (modulo one). A mask centered at the mark is
supported inside here, even with slight shifts. -/
def WSlot.Near (s : WSlot K) (r : ℝ) (θ : K) : Prop :=
  ∃ i, IntK i ∧ High (r * (400*σG)) (θ - s.mark r - i)

namespace Catalyst

/-! ## Masks -/

/-- Protector, centered at zero: 1 on the slot interval about zero.
It is just a wider mask. -/
def protector (r : ℝ) : K → K :=
  mask (r * (7/10))

structure MaskRules (r : ℝ) : Prop where
  periodic : PeriodicZ (mask r)
  lifts : Lifts (mask r)
  mem : ∀ θ, mask r θ ∈ Set.Icc 0 1
  hol (x) : Hol (mask r) (disc (r * (500*σG)) x)
  -- support
  inner {x} : 10 * |x| ≤ maskWidth r → mask r x = 1
  support {x} : mask r x ≠ 0 → ∃ i, IntK i ∧ |x-i| ≤ maskWidth r
  near {θ shift : K} {s : WSlot K} :
    Price (r * (500*σG)) shift → mask r (θ + shift - s.mark r) ≠ 0 →
    s.Near r θ
  protect {θ} {s : WSlot K} : s.Near r θ → protector r (θ - s.mark r) = 1
  -- Fourier data
  hat_lifts : Lifts (maskHat r)
  hat_price : Price 0 (maskHat r)
  band {x} : IntK x → maskHat r x ≠ 0 → Price (-(r * (500*σG))) x
  cube_price : Price 0 (maskCube r)
  cube_low : Low (r * (500*σG)) (maskCube r)

/-! ## Boxes and indexing -/

variable (c : Catalyst K) (beats : K)

/-- Sub-grids as measures. -/
def chords (beats : K) : MeasureZ K := gridBoxZ 0 (beats - 1)

def bandlets : MeasureZ (Bandlet K) := gridBoxZ c.loBandlet c.hiBandlet

def tastes : MeasureZ (Taste K) := gridBoxZ (-1) 1

structure SlotBox (s : WSlot K) : Prop where
  group : ∃ i : ℕ, i < nAct ∧ s.group = i
  chord : s.chord ∈ (chords beats).set
  taste : s.taste ∈ tastes.set
  bandlet : s.bandlet ∈ c.bandlets.set
  mirror : s.mirror ∈ c.rows.set
  dilation : s.dil ∈ c.dilations.set
  copy : s.copyNum = 0 ∨ s.copyNum = 1

structure LabelBox (l : Label K) : Prop where
  slot : l.slot ∈ (c.slots beats).set
  leaf : ∃ i : Fin 3, l.2.1 = i.val
  clock : l.clock ∈ c.harmonics.set

/-! ## Discrete switching

Some features of the labels, e.g. leaves and activation indices,
can be determined fully discretely. Here is our way of using a discrete
choice such as this in the construction of lifts.
-/

section
variable {A B R S I : Type} [Reps A R] [Reps B S] {U : Set A} {V : Set B}

def Flags (f : A → I) (U : Set A) : Prop :=
  ∃ g : Hy (R → I), ∀ ⦃a⦄, a ∈ U → ∀ ⦃x : Hy R⦄, Reads a x → Ev (g x = f a)

omit [Zoom] in
theorem Flags.comp {f : A → I} (hf : Flags f U) {g : B → A} (hg : LiftsOn g V)
    (hs : Set.MapsTo g V U) : Flags (fun x => f (g x)) V :=
  let ⟨r, hr⟩ := hf
  let ⟨s, hs'⟩ := hg
  ⟨r ∘ s, fun _ hb _ hy => hr (hs hb) (hs' hb hy)⟩

omit [Zoom] in
theorem Flags.split {f : A → I} (hf : Flags f U)
    {g : A → B} (hg : ∀ i, LiftsOn g {x | x ∈ U ∧ f x = i}) :
    LiftsOn g U := by
  obtain ⟨r, hr⟩ := hf
  choose s hs using hg
  refine ⟨fun [UIdx] x => s (r x) x, fun {a} ha {x} hx => ?_⟩
  exact (hs (f a) ⟨ha,rfl⟩ hx).congr
    ((hr ha hx).mono fun h => congrArg (fun i => s i x) h.symm)

omit [Zoom] in
theorem Flags.lift {f : A → I} (hf : Flags f U) (m : I → B) :
    LiftsOn (fun x => m (f x)) U := by
  refine hf.split fun i => ?_
  obtain ⟨y, hy⟩ := exists_reads (m i)
  exact ⟨fun _ => y, fun a ha _ _ => show Reads (m (f a)) y from ha.2.symm ▸ hy⟩

end

structure BoxRules : Prop where
  slot {s} : s ∈ (c.slots beats).set ↔ SlotBox c beats s
  label {l} : l ∈ (c.labels beats).set ↔ LabelBox c beats l
  index {s : WSlot K} {i : ℕ} : s.group = i → s.index = i
  leaf {l : Label K} {i : Fin 3} : l.2.1 = i.val → l.leaf = i
  via_index : Flags WSlot.index (c.slots beats).set
  via_leaf : Flags Label.leaf (c.labels beats).set

/-- Optional representation by a single integer tag. `ok` is an indicator
of valid tags; the positive tags leave zero reserved for a flag. -/
structure Badge (S : Set (WSlot K)) (fee : ℝ) where
  bound : K
  bound_pos : 0 < bound
  bound_int : IntK bound
  bound_price : Price fee bound
  tag : WSlot K → K
  read : K → WSlot K
  ok : K → K
  tag_lifts : LiftsOn tag S
  read_lifts : LiftsOn read {i | IntK i}
  ok_lifts : LiftsOn ok {i | IntK i}
  tag_int {s} : s ∈ S → IntK (tag s)
  tag_mem {s} : s ∈ S → tag s ∈ Set.Icc 1 bound
  read_tag {s} : s ∈ S → read (tag s) = s
  ok_tag {s} : s ∈ S → ok (tag s) = 1
  cases (i : K) : (ok i = 1 ∧ read i ∈ S ∧ tag (read i) = i) ∨ ok i = 0

/-! ## The triad constants -/

/-- A combination of the first two hard frequencies (prior to
multiplying by the carrier scale). -/
def combo (a b : K) : K := a + b * K.sqrt 2

structure Triad : Prop where
  lambda_sum : ∑ i, lambda i = 0
  slope_sum : ∑ i, slope i = 0
  variance : ∑ i, (slope i)^2 / lambda i = 1
  lambda_price (i) : ExactPrice 0 (lambda i)
  slope_price (i) : Price 0 (slope i)
  /-- Useful also for nonstandard indices. -/
  combo_exact {a b : K} :
    IntK a → IntK b → Price 0 a → Price 0 b → (a ≠ 0 ∨ b ≠ 0) →
    ExactPrice 0 (combo a b)
  color_flags : Flags color {j | IntK j}
  color_add_one {j} : IntK j → color (j + 1) = !(color j)

/-! ## Facts about slots -/

variable (r : ℝ)

structure SlotFacts (s : WSlot K) : Prop extends SlotBox c beats s where
  group_eq : s.group = (s.index : K)
  index_lt : s.index < nAct
  z_mem : s.z ∈ c.idSet
  price : Price (-(r * (3 * σG))) s
  taste_price : Price 0 s.taste
  mark_mem : s.mark r ∈ Set.Icc (2/5) (3/5)
  nonneg : 0 ≤ s.wavenumber r
  wave : Price (-(r * pitchRate s.index)) (s.wavenumber r)
  launch (p : ℝ) {u' Y} :
    Price p u' → Price p Y →
    Price (p - r * pitchRate s.index) (s.launchPhase r u' Y)
  tilt_price (p : ℝ) (i) {Y} : Price p Y →
    Price (p - (r * pitchRate s.index)/2) (s.tiltPhase r i Y)
  -- Before sharpness allow the small rate loss `2*τG`.
  alpha : ExactPrice (r/2) (c.alpha r s)
  rate : Price (-(r * (2 * τG))) (c.rate s.z s.dil)
  rate_low : Low 0 (c.rate s.z s.dil)
  rate_sharp {slack} : c.Sharp slack → Price 0 (c.rate s.z s.dil)
  tone (i) : Price (-(r * (2 * τG))) (c.tone s i)
  tone_low (i) : Low 0 (c.tone s i)
  hz_low (i) : Low (-r) (c.hz r s i)
  strength (k i) : Price (r * (stake k s.index + 1 - τG)) (c.strength r k s i)

structure LabelFacts (l : Label K) : Prop extends LabelBox c beats l where
  slotFacts : SlotFacts c beats r l.slot
  leaf_eq : l.2.1 = l.leaf.val
  price : Price (-(r / 1000)) l
  weight (k) : Price (r * (stake k l.slot.index + 1 - τG)) (c.labelWeight r k l)

/-- Consequences in the setting of a good catalyst. -/
structure Kit : Prop where
  good : c.Good r
  pos : 0 < r
  beats_size : Price (-(r * σG)) beats
  beats_int : IntK beats
  mask : MaskRules r
  mask_repr (x : K) :
    (∫ᶻ j, KC.wave (j * x) * maskHat r j ∂c.harmonics) = G.mask r x
  slot {s} : s ∈ (c.slots beats).set → SlotFacts c beats r s
  label {l} : l ∈ (c.labels beats).set → LabelFacts c beats r l
  sep {s t} :
    s ∈ (c.slots beats).set → t ∈ (c.slots beats).set → s ≠ t →
    mon (r * (200*σG)) ≤ |s.mark r - t.mark r|
  unique {s t x} :
    s ∈ (c.slots beats).set → t ∈ (c.slots beats).set →
    s.Near r x → t.Near r x → s = t
  protect_off {s t x} :
    s ∈ (c.slots beats).set → t ∈ (c.slots beats).set → s ≠ t →
    s.Near r x → protector r (x - t.mark r) = 0

  slots_mass : Price (-(r * (100*σG))) (c.slots beats).mass
  labels_mass : Price (-(r / 500)) (c.labels beats).mass
  badge : Nonempty (Badge (c.slots beats).set (-(r * (200*σG))))
  -- lifting
  mark : Lifts (fun s : WSlot K => s.mark r)
  z : LiftsOn WSlot.z (c.slots beats).set
  wave : LiftsOn (fun s => s.wavenumber r) (c.slots beats).set
  alpha : LiftsOn (c.alpha r) (c.slots beats).set
  tone : LiftsOn c.tone (c.slots beats).set
  strength (k) : LiftsOn (c.strength r k) (c.slots beats).set
  hz : LiftsOn (c.labelHz r) (c.labels beats).set
  phase : LiftsOn (fun (l,u,Y) => c.labelPhase r l u Y)
    ((c.labels beats).set ×ˢ Set.univ)
  weight (k) : LiftsOn (c.labelWeight r k) (c.labels beats).set

/-! ## Coefficient extraction by dilations -/

/--
Interpolate to extract a Laurent coefficient (weight -2). This form
lets the coefficients be given by values of an analytic function `g`
times a pole factor; `data j` need only agree at the sampled dilation j.
-/
def Extracts : Prop :=
  ∀ {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {p : ℝ} {z : K} {g : K → A} {data : K → A} (n : ℕ),
    Hol g (disc p 0) → High p z → z ≠ 0 →
    (∀ j ∈ c.dilations.set,
      (c.factor j * z)^(n+2) • data j = g (c.factor j * z)) →
    (∫ᶻ j, c.weight j • data j ∂c.dilations) = z⁻¹^2 • coeffZ g n

/-! ## Mirror matching between the colors

At launch we use the mirror axis of the grid to equate the quadratic
effects across two colors, while maintaining the gap between spectra.
All slots, not just those that will speak (i.e. be used for cubic control),
also have the triad shape.
-/

def recipeOf (l : Label K) : Recipe :=
  ((mon r * c.labelPhase r l 1 0,
    fun i => mon (r * (51/100)) * c.labelPhase r l 0 (Pi.single i 1)),
    l.slot.pol l.leaf)

def bill (k : ℕ) (l : Label K) : K := (c.labelWeight r k l).normSq

open Classical in
/-- Averaging recipe responses over the monochromatic labels of a chord
(and a copy), weighted by squared amplitude. -/
def toll {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (k : ℕ) (H : Recipe → A) (j copy : K) : A :=
  ∫ᶻ l, (if l.slot.chord = j ∧ l.slot.copyNum = copy then c.bill r k l else 0) •
      H (c.recipeOf r l) ∂(c.labels beats)

/-- The launch catalyst attains these. -/
structure Balance : Prop where
  recipe : LiftsOn (c.recipeOf r) (c.labels beats).set
  bill_lifts (k) : LiftsOn (c.bill r k) (c.labels beats).set
  mem : ∀ l ∈ (c.labels beats).set, c.recipeOf r l ∈ Boll
  phase (l u Y) : (c.recipeOf r l).phase r u Y = c.labelPhase r l u Y
  hz : ∀ l ∈ (c.labels beats).set, Price (-(r * (12/100)))
    (mon (-r) * (c.recipeOf r l).b - c.labelHz r l)
  bill_price (k) : ∀ l ∈ (c.labels beats).set,
    Price (2 * (r * (stake k l.slot.index + 1 - τG))) (c.bill r k l)

  switch {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
      (k : ℕ) {H : Recipe → A} {i j u v : K} :
    LiftsOn H Boll → (∀ x ∈ Boll, Hol H (disc 0 x)) →
    i ∈ (chords beats).set → j ∈ (chords beats).set →
    (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) →
    c.toll beats r k H i u = c.toll beats r k H j v
  turn {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
      {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
      (k : ℕ) {H : Recipe → A} :
    LiftsOn H Boll → ∀ j v : K,
    c.toll beats r k (H ∘ Recipe.turn) j v = c.toll beats r k H j v

/-! ## Contract -/

class Theory : Prop where
  triad [Zoom] : Triad
  mask [Zoom] {r : ℝ} : 0 < r → MaskRules r
  boxes [Zoom] (c : Catalyst K) (beats) : BoxRules c beats
  kit [Zoom] {c : Catalyst K} {beats} {r : ℝ} :
    c.Good r → 0 < r → Price (-(r * σG)) beats → IntK beats →
    Kit c beats r
  extract [Zoom] {c : Catalyst K} {r : ℝ} {slack} :
    c.Good r → c.Sharp slack → c.Extracts
  launch [Zoom] {r : ℝ} {slack : K} {sr : Hy ℝ} :
    10 ≤ r → Reads slack sr → High 1 slack →
    ∃ raw : Hy (Catalyst ℝ), ∃ c : Catalyst K,
      Ev (raw.GoodR (freqR r)) ∧
      (∀ n, Ev (raw.FineR n (freqR r) sr)) ∧
      c.Fits raw ∧ c.Good r ∧ c.Sharp slack ∧
      ∀ beats : K, Price (-(r * σG)) beats → IntK beats → Balance c beats r

end Catalyst

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
