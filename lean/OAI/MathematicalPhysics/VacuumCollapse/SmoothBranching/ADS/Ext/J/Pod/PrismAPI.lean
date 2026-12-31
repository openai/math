module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism

/-!
# Prism laws for the junction

The dressed, single-cell response of ADS jbelt (solves at prescribed
amplitudes), about a Penrose-scaled pilot. These are **linear**
operations on appropriate fields; they can therefore be composed
into the algebraic recursions for the nonlinear equations, along
with beat sums, exterior-data insertions, etc.

`PrismTheory` collects the results. Besides the main `cast`
(the hard case has a possible slot and hence an extra scalar input
and output), we handle the high script insertion normalization,
MID gauge fixing by a small collar correction, and trace readout.
We keep track of the dressing throughout. This includes stability
results crucial for both prescription budgets and feedback:
preservation of radial/angular bands, prices with small losses
in particular on the short pitch belt, and Lipschitz control on
varying the modulation.

Here the secular slots are selected at the *literal* beat by the
Book, and their profiles (`pin`) are also given in the literal
convention. `MapLaw` and `BandLaw` include spectral/aperture
preliminaries, including connections at the *effective* beat all
the way to the linear junction solver.

Operation laws in this API work on the whole row space: e.g.
`Tine` includes zero outside `Live`. This is important both for
additivity/integration and to ensure liftability. Costs are stated
as small fractions of corresponding tariffs. In two-pilot estimates,
price the first input and the difference; this gives flexibility
about the sign of the extra price.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd Matrix

set_option genSizeOf false
set_option genInjectivity false

namespace Prism

variable [Zoom] [Request] [Design] [Forecast]

section

variable {A : Type} [Prices A]

/-- Price only on the pitch belt. -/
def CorePrice (s : Stage) (p : ℝ) (f : K4 → A) : Prop :=
  ∀ X ∈ Soft.core s, Price p (f X)

end

/-- Cost for pilot background fields and differentiation, on the core. -/
abbrev stock (s : Stage) := s.ny (s.v 230.44)

/-- Cost for background fields, globally. -/
abbrev depot (s : Stage) := s.fy (s.v 100)

/-- Stationary price target. -/
structure Supply (s : Stage) {A : Type} [Prices A] (f : K4 → A) : Prop where
  price : Price (-depot s) f
  core_price : CorePrice s (-stock s) f

/-! ## Aperture and geography -/

/-- Some rules independent of pilot. -/
structure MapLaw (s : Stage) (b : Book) : Prop where
  core_gap {r} : r ≤ 10 * s.w → Soft.core s ⊆ Soft.gap s r
  core_lane {X} : |Soft.lane s X| ≤ 6 → X ∈ Soft.core s
  core_disc {X} : X ∈ Soft.core s → disc s.bandR X ⊆ Soft.core s
  gap_disc {r} : r ≤ 10 * s.w →
    ∀ {X}, X ∈ Soft.gap s r → disc s.bandR X ⊆ Soft.gap s r

  collar_cane : b.Cane s 0 0 (fun X => (collar s X : KC))
  collar_rev (X) : collar s (rev X) = collar s X
  collar_one {X} : |Soft.lane s X| ≤ 2 → collar s X = 1
  collar_support : Function.support (collar s) ⊆ Soft.core s
  collar_uniform : UniformZ (era s) (collar s)
  collar_price : Price 0 (collar s)

  cane_pen {w z f} (hw : w ≤ s.bandN) (hz : z ≤ s.bandN)
    (hf : Soft.Awake w z f) :
    b.Cane s 0 0 (penF s.α f) ∧ UniformZ (era s) (penF s.α f)

  lifts_soft : Lifts (SoftInk b)
  lifts_tone : Lifts (Function.uncurry (tone b))

  core_D {m i} (hl : Live s b m i) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) {p} (hp : CorePrice s p f) (j) :
    CorePrice s (p - stock s) (Cal.D j f)

  hard_support {m i} (hl : Live s b m i) (hm : ¬ SoftInk b m) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) {X} (hne : f X ≠ 0) :
    X ∈ Soft.core s ∧ 6 < |Soft.lane s X|

  live_flip {m i} : Live s b m i → Live s b m.flip (-i)
  soft_clear {m i} : Live s b m i → SoftInk b m → b.Clear m
  soft_freq {m i} : Live s b m i → SoftInk b m →
    freq s b m i = (s.sound (tone b m i), 0)
  tone_flip (m i) : tone b m.flip (-i) = -tone b m i
  slot_flip (m i) : slot s b m.flip (-i) =
    (slot s b m i).map fun p => ((-p.1.1, p.1.2), -p.2)
  tick_tone {m i} : Live s b m i → Soft.Tick s (tone b m i)
  around {m i h} : Tine s b m i h →
    ∀ X : K4, X 2 = 0 → Hol h (disc s.bandN X)

  to_sleeve {m i} (hl : Live s b m i) (hm : SoftInk b m)
    {r} (hr : 0.1 * s.w ≤ r) {f : MF}
    (hf : b.Cane s m (s.sound i) f)
    (supp : Function.support f ⊆ Soft.gap s r) :
    Soft.Sleeve s r (tone b m i) f
  of_sleeve {m i} (hl : Live s b m i) (hm : SoftInk b m)
    {r} (hr : 0.1 * s.w ≤ r) {f : MF}
    (hf : Soft.Sleeve s r (tone b m i) f)
    (fine : Soft.Filmy s f) (sym : SymF f) :
    Tine s b m i f

  hums {m i} (hl : Live s b m i) (hm : SoftInk b m)
    {x} (inside : x ∈ s.garth) (far : ¬Price (-s.pitchR) x) {f : MF}
    (hf : b.Cane s m (s.sound i) f) :
    Soft.Hums s x f
  edge {m i} (hl : Live s b m i) (hm : SoftInk b m)
    {x} (inside : x ∈ s.garth) (far : ¬Price (-s.pitchR) x) {f : K4 → KC}
    (hf : b.Cane s m (s.sound i) f) :
    UniformZ s.bandN (fun t => f (section4 x t)) ∧
    ∀ u k, IntK k →
      f (section4 x (u + 2 * K.pi * k)) =
        KC.wave ((Soft.lab s (tone b m i)).ell * k) * f (section4 x u)

/-! ## Price rules for pilot -/

/-- Through the whole venue, for matrix and scalar fields. -/
structure Store (s : Stage) (b : Book)
    {A R : Type} [Arcs A] [Prices A] [Zero A] [Reps A R] [SMul KC A]
    (f : K4 → A) : Prop extends Supply s f where
  cane : b.Cane s 0 0 f
  uniform : UniformZ (era s) f

variable {s : Stage} {b : Book}

/-- Pilot and shift comparison input. -/
def Close (π π' : Prism s b) (z : ℝ) : Prop :=
  Soft.ClosePilot π.G π'.G z ∧ Price z (π.rho - π'.rho) ∧ Price z (π.delta - π'.delta)

/-- Cache for comparing pilot fields. (Global difference price
already suffices locally.) -/
structure Stocks (π π' : Prism s b) (z : ℝ) : Prop where
  gc : Price z (π.pen.gc - π'.pen.gc)
  inv : Price z (fun X => (π.pen.gc X)⁻¹ - (π'.pen.gc X)⁻¹)
  mu : Price z (π.pen.mu - π'.pen.mu)
  mu_inv : Price z (fun X => (π.pen.mu X)⁻¹ - (π'.pen.mu X)⁻¹)
  lam : Price z (π.pen.lam - π'.pen.lam)

variable (π : Prism s b)

structure BaseLaw : Prop where
  valid_pen : π.pen.Valid
  gc : Store s b π.pen.gc
  inv : Store s b (fun X => (π.pen.gc X)⁻¹)
  mu : Store s b π.pen.mu
  mu_inv : Store s b (fun X => (π.pen.mu X)⁻¹)
  lam : Price 0 π.pen.lam
  stocks {π' : Prism s b} {z} : π'.Valid →
    Soft.ClosePilot π.G π'.G (z + overhead s) → Stocks π π' z

/-! ## Dressing -/

structure DampLaw : Prop where
  lifts_damp (L) : Lifts (Function.uncurry (π.damp L))
  lifts_tail (L) : Lifts (Function.uncurry (π.tail L))
  damp_flip (L m i) : π.damp L m.flip (-i) = -π.damp L m i
  tail_flip (L m i) : π.tail L m.flip (-i) = -π.tail L m i
  damp_hold {L : Lens} (hd : L.dry) (m i) :
    π.damp L m (still i) = π.damp L m i + (s.sound i - s.sound (still i))

  price_damp (L) {m i} : Live s b m i → Price (s.fy 0.5) (π.damp L m i)
  price_tail (L) {m i} : Live s b m i → Price (s.fy (s.v 234.699)) (π.tail L m i)
  lip_damp (L m i) {π' : Prism s b} {p} :
    π.Close π' p → Price p (π.damp L m i - π'.damp L m i)
  lip_tail (L) {m i} (hl : Live s b m i) {π' : Prism s b} (hv : π'.Valid) {p} :
    Price p (π.delta - π'.delta) → Price p (π.tail L m i - π'.tail L m i)

/-- Hard spectral input at the dressed label. -/
structure HardBand (L : Lens) (m : Ink b.Wave) (i : Beat) : Prop where
  audible : s.Audible (π.label L m i)
  gap : slot s b m i = none → s.Gap (π.label L m i) s.rawGap
  discount_gap : slot s b m i = none → i.1 = 0 → Strong s b m →
    s.Gap (π.label L m i) s.pairGap
  tuned {a j} : slot s b m i = some (a, j) →
    let l := π.label L m i
    let n := s.frame.slide (s.sound j + π.damp L m i) (b.letterNote s a)
    Voice.Valid l n.2 ∧ l.note n.2 = n ∧ s.Tuned n ∧
    π.dress L m i (π.pin m i) = (s.keys π.G).pin n
  hard {h} : b.Cane s m (s.sound i) h → s.hard (π.label L m i) (π.dress L m i h)

/-- Output rules for the literal slot. -/
structure PinLaw : Prop where
  lifts_pin : Lifts (fun z : Ink b.Wave × Beat × K4 => π.pin z.1 z.2.1 z.2.2)
  pin_ne {m i} : π.pin m i ≠ 0 ↔ slot s b m i ≠ none
  tine_pin {m i} : Live s b m i → Tine s b m i (π.pin m i)
  verge_pin {m i a j} (hl : Live s b m i) (hit : slot s b m i = some (a, j)) :
    ∀ {e : ℤˣ}, e ≠ b.side a.2 →
      Set.EqOn (π.pin m i) 0 (Soft.verge s (e : ℤ))
  price_pin (m i) : Price (-stock s) (π.pin m i)
  lip_pin (m i) {π' : Prism s b} {z} :
    π'.Valid → Soft.ClosePilot π.G π'.G (z + overhead s) →
    Price z (π.pin m i - π'.pin m i)
  pin_rev (m i) : π.pin m.flip (-i) = revF (π.pin m i)
  pin_conj (m i) : π.pin m.flip (-i) = bar (π.pin m i)

structure BandLaw : Prop where
  hard_band (L) {m i} : Live s b m i → ¬ SoftInk b m → HardBand π L m i
  soft_label (L) {m i} : Live s b m i → SoftInk b m →
    π.label L m i = Soft.lab s (L.change (tone b m i))
  pad_mid {m i h} : SoftInk b m → Tine s b m i h →
    Soft.Pad s.bandN (Soft.mid s π.G (tone b m i) h)
  hard_mid {m i h} : ¬ SoftInk b m → Tine s b m i h →
    Soft.mid s π.G (tone b m i) h = 0
  warp_in (L : Lens) {m i h} : Live s b m i → SoftInk b m → Tine s b m i h →
    let k := tone b m i
    Soft.WarpIn s (L.change k) (Soft.pins s k (Soft.mid s π.G k h))
  plume_in {L : Lens} {m i f a} :
    Live s b m i → SoftInk b m → Entry s b L m i f a → L.Brief b m →
    Soft.PlumeIn s (L.change (tone b m i)) (-π.dress L m i f)

/-! ## The operators -/

structure CastLaw (L : Lens) : Prop where
  exit (e) {m i f a} : Entry s b L m i f a →
    π.Exit L e m i f a (π.cast L e m i f a).1 (π.cast L e m i f a).2
  cast_zero (e m i) : π.cast L e m i 0 0 = 0
  cast_add (e) {m i f a g t} : Entry s b L m i f a → Entry s b L m i g t →
    π.cast L e m i (f + g) (a + t) = π.cast L e m i f a + π.cast L e m i g t
  cast_smul (e) (z : KC) {m i f a} : Entry s b L m i f a →
    π.cast L e m i (z • f) (z * a) = z • π.cast L e m i f a
  cast_rev (e) {m i f a} : Entry s b L m i f a →
    π.cast L e m.flip (-i) (revF f) a =
      (revF (π.cast L e m i f a).1, (π.cast L e m i f a).2)
  cast_conj (e) {m i f a} : Entry s b L m i f a →
    π.cast L e m.flip (-i) (bar f) (conj a) =
      (bar (π.cast L e m i f a).1, conj (π.cast L e m i f a).2)
  rows_cast (e) {A R : Type} [Reps A R] {U : Set A}
      {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF} {a : A → KC} :
    LiftsOn m U → LiftsOn i U → Soft.Rows f U → LiftsOn a U →
    (∀ x ∈ U, Entry s b L (m x) (i x) (f x) (a x)) →
    Soft.Rows (fun x => (π.cast L e (m x) (i x) (f x) (a x)).1) U ∧
      LiftsOn (fun x => (π.cast L e (m x) (i x) (f x) (a x)).2) U
  price_cast (e) {m i f a τ p} : Pays s b L m i τ → Entry s b L m i f a →
    Price p (f, a) →
    Price (p - τ / 10000) (π.cast L e m i f a)
  lip_cast (e) {π' : Prism s b} {m i f a g t τ p z} :
    π'.Valid → π.Close π' (z + overhead s) → Pays s b L m i τ →
    Entry s b L m i f a → Entry s b L m i g t →
    Price p (f, a) → Price (p + z) ((f, a) - (g, t)) →
    Price (p + z - τ / 10000) (π.cast L e m i f a - π'.cast L e m i g t)

structure MarkLaw : Prop where
  mark_spec {m i f} : Tine s b m i f →
    Soft.Pad s.bandN (π.mark m i f) ∧ Soft.keep s (tone b m i) (π.mark m i f) = π.mark m i f
  mark_zero (m i) : π.mark m i 0 = 0
  mark_add {m i f g} : Tine s b m i f → Tine s b m i g →
    π.mark m i (f + g) = π.mark m i f + π.mark m i g
  mark_smul (z : KC) {m i f} : Tine s b m i f →
    π.mark m i (z • f) = z • π.mark m i f
  mark_rev {m i f} : Tine s b m i f →
    π.mark m.flip (-i) (revF f) = Soft.revR (π.mark m i f)
  mark_conj {m i f} : Tine s b m i f →
    π.mark m.flip (-i) (bar f) = Soft.conjR (π.mark m i f)
  rows_mark {A R : Type} [Reps A R] {U : Set A}
      {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF} :
    LiftsOn m U → LiftsOn i U → Soft.Rows f U →
    (∀ x ∈ U, Tine s b (m x) (i x) (f x)) →
    Soft.Rows (fun x => π.mark (m x) (i x) (f x)) U
  price_mark {m i f p} : Tine s b m i f → CorePrice s p f →
    Price (p - discount s / 10000) (π.mark m i f)
  lip_mark {π' : Prism s b} {m i f g p z} :
    π'.Valid → Soft.ClosePilot π.G π'.G (z + overhead s) →
    Tine s b m i f → Tine s b m i g →
    CorePrice s p f → CorePrice s (p + z) (f - g) →
    Price (p + z - discount s / 10000) (π.mark m i f - π'.mark m i g)

structure BindLaw : Prop where
  bound (L) {m i f} : Tine s b m i f → Bound π L m i f (π.bind L m i f)
  bind_zero (L m i) : π.bind L m i 0 = 0
  bind_add (L) {m i f g} : Tine s b m i f → Tine s b m i g →
    π.bind L m i (f + g) = π.bind L m i f + π.bind L m i g
  bind_smul (L) (z : KC) {m i f} : Tine s b m i f →
    π.bind L m i (z • f) = z • π.bind L m i f
  bind_rev (L) {m i f} : Tine s b m i f →
    π.bind L m.flip (-i) (revF f) = revF (π.bind L m i f)
  bind_conj (L) {m i f} : Tine s b m i f →
    π.bind L m.flip (-i) (bar f) = bar (π.bind L m i f)
  rows_bind (L) {A R : Type} [Reps A R] {U : Set A}
      {m : A → Ink b.Wave} {i : A → Beat} {f : A → MF} :
    LiftsOn m U → LiftsOn i U → Soft.Rows f U →
    (∀ x ∈ U, Tine s b (m x) (i x) (f x)) →
    Soft.Rows (fun x => π.bind L (m x) (i x) (f x)) U
  price_bind (L) {m i f p} : Tine s b m i f → Price p f →
    Price (p - discount s / 10000) (π.bind L m i f)
  lip_bind (L) {π' : Prism s b} {m i f g p z} :
    π'.Valid → Soft.ClosePilot π.G π'.G (z + overhead s) →
    Tine s b m i f → Tine s b m i g →
    Price p f → Price (p + z) (f - g) →
    Price (p + z - discount s / 10000) (π.bind L m i f - π'.bind L m i g)

/-- Legal needle input; on other tones we can still insert zero. -/
structure Thread (s : Stage) (i : Beat) (u : Soft.Ribbon) : Prop
    extends Soft.HighNote s i u where
  tick : u ≠ 0 → Soft.Tick s i

structure NeedleLaw : Prop where
  stitch {i f} : Thread s i f → Stitch π i f (fun e => π.needle e i f)
  needle_zero (e i) : π.needle e i 0 = 0
  needle_add (e) {i f g} : Thread s i f → Thread s i g →
    π.needle e i (f + g) = π.needle e i f + π.needle e i g
  needle_smul (e) (z : KC) {i f} : Thread s i f →
    π.needle e i (z • f) = z • π.needle e i f
  needle_rev (e) {i f} : Thread s i f →
    π.needle e (-i) (Soft.revR f) = revF (π.needle e i f)
  needle_conj (e) {i f} : Thread s i f →
    π.needle e (-i) (Soft.conjR f) = bar (π.needle e i f)
  rows_needle (e) {A R : Type} [Reps A R] {U : Set A}
      {i : A → Beat} {f : A → Soft.Ribbon} :
    LiftsOn i U → Soft.Rows f U →
    (∀ x ∈ U, Thread s (i x) (f x)) →
    Soft.Rows (fun x => π.needle e (i x) (f x)) U
  price_needle (e) {i f p} : Thread s i f → Price p f →
    Price (p - overhead s / 10000) (π.needle e i f)
  lip_needle (e) {π' : Prism s b} {i f g p z} :
    π'.Valid → Soft.ClosePilot π.G π'.G (z + overhead s) →
    Thread s i f → Thread s i g →
    Price p f → Price (p + z) (f - g) →
    Price (p + z - overhead s / 10000) (π.needle e i f - π'.needle e i g)

/-! ## Envelope rule

On dry cells the effective label has forgotten the slow beat.
The slot choice also slides with the literal slow beat. Thus
solve-before or solve-after freezing at a fixed phase agree exactly,
if the MID readouts also transform (we require a radial condition
there, so that the linearized momentum readout is unaffected).
-/

/-- Demodulate away the slow beat. -/
abbrev demod (s : Stage) (i : Beat) :=
  s.frame.modulate (s.sound (still i) - s.sound i)

structure EnvelopeLaw : Prop where
  tine_demod {m i f} : Tine s b m i f → Tine s b m (still i) (demod s i f)
  entry_demod {L m i f a} : Entry s b L m i f a →
    Entry s b L m (still i) (demod s i f) a

  pin_demod {m i} : Live s b m i →
    π.pin m (still i) = demod s i (π.pin m i)

  cast_demod {L : Lens} : L.Valid s → L.dry →
    ∀ (e) {m i f a}, Entry s b L m i f a →
      π.cast L e m (still i) (demod s i f) a =
        (demod s i (π.cast L e m i f a).1, (π.cast L e m i f a).2)

  mark_demod {m i f} : Tine s b m i f →
    (SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ j, f X 2 j = 0) →
    π.mark m (still i) (demod s i f) = π.mark m i f

  bind_demod {L : Lens} (hd : L.dry) {m i f} : Tine s b m i f →
    (SoftInk b m → ∀ X : K4, X 2 = 0 → ∀ j, f X 2 j = 0) →
    π.bind L m (still i) (demod s i f) = demod s i (π.bind L m i f)

  thread_still {i f} : Thread s i f → Thread s (still i) f
  needle_demod (e i f) : π.needle e (still i) f = demod s i (π.needle e i f)

/-! ## Prism theory -/

structure Laws : Prop extends
    MapLaw s b,
    BaseLaw π,
    DampLaw π,
    PinLaw π,
    BandLaw π,
    BindLaw π,
    MarkLaw π,
    NeedleLaw π,
    EnvelopeLaw π where
  casting {L : Lens} : L.Valid s → CastLaw π L

end Prism

/-- The dressed prism solve toolkit. -/
class PrismTheory [Request] [Design] [Forecast] : Prop where
  mapLaw [Zoom] {s : Stage} {b : Book} : s.Valid → b.Valid s → Prism.MapLaw s b
  laws [Zoom] {s : Stage} {b : Book} {π : Prism s b} : π.Valid → π.Laws

theorem Prism.Valid.laws [Request] [Design] [Forecast] [PrismTheory]
    [Zoom] {s : Stage} {b : Book} {π : Prism s b} (h : π.Valid) :
    π.Laws :=
  PrismTheory.laws h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
