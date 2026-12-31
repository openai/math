module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Pal.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward.Wake.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDSlate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SolveAltar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveRig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Reading the leading quadratic part: setup

ADS `demit`. Given a wave observation (jet of the metric and of a row
of the infinitesimal action), we will want to read the leading time or
radial component of the mean boundary expression. We set up local
tests for this.

* A test observes the axial period at a point, and requires a quiet
  background, small mean variation, and displayed principal waves with
  accuracy to spare on the normalized jets.
* G test: time component. Primary gliders through the front part.
* E test: radial component. Connector waves (internal E),
  at the center cut.

We define the associated local bands, and what it means to correctly
read off the Money rows for suitable launches. For G waves we integrate
to deduce this, and the accuracy will be high enough compared with the
narrow Gaussian width; we account for a pedestal (holding constant
in the slow angle).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay ZoomCalc.ZMove

section

open ZoomCalc Spool Logic
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]

/-- Axial scan at point u from zero passive axial angle. -/
def scanZ (u : Spot) (z : K) : Spot :=
  (u.1, ![u.2.1 0, 2*K.pi*z, u.2.1 2], u.2.2)

/-- Read on cylinder. -/
def cyl (f : Gateway) (u : Spot) := Spool.eval f.c u.1 u.2.1 u.2.2

namespace Pal

variable (f : Gateway)

/-- G amplitude unit. -/
def lamp := mon f.c.p0 * f.c.primer

/-- E amplitude unit. -/
def wire := mon f.c.linkCash

/-- Short scale. -/
abbrev pen := mon f.c.ω

/-- G reading scale (includes small factor from amplitude variation
as well as Gaussian width). -/
abbrev cent := mon (0.50001 * f.c.ω)

/-- Standard leeway here for costs in Ann geometry and polarities. -/
abbrev nick := 0.0000001 * f.c.ω

/-- Leeway for prices of charges. -/
abbrev chit := 0.000000001 * f.c.ω

variable (g h : Spot → Jet)

/-- Observing on the indicated region. -/
structure Observed (S : Set Spot) (j : Fin 4) : Prop where
  variation : LiftsOn h S
  read : LiftsOn (fun u => boundary (g u) (h u) j) S

/-- Preliminary price tests along an axial scan. -/
structure Rest (u : Spot) (a : K) (b : Jet) : Prop where
  healthy (z) : Background (nick f) (g (scanZ u z)).1
  quiet : Background (nick f) b.1
  cost (z) : Price f.c.ω ((g (scanZ u z)).1 - Wake.nom f u.2.2)
  close : Price f.c.ω (b.1 - Wake.nom f u.2.2)
  slow : Price (-nick f) b.2
  mean : Price f.c.ω
    (((pen f : KC)/a^2) • ∫ᶻ z, h (scanZ u z) ∂unitZ)

/-- Principal part recognized as band j. -/
def Sees (u : Spot) (a : K) {ι : Type} (j : Band ι) (d : ℝ) : Prop :=
  ∃ b, Rest f g h u a b ∧ ∀ z,
    Price d (scale (pen f) a (g (scanZ u z) - b) - j.jet z) ∧
    Price d (scale (pen f) a (h (scanZ u z)) - j.deltaJet z)

/-! ## Displayed terms -/

/-- Plane principal term for shooting one label (GL or E primary).
`e` already includes amplitude and polarization, **after**
normalization, but not yet carrier phase. -/
def plane (u : Spot) (ℓ : f.register.Label) (charge : K) (e : KM) : Term :=
  let z := cyl f (scanZ u 0)
  let p := KC.phase (f.road.arg ℓ z) • e
  { k := (pen f : KC) • ED.mom f.road ℓ z.2.2
    freq := f.road.freq ℓ
    plus := p
    minus := p.map conj
    charge := charge }

/-- G wave display. -/
def gPlane (q : Glider.Book f) (u : Spot) (j : f.Glider)
    (charge : K) (pin : K → KC) : Term :=
  let p := (cyl f u).2.2
  plane f u (.primary j 1) charge
    ((pin (f.c.slowAngle p.1) / lamp f) • q.wave j p.2)

/-- E wave display. -/
def ePlane (u : Spot) (j : f.Inside)
    (charge : K) (trace : ED.EndData) : Term :=
  let ℓ : f.register.Label := .note (.inr j) 1
  let p := (cyl f u).2.2
  plane f u ℓ charge ((wire f : KC)⁻¹ •
    (ED.gauge f.c false p).write (ED.mom f.road ℓ p) (trace (p.1,p.2.2)))

/-- Test on the fore region. We ask particularly high accuracy; this
is with the *true columns*, not yet with the circular polarization
at the heart of a glint. -/
structure Gold
    (q : Glider.Book f) (charge : f.Glider → K) (pin : f.Glider → K → KC) :
    Prop extends Observed g h (cylinder f.fore) 0 where
  lifts : Lifts charge
  price : Price (-chit f) charge
  localBand (u : Spot) : depth u ∈ f.fore →
    ∃ s : Finset f.Glider, (∀ j, j ∈ s ↔ f.c.Halo (f.xSlot j.1) (depth u)) ∧
    Sees f g h u (lamp f)
      ⟨s, fun j => gPlane f q u j (charge j) (pin j)⟩ (0.3 * f.c.ω)

/-- Test at the center cut. -/
structure Red (charge : f.Inside → K) (trace : f.Inside → ED.EndData) :
    Prop extends Observed g h (slice f.center) 2 where
  lifts : Lifts charge
  price : Price (-chit f) charge
  localBand (u : Spot) : depth u = f.center →
    ∃ s : Finset f.Inside,
    (∀ j, j ∈ s ↔ (f.inside j).Outer f.c (f.c.slot u.2.1 u.2.2)) ∧
    Sees f g h u (wire f)
      ⟨s, fun j => ePlane f u j (charge j) (trace j)⟩ (0.09 * f.c.ω)

def sign (j : f.Inside) : K := if j.2 then -1 else 1

/-- Leading G target: address projected by charge pairing, with
pedestal. -/
def tintG (t charge : f.Glider → K) (x : WardRow f) (w : K) : K :=
  ∫ᶻ j, charge j * (t j + cent f * x.2 j w) ∂tabZ f.Glider

/-- Leading E target: signed difference of squares for equal charges. -/
def tintE (charge : f.Inside → K) (x : WardRow f) (w : K) : K :=
  ∫ᶻ j, charge j * sign f j * (1 + sign f j * x.1 j.1 w)^2 ∂tabZ f.Inside

def time : K → K := fun w =>
  pen f / (lamp f)^2 * (f.area f.foreshore f.headland
    (fun u => boundary (g u) (h u) 0) w).re

def radial : K → K := fun w =>
  pen f / (wire f)^2 * (f.mean
    (fun u => boundary (g u) (h u) 2) f.center w).re

/-- Success of leading quadratic reading for these launches: test
at any metric and variation displaying these bands. -/
structure Paints (q : Glider.Book f) (t : f.Glider → K) (x : WardRow f)
    (pin : f.Glider → K → KC) (trace : f.Inside → ED.EndData) : Prop where
  sharp : Price (f.c.linkCash - 0.001 * f.c.ω) trace
  time {g h charge} : Gold f g h q charge pin →
    Price (0.500011 * f.c.ω) (time f g h - tintG f t charge x)
  radial {g h charge} : Red f g h charge trace →
    Price (0.001 * f.c.ω) (radial f g h - tintE f charge x)

/-- Useful bounds for preparing observations. -/
structure Bright (q : Glider.Book f) : Prop where
  wave : Price (-nick f) q.wave
  pinK (u : Spot) (j : f.Glider) :
    depth u ∈ f.fore → f.c.Halo (f.xSlot j.1) (depth u) →
    Price (-nick f) ((pen f : KC) • ED.mom f.road (.primary j 1) (cyl f u).2.2)
  wireK (u : Spot) (j : f.Inside) :
    depth u = f.center → (f.inside j).Outer f.c (f.c.slot u.2.1 u.2.2) →
    Price (-nick f) ((pen f : KC) • ED.mom f.road (.note (.inr j) 1) (cyl f u).2.2)

end Pal
end

/-!
## Units

Prices of lamps and primary pins.
-/

section
namespace Pal

open ZoomCalc Spool
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

abbrev premium (f : Gateway) : ℝ :=
  f.c.twistFee + (-f.c.ω) - (-(f.c.ω * ADS.c 25) + 3 * f.c.dWidth)

abbrev candle (f : Gateway) := f.c.p0 + premium f

theorem lamp_exact (f : Gateway) : ExactPrice (candle f) (lamp f) := by
  unfold lamp Chance.primer candle premium Chance.brass Chance.dSlope
  zprice []

theorem lamp_ne (f : Gateway) : lamp f ≠ 0 := (lamp_exact f).low.ne_zero

variable {a : f.Glider → K → KC}

theorem flat_ratio (h : FlatPin f a) (j w) :
    ExactPrice 0 ((a j w).re / lamp f) := by
  have p := (h.flat j w).high (show 0 < _ by xpay f.c.y.pos [])
  simpa [lamp] using ExactPrice.one.add p

theorem flat_real (h : FlatPin f a) (j w) : ((a j w).re : KC) = a j w :=
  KC.ext (by simp) (by simp [h.real])

theorem flat_price (h : FlatPin f a) (j w) :
    Price 0 (a j w / lamp f) := by
  rw [← flat_real h j w, ← KC.ofK_div]
  exact (flat_ratio h j w).price.ofK

theorem flat_exact (h : FlatPin f a) (j w) : ExactPrice (candle f) (a j w).re := by
  simpa [lamp_ne] using (flat_ratio h j w).mul (lamp_exact f)

theorem flat_full (h : FlatPin f a) : Price (candle f) a := by
  intro j w
  rw [← flat_real h j w]
  exact (flat_exact h j w).price.ofK

end Pal
end

/-!
## Reading axial periods

From local comparisons with a calibrated band to an estimate on the mean slice.
-/

section
namespace Pal

open ZoomCalc Spool Logic
open scoped ComplexConjugate

variable [Zoom]

/-! ### Stability of a displayed band -/

section

variable {p d : ℝ}
variable {A : Type} [AddCommGroup A] [Module KC A] [Prices A] [PriceGroup A] [PriceSMul KC A]

private theorem scale_pair {x y : A} {a b : KC} {q}
    (h : PairPay d p a b) (k : PairPay d q x y) : PairPay d (p+q) (a • x) (b • y) := by
  refine ⟨h.left.smul k.left, h.right.smul k.right, ?_⟩
  rw [show a • x - b • y = (a-b) • x + b • (x-y) by rw [sub_smul, smul_sub]; abel]
  exact ((h.diff.smul k.left).mono (by linarith)).add ((h.right.smul k.diff).mono (by linarith))

end

/-- Matching a term; frequencies are exact. -/
structure Twin (d p : ℝ) (l r : Term) : Prop where
  plus : PairPay d p l.plus r.plus
  minus : PairPay d p l.minus r.minus
  k : PairPay d p l.k r.k
  charge : PairPay d p l.charge r.charge
  freq : l.freq = r.freq

namespace Twin

variable {d p : ℝ}

private theorem pulse_pair {k k' : Fin 4 → KC} {m m' : KM}
    (hl : PairPay d p k k') (hr : PairPay d p m m') (np : p ≤ 0)
    {I : KC} (hI : Price 0 I) :
    PairPay d (p+p) (pulse k I m) (pulse k' I m') := by
  have t (i) := scale_pair (show PairPay d p (k i) (k' i) from
    ⟨hl.left _, hl.right _, hl.diff i⟩) hr

  have t' : PairPay d (p+p) (wave k m) (wave k' m') :=
    ⟨fun i => (t i).left, fun i => (t i).right, fun i => (t i).diff⟩
  have s := scale_pair (PairPay.refl hI) t'
  rw [zero_add] at s
  have e : p+p ≤ p := by linarith
  have m := hr.mono e
  exact ⟨⟨m.left, s.left⟩, ⟨m.right, s.right⟩, ⟨m.diff, s.diff⟩⟩

theorem jets {l r} (h : Twin d p l r) (np : p ≤ 0) (z) :
    PairPay d (p+p+p) (l.jet z) (r.jet z) ∧
    PairPay d (p+p+p) (l.deltaJet z) (r.deltaJet z) := by
  unfold Term.jet Term.deltaJet
  rw [h.freq]
  have w (x : K) := PairPay.refl (d := d) (show Price 0 (waveZ x z) from Price.phase _)
  have a := pulse_pair h.k h.plus np Price.I
  have b := pulse_pair h.k h.minus np Price.I.neg
  have c := (PairPay.refl Price.I).mul h.charge
  constructor
  · exact ((scale_pair (w _) a).add (scale_pair (w _) b)).mono (by linarith)
  · exact ((scale_pair (w _) (scale_pair c a)).add
      (scale_pair (w _) (scale_pair c.neg b))).mono (by linarith)

end Twin

private theorem replace_left {d w : ℝ} (hd : 0 ≤ d) (hw : 0 ≤ w)
    {a b c : Jet} (h : Price d (a - b)) (k : PairPay d (-w) b c) :
    PairPay d (-w) a c :=
  ⟨by simpa using (h.mono (show -w ≤ d by linarith)).add k.left, k.right,
    (h.mono (by linarith)).sub_trans k.diff⟩

theorem conj_pair {d p : ℝ} {m n : KM} (h : PairPay d p m n) :
    PairPay d p (m.map conj) (n.map conj) :=
  PairPay.matrix fun i j =>
    ⟨(h.left i j).conj, (h.right i j).conj,
      by simpa using ((h.entry i j).diff).conj⟩

variable [Request] [Design] [Forecast] {f : Gateway}

abbrev bill (f : Gateway) := 0.000001 * f.c.ω
abbrev nickels (f : Gateway) := 3 * nick f

/-- Normalized slice reading at point u. -/
def localRead (f : Gateway) (g h : Spot → Jet) (j : Fin 4) (a : K) (u : Spot) : K :=
  pen f / a^2 * (∫ᶻ z, boundary (g (scanZ u z)) (h (scanZ u z)) j ∂unitZ).re

variable {g h : Spot → Jet} {j : Fin 4} {u : Spot} {a : K} {ι : Type}

theorem sees_read [FourierTheory]
    (obs : Observed g h (slice (depth u)) j)
    {p d : ℝ} (hd : 0 ≤ d) (hp : d ≤ p) (cap : d ≤ 0.9 * f.c.ω)
    (ha : a ≠ 0) {s : Band ι} (hs : Sees f g h u a s p)
    {r : KM} (ref : Background (nick f) r)
    (close : Price d (Wake.nom f u.2.2 - r))
    {κ : Type} {t : Band κ}
    (matchJet : ∀ z, PairPay d (-bill f) (s.jet z) (t.jet z) ∧
      PairPay d (-bill f) (s.deltaJet z) (t.deltaJet z))
    (ready : t.Ready r⁻¹) :
    Price (d - 80 * bill f)
      (localRead f g h j a u - (vol r * ∑ i ∈ t.keys, (t.term i).flux r⁻¹ j).re) := by
  obtain ⟨b,H,D⟩ := hs
  have hw : 0 ≤ bill f := by xpay f.c.y.pos []
  have le : nick f ≤ bill f := by xpay f.c.y.pos []
  have hω : d ≤ f.c.ω := by linarith
  have P (z) : Principal (bill f) d (pen f) a (g (scanZ u z)) b
      (h (scanZ u z)) (t.jet z) (t.deltaJet z) r := by
    refine ⟨(H.healthy z).mono le, H.quiet.mono le, ref.mono le,
      ((H.cost z).mono hω).sub_trans close, (H.close.mono hω).sub_trans close, ?_,
      replace_left hd hw ((D z).1.mono hp) (matchJet z).1,
      replace_left hd hw ((D z).2.mono hp) (matchJet z).2⟩
    exact ((show Price f.c.ω (pen f) by zprice []).ofK.smul H.slow).mono (cap.trans (by xpay f.c.y.pos []))
  have L : Lifts (scanZ u) := by unfold scanZ; zmove
  have k := (band_price hw hd (by simpa using ha) P ready
    (H.slow.mono (neg_le_neg le)) (H.mean.mono hω) j
    (obs.variation.comp L (fun _ _ => rfl)) (obs.read.comp L (fun _ _ => rfl))).re
  rw [← KC.ofK_pow, ← KC.ofK_div] at k
  simpa [localRead, -KC.ofK_div] using k

theorem jet_twin {d} {s : Finset ι} {l r : ι → Term}
    (h : ∀ i ∈ s, Twin d (-nickels f) (l i) (r i)) (z) :
    PairPay d (-bill f) (Band.jet ⟨s,l⟩ z) (Band.jet ⟨s,r⟩ z) ∧
    PairPay d (-bill f) (Band.deltaJet ⟨s,l⟩ z) (Band.deltaJet ⟨s,r⟩ z) :=
  ⟨PairPay.sum fun i hi => ((h i hi).jets (by xpay f.c.y.pos []) z).1.mono
      (by xpay f.c.y.pos []),
   PairPay.sum fun i hi => ((h i hi).jets (by xpay f.c.y.pos []) z).2.mono
      (by xpay f.c.y.pos [])⟩

theorem sees_quiet [FourierTheory]
    (obs : Observed g h (slice (depth u)) j)
    {p : ℝ} (hp : 0 ≤ p) (cap : p ≤ 0.9 * f.c.ω)
    (ha : a ≠ 0) {s : Band ι} (hs : Sees f g h u a s p)
    (ref : Background (nick f) (Wake.nom f u.2.2))
    (zero : ∀ i ∈ s.keys, (s.term i).plus = 0 ∧ (s.term i).minus = 0) :
    Price (p - 80 * bill f) (localRead f g h j a u) := by
  let t : Band ι := ⟨∅, s.term⟩
  have P := sees_read obs hp le_rfl cap ha hs ref (by rw [sub_self]; exact Price.zero)
    (t := t)
  have a (i) (hi : i ∈ s.keys) : (s.term i).p = 0 ∧ (s.term i).n = 0 := by
    unfold Term.p Term.n pulse
    have : wave (s.term i).k (0 : KM) = 0 := funext fun _ => smul_zero _
    simp [zero i hi, this]
  simp only [t, Finset.sum_empty, mul_zero, KC.zero_re, sub_zero] at P
  refine P (fun z => ?_) (by constructor <;> simp)
  simp only [Band.jet, Band.deltaJet, Finset.sum_empty]
  constructor
  · rw [Finset.sum_eq_zero fun i hi => by simp [Term.jet, a i hi]]
    exact .zero
  · rw [Finset.sum_eq_zero fun i hi => by simp [Term.deltaJet, a i hi]]
    exact .zero

/-! ### Mean on the slice -/

variable {x : K}

abbrev Face := K × ((K × K) × K)

def pack (p : Face × K) : Cube :=
  ((p.1.1, p.1.2.1), p.2, p.1.2.2)

omit [Request] [Design] [Forecast] in
theorem reindex_pack : Cart.Reindex pack := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Sum.elim (Sum.elim (fun i => .inl (.inl i)) (fun i => .inl (.inr (.inl i))))
      (Sum.elim .inr (fun i => .inl (.inr (.inr i))))
  · exact Sum.elim (Sum.elim (fun i => .inl (.inl i))
      (Sum.elim (fun i => .inl (.inr i)) (fun i => .inr (.inr i)))) (fun i => .inr (.inl i))
  · rintro ((_|_)|(_|_)) <;> rfl
  · rintro ((_|(_|_))|_) <;> rfl
  · rintro p ((_|_)|(_|_)) <;> rfl

def faceRead (f : Gateway) (g h : Spot → Jet) (j : Fin 4) (a x w : K) : K :=
  pen f / a^2 * (f.mean (fun u => boundary (g u) (h u) j) x w).re

omit [Request] [Design] [Forecast] in
theorem Observed.mono {S S' : Set Spot} (o : Observed g h S j) (e : S' ⊆ S) :
    Observed g h S' j := ⟨o.variation.mono e, o.read.mono e⟩

variable [GenericTheory] [IntegrationTheory]

theorem face_lifts {S} (o : Observed g h (cylinder S) j) (f : Gateway) (a w) :
    LiftsOn (faceRead f g h j a · w) S :=
  LiftsOn.mul (.const _) (f.lift_window o.read w).re

theorem face_price {t : K → K} (lt : Lifts t)
    (o : Observed g h (slice x) j) {w p}
    (hyp : ∀ c, Price p (localRead f g h j a (f.scan x w c) - t c.1.1)) :
    Price p (faceRead f g h j a x w - ∫ᶻ y, t y ∂unitZ) := by
  let b := (fun u => boundary (g u) (h u) j) ∘ f.scan x w
  have lb : Lifts b := f.lift_read o.read w
  have l : Lifts (b ∘ pack) :=
    lb.comp (by unfold pack; zmove) (fun _ _ => trivial)
  have a : f.mean (fun u => boundary (g u) (h u) j) x w =
      ∫ᶻ c, (∫ᶻ z, b (pack (c,z)) ∂unitZ) ∂unitZ :=
    (unitZ_reindex reindex_pack (lb.mono (Set.subset_univ _))).symm.trans
      (unitZ_prod (l.mono (Set.subset_univ _)))
  have lt' : LiftsOn (fun c : Face => t c.1) unitZ.set :=
    lt.comp LiftsOn.id.fst (fun _ _ => trivial)
  have e := unitZ_prod lt'
  simp only [unitZ_const] at e
  rw [faceRead, a, re_integralZ, ← integralZ_const_mul, ← e, ← integralZ_sub, ← zero_add p]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    ((LiftsOn.mul (.const _)
      (LiftsOn.integralZ_finite (f := fun c z => b (pack (c,z)))
        (l.mono (Set.subset_univ _))).re).sub lt') ?_
  exact fun c _ => hyp (pack (c,0))

omit [GenericTheory] [IntegrationTheory] in
theorem time_eq (w) : time f g h w =
    ∫ᶻ z, faceRead f g h 0 (lamp f) z w ∂(boxZ f.foreshore f.headland) := by
  rw [time, Gateway.area, re_integralZ, ← integralZ_const_mul]
  rfl

end Pal
end

/-!
## Weight of a real carrier

Both readings use TT polarization weights in real nominals.
-/

section
namespace Pal

open ZoomCalc Spool Logic
open scoped Matrix ComplexConjugate

variable [Zoom]

open ZoomCalc.KC (cmat cvec)
open T.Glide

abbrev RealM := Matrix (Fin 4) (Fin 4) K

abbrev TT (r : RealM) (k : K4) (e : KM) :=
  Lightlike (cmat r⁻¹) (cvec k) e

def norm (r : RealM) (e : KM) :=
  (EE.pair (e.map conj) (EE.raise (cmat r⁻¹) e)).re

def weight (r : RealM) (k : K4) (e : KM) (i : Fin 4) :=
  K.sqrt (-r.det) * 2 * norm r e * (r⁻¹ *ᵥ k) i

variable {r : RealM} {k : K4} {e : KM}

theorem TT.bar (h : TT r k e) : TT r k (e.map conj) := by
  refine ⟨h.symm.map _, ?_, ?_⟩
  · simpa [EE.pair] using congrArg conj h.trace
  · ext i : 1
    simpa [Matrix.mulVec, dotProduct] using congrArg conj (congrFun h.transverse i)

theorem TT.scale (h : TT r k e) (c : K) : TT r (c • k) e :=
  ⟨h.symm, h.trace, by
    rw [KC.cvec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, h.transverse, smul_zero]⟩

theorem TT.plus (h : TT r k e) (z : KC) : Lightlike (cmat r)⁻¹ (cvec k) (z • e) :=
  KC.cmat_inv r ▸ h.smul _

theorem TT.minus (h : TT r k e) (z : KC) :
    Lightlike (cmat r)⁻¹ (cvec k) ((z • e).map conj) :=
  KC.cmat_inv r ▸ (show TT r k (z • e) from h.smul z).bar

variable {p : ℝ}

theorem vol_root (h : Background p (cmat r)) : vol (cmat r) = K.sqrt (-r.det) := by
  have h := h.negative
  rw [← KC.c_det, KC.ofK_re] at h
  rw [vol, ← KC.c_det, ← KC.ofK_neg, KC.sqrt_ofK (neg_pos.mpr h)]

theorem flux_weight (h : Background p (cmat r)) (t : Term) {s : K} {z : KC}
    (hc : t.charge = s) (hk : t.k = cvec k)
    (hp : t.plus = z • e) (hm : t.minus = t.plus.map conj) (i) :
    (vol (cmat r) * t.flux (cmat r)⁻¹ i).re = s * weight r k e i * z.normSq := by
  have em : t.minus = conj z • e.map conj := by
    rw [hm,hp]; ext i j : 1; simp
  rw [Term.flux, vol_root h, hc, em, hp, hk, ← KC.cmat_inv,
    ← KC.cvec_mulVec, KC.cvec_apply, EE.raise_smul, EE.pair_smul, EE.smul_pair,
    ← mul_assoc z, KC.mul_conj]
  simp only [weight, norm, KC.mul_re, KC.mul_im, KC.ofK_re, KC.ofK_im,
    KC.ofNat_re, KC.ofNat_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  ring

/-- Positive, cheap to divide or multiply. -/
structure Lush (p : ℝ) (x : K) : Prop where
  pos : 0 < x
  low : Low p x
  price : Price (-p) x

namespace Lush
variable {x y : K} {d : ℝ}

theorem mono (h : Lush p x) (e : p ≤ d) : Lush d x :=
  ⟨h.pos, h.low.mono e, h.price.mono (neg_le_neg e)⟩

theorem mul (h : Lush p x) (k : Lush d y) : Lush (p+d) (x*y) :=
  ⟨mul_pos h.pos k.pos, h.low.mul k.low, (h.price.mul k.price).mono (by linarith)⟩

theorem of_pos (h : Pos p x) : Lush p x :=
  ⟨h.pos, by simpa using h.inv.inv (inv_ne_zero h.pos.ne'), h.val⟩

theorem of_exact (h : ExactPrice 0 x) (hx : 0 < x) : Lush 0 x :=
  ⟨hx, h.low, by simpa using h.price⟩

theorem two : Lush 0 (2 : K) := of_exact (by zprice []) (by norm_num)

theorem root (h : Background p (cmat r)) (hp : 0 ≤ p) :
    Lush (2*p) (K.sqrt (-r.det)) := by
  have n := h.negative
  have b := h.lower
  rw [← KC.c_det, KC.ofK_re] at n b
  have v : Price (-(2*p)) (vol (cmat r)) := h.price_root hp
  rw [vol_root h] at v
  exact ⟨K.sqrt_pos.mpr (neg_pos.mpr n), (b.neg.sqrt (by simpa using n.le)).mono (by linarith),
    by simpa using v.re⟩

end Lush

theorem det_neg (h : Background p (cmat r)) : r.det < 0 := by
  simpa only [← KC.c_det, KC.ofK_re] using h.negative

variable {A R : Type} [Reps A R] {S : Set A} {m : A → RealM}

theorem lifts_det_inv (hr : LiftsOn m S) (neg : ∀ x ∈ S, (m x).det < 0) :
    LiftsOn (fun x => (m x).det) S ∧ LiftsOn (fun x => (m x)⁻¹) S := by
  obtain ⟨M,h⟩ := hr
  exact ⟨⟨fun x => (M x).det, fun _ hx _ a => (h hx a).det⟩,
    ⟨fun x => (M x)⁻¹, fun x hx _ a => (h hx a).inv_mat (neg x hx).ne⟩⟩

theorem lifts_weight {k : A → K4} {e : A → KM}
    (hr : LiftsOn m S) (hk : LiftsOn k S) (he : LiftsOn e S)
    (neg : ∀ x ∈ S, (m x).det < 0) (i) :
    LiftsOn (fun x => weight (m x) (k x) (e x) i) S := by
  unfold weight norm EE.pair EE.raise KC.cmat
  have ⟨ld, li⟩ := lifts_det_inv hr neg
  have lc : LiftsOn (fun x => (m x)⁻¹.map KC.ofK) S :=
    .matrix fun i j => (li.entry i j).ofK
  simp only [Matrix.map_apply, Matrix.mulVec, dotProduct]
  zmove [lc, ld, li, he, hk]

end Pal
end

/-!
## Reference geometry for both readings

Nominal metric and scan conventions.
-/

section
namespace Pal

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}

omit [Request] [Design] [Forecast] in
/-- Pocket point. -/
def here (x y : K) : K4 := ![0, 0, x, y]

def mat (f : Gateway) (x y : K) : RealM := f.c.b.gPocket (here x y)

theorem rock {z : Place} (h : z.2.1 ∈ f.fore) : z ∈ f.c.rock :=
  (f.fore_price h).mono (by xpay f.c.y.pos [])

theorem gp_eq (v : f.Usable) {z : Place} (h : z.2.1 ∈ f.fore) :
    f.c.gp z = mat f z.2.1 z.2.2 :=
  v.rig.rock.pocket (rock h) rfl

theorem nom_eq (v : f.Usable) {u : K4} (h : u 2 ∈ f.fore) :
    Wake.nom f u = KC.cmat (mat f (u 2) (u 3)) := by
  rw [← gp_eq v (z := (0,u 2,u 3)) h, v.rig.rock.pocket (rock h) (u := u) rfl]
  rfl

theorem mat_good (v : f.Usable) {x} (h : x ∈ f.fore) (y) :
    Background (Wake.mist f) (KC.cmat (mat f x y)) := by
  apply Wake.nom_healthy_of_neg v.valid (p := here x y) (f.fore_anc h)
  change (KC.cmat (mat f x y)).det.re < _
  rw [← KC.c_det, KC.ofK_re, ← gp_eq v (z := (0,x,y)) h]
  exact v.rig.rock.det (rock h)

theorem det_mat (v : f.Usable) {x} (h : x ∈ f.fore) (y) :
    (mat f x y).det < 0 := det_neg (mat_good v h y)

theorem mat_sound (v : f.Usable) {x} (h : x ∈ f.fore) (y) :
    Background (nick f) (KC.cmat (mat f x y)) :=
  (mat_good v h y).mono (by xpay f.c.y.pos [])

theorem nom_sound (v : f.Usable) {u : K4} (h : u 2 ∈ f.fore) :
    Background (nick f) (Wake.nom f u) :=
  nom_eq v h ▸ mat_sound v h _

theorem lifts_mat {A R : Type} [Reps A R] (v : f.Usable)
    {U : Set A} {x y : A → K} (hx : LiftsOn x U) (hy : LiftsOn y U)
    (h : ∀ t ∈ U, x t ∈ f.fore) :
    LiftsOn (fun t => mat f (x t) (y t)) U := by
  have l : LiftsOn (fun t => ((0,x t,y t) : Place)) U := by zmove [hx, hy]
  exact (v.rig.rock.gp.lifts.comp l (fun t ht => rock (h t ht))).congr
    fun t ht => gp_eq v (z := (0,x t,y t)) (h t ht)

theorem scan_slow (f : Gateway) (x w c) :
    f.c.slowAngle (cyl f (f.scan x w c)).2.2.1 = w := by
  simp [Gateway.scan, Chance.slowAngle, cyl, Spool.eval, Chance.place, Ann.pocket, Gateway.tilt]
  ring

end Pal
end

/-!
## Positive floor from a subinterval

Used for both launch calibrations.
-/

namespace Pal

open ZoomCalc Spool Logic T.Glide
open scoped Matrix ComplexConjugate

open Set
variable [Zoom] [IntegrationTheory] [GenericTheory]

variable {a b : K} {f g : K → K}

theorem box_mono (h : a ≤ b) (hf : LiftsOn f (Icc a b)) (hg : LiftsOn g (Icc a b))
    (e : ∀ x ∈ Icc a b, f x ≤ g x) :
    integralZ (boxZ a b) f ≤ integralZ (boxZ a b) g := by
  rw [← uIcc_of_le h, ← boxZ_set_k] at hf hg e
  exact integralZ_mono_finite (by rw [boxZ_mass_k]; exact sub_nonneg.mpr h) hf hg e

theorem box_floor {t} (h : a ≤ b) (l : Lifts f) (ht : ∀ x ∈ Icc a b, t ≤ f x) :
    (b-a) * t ≤ integralZ (boxZ a b) f := by
  simpa only [integralZ_const, boxZ_mass_k, smul_eq_mul] using
    box_mono h (.const _) (l.mono (subset_univ _)) ht

omit [IntegrationTheory] [GenericTheory] in
theorem unit_box : (unitZ : MeasureZ K) = boxZ 0 1 := rfl

theorem unit_floor {t} (l : Lifts f) (ht : ∀ x, t ≤ f x) : t ≤ integralZ unitZ f := by
  simpa [unit_box] using box_floor zero_le_one l (fun x _ => ht x)

theorem low_box {x y} (hx : a ≤ x) (hy : y ≤ b) (xy : x < y)
    (l : Lifts f) (nonneg : ∀ z, 0 ≤ f z) {q p : ℝ}
    (len : Low q (y - x)) (floor : ∀ z ∈ Icc x y, mon p ≤ f z) :
    0 < integralZ (boxZ a b) f ∧ Low (q+p) (integralZ (boxZ a b) f) := by
  have suf : (y - x) * mon p ≤ integralZ (boxZ a b) f := by
    rw [← boxZ_add_k (b := x) (l.mono (subset_univ _)),
      ← boxZ_add_k (a := x) (b := y) (l.mono (subset_univ _))]
    have n {a b} (h : a ≤ b) : 0 ≤ integralZ (boxZ a b) f := by
      simpa using box_floor h l (fun z _ => nonneg z)
    exact le_add_of_nonneg_of_le (n hx)
      (le_add_of_le_of_nonneg (box_floor xy.le l floor) (n hy))
  have pos := mul_pos (sub_pos.mpr xy) (mon_pos p)
  exact ⟨pos.trans_le suf,
    (len.mul (ExactPrice.mon p).low).of_abs_le
      (by rw [abs_of_pos pos]; exact suf.trans (le_abs_self _))⟩

omit [GenericTheory] in
theorem int_restrict (l : Lifts f) (h : a ≤ b)
    (s : ∀ x, f x ≠ 0 → x ∈ Icc a b) :
    integralZ volumeZ f = integralZ (boxZ a b) f := by
  apply volumeZ_eq_boxZ l (fun _ => h)
  rw [boxZ_set_k, uIcc_of_le h]
  exact s

omit [IntegrationTheory] [GenericTheory] in
theorem Lush.floor {p q : ℝ} (h : Lush p a) (e : p < q) : mon q ≤ a := by
  simpa only [abs_of_pos h.pos, abs_of_pos (mon_pos q)] using
    ((Price.mon q |>.high e).abs_lt h.low).le

end Pal

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Ward
