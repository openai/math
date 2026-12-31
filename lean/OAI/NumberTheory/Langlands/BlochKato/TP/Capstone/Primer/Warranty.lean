module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer.Mark
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.LocalFieldDegree

/-!
# Primer: rectangle pulses with calibrated pair ideals

Predicate for the capstone. In particular:

* A pair length law for gentle profiles with error term given by
  actual spectral energy and exactness at large widths
  (compare *Central zeros* TP, PC1, PC4).
* Guarded splitting with arithmetic color: no payment over rational places where
  the two supports fail to line up via a local Galois element and its winding.
* A finite-place plateau law and pin propagation at positive depth along gentle edges.
* These come with width thresholds/prices uniform in terms of
  time support, height and log of Lipschitz bounds at a fixed Lie level.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Langlands Langlands.FundamentalCurve

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [Wave K]

open scoped ENNReal

def width (D : Cadre K) (d : ℕ →₀ Pole K) (i : ℕ) : ℝ :=
  D.b i + Pole.width (d i)

/-- Volume with the axes in I reset to unit width. -/
def volume (D : Cadre K) (U : Coef) (d : ℕ →₀ Pole K) (I : Finset ℕ) : ℝ :=
  Real.log (Nat.card U) *
    ∏ᶠ i, (if i ∈ I then 1 else max (width D d i) 0) / D.b i

/-- Balanced spectral energy. -/
def wave (F : Profile K) : ℝ≥0∞ :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.spectralEnergy
    (fun ρ => ENNReal.ofReal (2 * Real.pi / (ρ.dim : ℝ)) • Wave.freq ρ)
    (fun z => F.signal z)

/-- Statement of the pair length formula, with width threshold.
The kernel has finite length since contained in the rectangle,
whose length formula is elsewhere in the Warranty. -/
def LengthSpec (D : Cadre K) (F : Profile K) (r : ℝ) : Prop :=
  wave F ≠ ⊤ ∧
  ∀ U i j d, i ≠ j →
    let n := (D.E.length (cut D U i j F d)).toReal
    let a := width D d i - F.mass
    let b := width D d j - F.moment
    let v := volume D U d {i, j}
    let χ := (a * b - (wave F).toReal) * v
    n ≤ max a 0 * max b 0 * v ∧
    (0 < a → 0 < b → χ ≤ n) ∧
    (r < width D d i → r < width D d j → n = χ)

/-- Arithmetic movements at a rational place, up to conjugacy. The Galois automorphism
at infinity is just identity or complex conjugation in local coordinates. -/
def Local (z : TimeGroup K) : Place ℚ → Prop
  | .finite v => ∃ (n : ℤ) (σ : AbsGal v.Comp),
      z.1.toAdd = n * Real.log v.q ∧
      (AbsGal.degree v.Comp σ).toAdd = (n : ZHat) ∧
      ∃ g : AbsGal ℚ, TimeGroup.gal K z = g * v.loc.galMap σ * g⁻¹
  | .infinite v => ∃ (σ : AbsGal v.Comp) (g : AbsGal ℚ),
      TimeGroup.gal K z = g * v.loc.galMap σ * g⁻¹

/-- Risk of contact requires a pair of active lags with local displacement,
even fixing a point upstairs. -/
def Risk (F G : Profile K) (u : PinPoint) : Prop :=
  ∃ a b, 0 < F a ∧ 0 < G b ∧ Local (a⁻¹*b) u.rational ∧
    TimeGroup.gal K (a⁻¹*b) • u = u ∧
    ∃ x : PlacePt K, x.pinPoint = u ∧ (a⁻¹*b) • x = x

def pin (i : ℕ) (X : Pin) : ℕ →₀ Pole K :=
  Finsupp.single i (Pole.pin K X)

/-- A single nonnegative guard pin on the y (j) axis for two profiles. -/
def Guard (D : Cadre K) (R : Rates K) (F G : Profile K) (E : LField) (Y : Pin) : Prop :=
  0 ≤ Y ∧
  (∀ u, 0 < Y u → ∃ v : PinPoint, v.place E = u.place E ∧ Risk F G v) ∧
  ∀ q A H L P, Bound q A H L F → Bound q A H L G → Bound q A H L P →
    let r := 3 * R.toll q A H L + Pin.width Y
    ∀ U i j d, i ≠ j → r < width D d i → r < width D d j →
      cut D U i j P (d - pin j Y) ≤
        cut D U i j (P+F : Profile K) d ⊔ cut D U i j (P+G : Profile K) d

/-- Uniform guard budget: budgeted duration linear in H; only at infinity
also affine in L. Eligibility by a direct separation test at level q (not
necessarily the level used to estimate width thresholds). -/
def Separation (D : Cadre K) (R : Rates K) (q : LieQuotient K) : Prop :=
  ∀ A, 1 ≤ A →
    0 ≤ R.pots q A ∧ 0 ≤ R.potsArch q A ∧
    (∀ E, (R.pots q A).Through E) ∧ R.pots q A ⊓ Pin.H = 0 ∧
    Pin.width (R.pots q A) + R.potsArch q A ≤ max 1 (R.price q) * A^6 ∧
      ∀ H L (F G : Profile K), 0 ≤ H → 1 ≤ L → F ⊓ G = 0 → Separated q A H L F G →
        ∀ E, ∃ Y ≤ (2 : ℝ) • (R.pail q A H L), Guard D R F G E Y

/-- An all-color plateau over any time window of length log q pays for duration x, y
pin tests at the same rational finite place. A slack factor 2 is used here. -/
def Plateau (D : Cadre K) (F : Profile K) (r : ℝ) : Prop :=
  ∀ (v : FinPlace ℚ) (b x y : ℝ), 0 ≤ x → 0 ≤ y →
    (∀ a, a.1.toAdd ∈ Set.Ico b (b + Real.log v.q) →
      max (2*x) (2*y * Real.exp (-a.1.toAdd)) ≤ Real.log v.q * F a) →
    ∀ U i j d, i ≠ j →
      r + 2*x + 2*y < width D d i → r + 2*x + 2*y < width D d j →
      cut D U i j F d ≤
        D.X U (d - pin i (x • Pin.base v)) ⊔ D.X U (d - pin j (y • Pin.base v))

/-- A pin propagation rule along a profiled edge, with a small parameter t∈(0, 1).
The factor on Y (the y-axis depth) can thus be made arbitrarily close to exp(−time),
at the expense of raising a minimum fee and the width threshold. -/
def Transfer (D : Cadre K) (F : Profile K) (r : ℝ) : Prop :=
  ∀ (L b : ℝ), 0 ≤ L → (∀ a, 0 < F a → a.1.toAdd ∈ Set.Icc b (b+L)) →
  ∀ (X Y : Pin) (t : ℝ), 0 ≤ X → 0 ≤ Y → 0 < t → t < 1 →
    (∀ a u, 0 < F a → 0 < Y u →
      max ((L + 3*(u.rational.period+1)) * F a / t^2)
        (Real.exp (-a.1.toAdd) * Y u / (1-t)^2) ≤ X (TimeGroup.gal K a • u)) →
    let s := r/t + Pin.width X + Pin.width Y/(1-t)
    ∀ U i j d, i ≠ j → s < width D d i → s < width D d j →
      D.X U (d - pin i X) ≤ cut D U i j F d ⊔ D.X U (d - pin j Y)

/-- Authentication predicate on the actual pulse system: besides exact rectangle laws,
geometry of lag-ideal intersections with size-price and arithmetic structure.
-/
structure Warranty (D : Cadre K) (R : Rates K) : Prop where
  one : {i | D.b i = 1}.Infinite
  vertical : D.Vertical
  stone (U d) : D.E.Stone (D.X U d)
  length (U d) : D.E.length (D.X U d) = ENNReal.ofReal (volume D U d ∅)
  meet (U d d') : D.X U d ⊓ D.X U d' = D.X U (d ⊓ d')
  crt (U d i) (x y : Pole K) : x ⊓ y = 0 → Pole.width x + Pole.width y ≤ width D d i →
    D.X U (d - Finsupp.single i x) ⊔ D.X U (d - Finsupp.single i y) = D.X U d
  separation : ∀ q, Separation D R q
  energy (F : Profile K) : Gentle F → R.energy F = (wave F).toReal
  priced (F r) : R.Rated F r →
    LengthSpec D F r ∧ Plateau D F r ∧ Transfer D F r
  compact (U i j) (F : Profile K) (d) : i ≠ j → D.E.Stone (cut D U i j F d)
  pull (U i j) (F : Profile K) (d) : i ≠ j → Gentle F →
    D.X U d ⊓ ideal D U i j F = cut D U i j F d
  overlap (U i j) (F G : Profile K) (d) : i ≠ j → Continuous F → Continuous G →
    cut D U i j F d ⊓ cut D U i j G d = cut D U i j (F ⊔ G : Profile K) d
  reads (U i j) (F : Profile K) (d) :
    i ≠ j → (D.rect U).J i j (Reads F) d = cut D U i j F d
  seam (e : Seam K) : 0 ≤ e → HasCompactSupport e →
    ∃ F : Profile K, (∀ a, F a = e a) ∧ Gentle F

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
