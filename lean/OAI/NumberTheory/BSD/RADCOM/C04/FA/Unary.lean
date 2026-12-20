module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Labels
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Rates
public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.ST.Frob

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped ENNReal

/-- Numerical intersection after reduction, over a sector.
Intended use at a good p; real parameter = duration (>0). -/
abbrev Delta (L : Type*) :=
  (p : Nat.Primes) → (F : NF) → Sector F (some p) → ℝ → L → L → ℝ

structure Arena (L : Type*) where
  w : ℝ
  ρ : ℝ
  base : L
  digit : Nat.Primes → ℝ → L
  cost : L → ℝ≥0∞
  δ : Delta L

/-- One color for a packet field. -/
abbrev Color (E : Curve) (k : ℕ) := Gal((E.packetField k)/ℚ)

/-- Labels at level k (membership). -/
abbrev fieldLabels (E : Curve) (k : ℕ) := E.rational (E.packetField k)

/-- Labels of the dyadic grid. -/
abbrev grid (E : Curve) (k : ℕ) := E.grid (2^k)

structure Root (E : Curve) (L : Type*) where
  bare : Box → L
  bareC : (k : ℕ) → Color E k → Box → L

structure Shoot (E : Curve) (L : Type*) where
  cone : E.Point KB → ℝ → Box → L
  coneC : (k : ℕ) → Color E k → E.Point KB → ℝ → Box → L

/-- Width thresholds and cost caps.
The numerical `cap` needn't be positive (it's not used in the final bounds,
only ensures a certain cost stays finite).
`Unary`, `Grid` mean the corresponding cost estimates will apply at the given
parameters, still subject to validity requirements. -/
structure Tariff (E : Curve) where
  C : ℝ
  cap (k : ℕ) (B : Box) (a : ℝ) (P : E.Point KB) (β w : ℝ) : ℝ
  Unary (k : ℕ) (B : Box) (a : ℝ) (P : E.Point KB) (d β w : ℝ) : Prop
  Grid (k : ℕ) (B : Box) (a β w : ℝ) : Prop

variable {E : Curve} {L : Type*}

structure Tariff.Valid (T : Tariff E) : Prop where
  nonneg : 0 ≤ T.C
  unary (k B a P d) : ∀ᶠ β in atTop, ∀ᶠ w in atTop, T.Unary k B a P d β w
  grid (k B a) : ∀ᶠ β in atTop, ∀ᶠ w in atTop, T.Grid k B a β w

namespace Arena

variable (R : Arena L)

/-- Scale per color. -/
def portion (E : Curve) (k : ℕ) := R.ρ / Fintype.card (Color E k)

/-- A cost bound explicitly implies finiteness. -/
def AtMost (x : L) (u : ℝ) : Prop :=
  R.cost x ≠ ⊤ ∧ (R.cost x).toReal ≤ u

variable [RankLat L]

/-- Length measured over the base. -/
def r (x : L) : ℝ := len x - len R.base

/-- Paired defect: submodularity makes this at least the cost of the meet. -/
def flaw (x y : L) : ℝ :=
  (R.cost x).toReal + (R.cost y).toReal - (R.cost (x ⊔ y)).toReal

variable {p : Nat.Primes} {F : NF}

/-- Family of local inclusions at a sector: support on band I with thickness
`max (t-z/m) 0` into cut y, through duration z (for every z > 0).
Usually `t` is the *target* thickness. `m` positive.

Convenient format for `Pairing.TransfersLocal.include_levels`. -/
def Flows (s : Sector F (some p)) (f : Box → L) (I : Band) (t m : ℝ) (y : L) : Prop :=
  ∀ z > 0,
    let x := f (I.box (t - z/m))
    R.δ p F s z y x = z * len x

/-- Locally disjoint over the base, through all durations. -/
def Apart (s : Sector F (some p)) (x y : L) : Prop :=
  ∀ z > 0, R.δ p F s z x y = z * len R.base

/-- Local independence: each entry apart from join of others. -/
def Free (s : Sector F (some p)) {ι : Type*} (x : ι → L) : Prop :=
  ∀ i, R.Apart s (x i) (R.base ⊔ ⨆ j, ⨆ (_ : j ≠ i), x j)

end Arena

/-- Labels separated on reduction over p (require this at all places,
even when testing on one particular sector). -/
def Separate (E : Curve) (p : Nat.Primes) (P Q : E.Point KB) : Prop :=
  P ≠ Q ∧ ∀ v : Abs (some p), E.contact v (P - Q) = 0

/-- Duration multiplier for crossing, between the two bands. -/
def factor (p : Nat.Primes) (I J : Band) : ℝ :=
  logPrime p * min I.nuLo J.nuLo

/-- In dual convention, translating by n log p relabels by Frob^(-n). -/
def Recolor {p : Nat.Primes} {F : NF} (s : Sector F (some p)) (n : ℤ)
    (P Q : E.Point KB) : Prop :=
  ∀ v : Abs (some p), v.restr F = s → E.gal (v.frob ^ (-n)) P = Q

variable [RankLat L]

/-- Rules per sector for the box cuts and single-column profiles
(`a` is the column span). Boxes used here are active, so usable. -/
structure UnaryLocal (R : Arena L) (a : ℝ) (U : Root E L) (S : Shoot E L)
    {p : Nat.Primes} {F : NF} (s : Sector F (some p)) : Prop where
  period {ι : Type} [Fintype ι] {f : ι → Box} {h : ℝ} :
    0 ≤ h → h * logPrime p ≤ R.w → Box.Period p h f →
    R.Free s (U.bare ∘ f)
  free {ι : Type} [Fintype ι] {P : ι → E.Point KB} {B : ι → Box} {I : Band} {β : ℝ} :
    (∀ i, P i ∈ E.labels) → Pairwise (fun i j => Separate E p (P i) (P j)) →
    (∀ i, (B i).band = I) → (∀ i, (B i).h * logPrime p ≤ R.w) →
    0 < β → ∑ i, (B i).h / β ≤ a →
    R.Free s (fun i => S.cone (P i) β (B i))
  flows_digit (I : Band) {r : ℝ} : 0 < r → r < R.w →
    R.Flows s U.bare I (r / logPrime p) (logPrime p * I.nuLo) (R.digit p r)
  flows_bare {I : Band} {B : Box} {n : ℤ} :
    n ≠ 0 → I.translate (n * logPrime p) = B.band →
    B.h * logPrime p ≤ R.w →
    R.Flows s U.bare I B.h (factor p I B.band) (U.bare B)
  flows_cross {I : Band} {B : Box} {n : ℤ} {P Q β} :
    n ≠ 0 → I.translate (n * logPrime p) = B.band →
    B.h * logPrime p ≤ R.w →
    P ∈ E.dyadic → Q ∈ E.dyadic → Recolor s n P Q → 0 < β →
    R.Flows s (S.cone P β) I B.h (factor p I B.band) (S.cone Q β B)
  flows_contact {B : Box} {P Q l} :
    B.h * logPrime p ≤ R.w → P ∈ E.labels → Q ∈ E.labels → 0 < l →
    (∀ v, v.restr F = s → E.contact v (P-Q) = l) →
    R.Flows s (S.cone P 1) B.band B.h (B.nuLo*l) (S.cone Q 1 B)

section Chart

variable {ι : Type} [Fintype ι] {B : Box} {b : ι → ℝ}

/-- Chart has the indicated prefix cuts. -/
structure Backs (R : Arena L) (U : Root E L) (k : ℕ) (c : Color E k)
    (C : Prechart L (Age.law B b)) : Prop where
  pos (i : ι) : 0 < b i
  lo : C.lo = R.base
  scale : C.scale = R.portion E k
  bare {A : Box} : A.band = B.band → A.h ≤ B.h →
    C.Has {r | r.u < A.h} (U.bareC k c A)

/-- Chart has the indicated cone cuts. -/
structure Tracks (S : Shoot E L) (k : ℕ) (c : Color E k) (P : E.Point KB) (a : ℝ)
    (C : Prechart L (Age.law B b)) (i : ι) : Prop where
  span : b i = a
  cone {A : Box} {β} : A.band = B.band → A.h ≤ B.h → 0 < β →
    C.Has {r | r.u + β * r.y i < A.h} (S.coneC k c P β A)

end Chart

/-- Unary chart property on one box, for one color and label. -/
def Path (R : Arena L) (a : ℝ) (U : Root E L) (S : Shoot E L)
    (k : ℕ) (c : Color E k) (P : E.Point KB) (B : Box) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (b : ι → ℝ) (C : Prechart L (Age.law B b)) (i : ι),
    Backs R U k c C ∧ Tracks S k c P a C i

section Costs

variable (T : Tariff E) (R : Arena L) (a : ℝ)

/-- Unary defect estimate, in outer cone setup:
`u` colored box cut, `y` colored cone on that box with roof raised. -/
def UnaryCharge (k : ℕ) (B : Box) (P : E.Point KB) (u y : L) : Prop :=
  R.flaw u y ≤ R.r (u ⊓ y) * unaryRate T.C k B R.w a (E.height P)

/-- Estimates needed to construct a grid budget. Cuts `u` and `y` as for
`UnaryCharge`, here for each label on the grid.

* `cover`: box below join of cones.
* `indep`: independent over box.
* `bill`: sum of paired defects. Uses ranks of the outer-height intersections
  `u ⊓ y P` for the width-linear term on that side of the inequality. -/
structure GridCharge (k : ℕ) (B : Box) (u : L) (y : grid E k → L) : Prop where
  cover : u ≤ ⨆ P, y P
  indep : len (u ⊔ ⨆ P, y P) - len u = ∑ P, (len (u ⊔ y P) - len u)
  bill :
    ∑ P, (R.flaw u (y P) - R.r (u ⊓ y P) * deal B R.w)
    ≤ ((R.cost u).toReal - R.r u * deal B R.w) + R.r u * margin T.C k B a

variable (U : Root E L) (S : Shoot E L)

/-- Pricing rules. -/
structure UnaryCosts : Prop where
  bare (k c) {B} : B.mass ≤ R.w →
    R.AtMost (U.bareC k c B) (R.r (U.bareC k c B) * boxRate T.C k B R.w)
  cone (k c) {B P β} : B.mass ≤ R.w → P ∈ fieldLabels E k → 0 < β →
    R.AtMost (S.coneC k c P β B) (R.ρ * T.cap k B a P β R.w)
  unary (k c) {B P d β} :
    0 < B.h → P ∈ fieldLabels E k → 0 < d → d < a → 0 < β → (roof B β d).mass ≤ R.w →
    T.Unary k B a P d β R.w →
    UnaryCharge T R a k B P (U.bareC k c B) (S.coneC k c P β (roof B β d))
  grid (k c) {B β} :
    0 < k → 0 < B.h → 0 < β → (roof B β (pitch k a)).mass ≤ R.w →
    T.Grid k B a β R.w →
    GridCharge T R a k B (U.bareC k c B)
      (fun P => S.coneC k c P β (roof B β (pitch k a)))

end Costs

/-- Rules per column, independent of frame size.

Used only on positive tapes (positive scalar width, positive-definite
matrix width), so in particular the span `a` will be strictly positive.

All profiles are at least base, by the chart length rules and color
decompositions. Column profiles at a color are below their box cut,
also from the chart. -/
structure UA (T : Tariff E) (R : Arena L) (a : ℝ)
    (U : Root E L) (S : Shoot E L) : Prop where
  path (k c) {P B} : P ∈ fieldLabels E k → B.mass ≤ R.w → Path R a U S k c P B
  bare_join (k) {B} : B.mass ≤ R.w → U.bare B = ⨆ c, U.bareC k c B
  bare_rank {B} : B.mass ≤ R.w → R.r (U.bare B) = R.ρ * B.mass
  bare_mono {A B} : B.mass ≤ R.w → A ≤ B → U.bare A ≤ U.bare B
  cone_join (k) {P β B} : B.mass ≤ R.w → P ∈ fieldLabels E k → 0 < β →
    S.cone P β B = ⨆ c, S.coneC k c P β B
  cone_mono {A B P β} : B.mass ≤ R.w → A ≤ B → P ∈ E.labels → 0 < β →
    S.cone P β A ≤ S.cone P β B
  cost : UnaryCosts T R a U S
  loc {p : Nat.Primes} {F : NF} (s : Sector F (some p)) :
    E.PGood p → UnaryLocal R a U S s

end OAI.NumberTheory.BSD.RADCOM.C04.FA
