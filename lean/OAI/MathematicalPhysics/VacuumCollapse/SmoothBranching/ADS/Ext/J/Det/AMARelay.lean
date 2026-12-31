module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.AMACubic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldFrames

/-!
# Action in a local gauge

ADS jfabric ("The variation at the glider", etc). We take an exact
minority computation of an action in the chart at pitch y; then
change gauge so that the test becomes, to very high accuracy, a
normalized test times its amplitude. At the same time we can transfer
the singletons (waves) and marked singletons to the ideal keyboard,
depending only on the reed.

The action gets two adjustments:

* a scaling term `(1−N/2)χ`, N the number of legs;
* a sum of unary `φ`'s odd in signed reed and insensitive to
  the reversible part of the vector field.

These multiply the **exact** unmarked action in the adjustment
of the marked action; no approximations needed even if we are
seeking high precision in a measurement using differences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Waves on the plane -/

/-- Unvaried singleton at a reed, on shell in the plane model. -/
def wave0 (s : Stage) (r : Reed) : MF :=
  (chalk s).X (s.baseNote r)

/-- Marked singleton. -/
def waveVar (t : Keyboard) (k : K) (H : MF) (n : Note) : MF :=
  if k = 0 then t.XVar H n else t.XBeat H n

/-- Marked singleton in the model. -/
def var0 (s : Stage) (k : K) (L : MF) (r : Reed) :=
  waveVar (chalk s) k L (s.baseNote r)

/-- The discrepancy has answered the test (in the nonfast case). -/
def Silenced (s : Stage) (k : K) (L : MF) : Prop :=
  k = 0 → ∀ r, s.TestReed r → Price (s.fy 0.05) ((chalk s).P L r)

/-- Price in the local chart (on the unit-price range of toric
and circuit coordinates; no restriction on x). -/
def Close {E : Type} [Prices E] (p : ℝ) (f : K4 → E) : Prop :=
  ∀ X, Price 0 (X 0) → Price 0 (X 1) → Price 0 (X 3) → Price p (f X)

/-! ## Adjusting the readout -/

/-- Component of Lie derivative along the wave. -/
def overtone (s : Stage) (Z : Wind) (r : Reed) : KC :=
  listen ((chalk s).pin (s.baseNote r)) (EE.Spot.lieCov Z (wave0 s r))

/-- Unary phase adjustment. -/
def φ (s : Stage) (k y : K) (Z : Wind) (r : Reed) : KC :=
  if k = 0 then
    (overtone s Z (localReed y r.opp) - overtone s Z (localReed y r)) / 2
  else 0

theorem φ_opp (s : Stage) (k y : K) (Z : Wind) (r : Reed) :
    φ s k y Z r.opp = -φ s k y Z r := by
  have : r.opp.opp = r := by simp [Reed.opp, Reed.spin, Reed.level]
  unfold φ
  split
  · rw [this, ← neg_div, neg_sub]
  · exact (neg_zero).symm

/-- Full adjustment (per unit unmarked action). -/
def Battle.adjustment {ι : Type} [Finite ι] (B : Battle ι) (χ : KC)
    (ψ : Reed → KC) : KC :=
  (1 - Nat.card ι / 2) * χ + ∑ i ∈ MI.letters ι, ψ (B.t.reed (B.n i))

/-! ## Local computation in adjusted gauge -/

variable {ι : Type} [Finite ι]

/-- Actual background for a site computation. -/
def bed (s : Stage) (t : Keyboard) (y : K) : Rest :=
  t.G.site s.toPlane y

open Classical in
/-- Allow a variation of cosmological constant. -/
def rates (G : Rest) (δ : KC) : Series (Option ι) KC :=
  G.rate + ⟨fun I => if I = mark then δ else 0⟩

section
omit [Request] [Design] [Forecast]
@[simp] theorem rates_zero (G : Rest) (δ : KC) :
    rates (ι := ι) G δ 0 = G.lam := by
  simp [rates, Rest.rate, Ne.symm (MI.basis_ne_zero none), mark]

@[simp] theorem rates_mark (G : Rest) (δ : KC) :
    rates (ι := ι) G δ mark = δ := by
  classical
  simp [rates, Rest.rate, Series.C_apply, mark]

theorem rates_off (G : Rest) (δ : KC) {I : Code ι} (h : I ≠ 0) (hm : I ≠ mark) :
    rates G δ I = 0 := by
  classical
  simp [rates, Rest.rate, Series.C_apply, h, hm]
end

/-- Works at a site. Labels here and in `hard` are still in
the original chart; fields are in site coordinates. -/
structure Camp (s : Stage) (y : K) (B : Battle ι) (lo : Code ι → Prop)
    (δ : KC) (u : Duel ι) : Prop where
  valid : (bed s B.t y).Valid
  head : u 0 = (bed s B.t y).gc
  scale : ¬ B.Still → δ = 0
  wears (I) : Wear (s.retune y (B.label I)) (u I)
  hard (I) : I ≠ 0 → I ≠ mark → s.hard (B.label I) (s.siteF (-y) (u I))
  light (I) : I ≠ 0 → I ≠ mark → Light (u I)
  keeps (I) : I ≠ 0 → I ≠ mark → u I ≠ 0 →
    B.kept lo I ∨ ∃ J, B.kept lo J ∧ I = J + mark
  solves (I) : B.kept lo I → 2 ≤ I.size →
    let G := bed s B.t y
    keepOff 1 (G.scrap (rates G δ) u I) = 0
  solves_mark (I) : B.kept lo I → 2 ≤ I.size →
    let G := bed s B.t y
    keepOff 1 (G.scrap (rates G δ) u (I + mark)) = 0
  bill : B.Still →
    let G := bed s B.t y
    Profile 0 (G.paper (rates G δ) u war)
  bill_mark :
    let G := bed s B.t y
    Profile 0 (G.paper (rates G δ) u bout)

/-- Slight retuning of the wind on a fast test so as to use a
field with exact translation character at site y. -/
def gauze (s : Stage) (k y : K) (Z : Wind) : Wind :=
  let l := tag s k
  let v := s.retune y l
  fun X => KC.phase (v.b * X 0 + (v.ell - l.ell) * X 3) • Z X

/-- Test in adjusted gauge. -/
def gauged (s : Stage) (t : Keyboard) (k y : K) (H : MF) (Z : Wind) (χ : KC) : MF :=
  let G := bed s t y
  s.siteF y H - (EE.Spot.lieCov (gauze s k y Z) G.gc + χ • G.gc)

/-- Marked wave in adjusted gauge. -/
def gaugedVar (s : Stage) (t : Keyboard) (k y : K) (H : MF) (Z : Wind)
    (χ : KC) (n : Note) : MF :=
  let u := s.siteF y (t.X n)
  s.siteF y (waveVar t k H n) - (EE.Spot.lieCov (gauze s k y Z) u +
    (χ / 2 + φ s k y Z (t.reed n)) • u)

/-- Match between total label and test label. Includes that
the zero harmonic case is exactly the still case. -/
def Battle.Matches (B : Battle ι) (s : Stage) (k : K) : Prop :=
  Neutral (B.topLabel + tag s k) ∧ (B.Still ↔ k = 0)

/-- Adjusted computation. `r` scales each leaf, `μ` the mark. -/
structure Receipt (s : Stage) (k y : K) (B : Battle ι) (g : Duel ι) (H : MF)
    (Z : Wind) (χ : KC) (r : ι → KC) (μ δ : KC) (u : Duel ι) : Prop where
  shift : δ = μ * χ * B.t.G.lam
  test : u mark = μ • gauged s B.t k y H Z χ
  leaf (i) : u (leg i) = r i • s.siteF y (B.X i)
  leaf_mark (i) : u (leg i + mark) = (r i * μ) • gaugedVar s B.t k y H Z χ (B.n i)
  value : B.Still →
    let G := bed s B.t y
    pave (G.paper (rates G δ) u war) = (∏ i ∈ MI.letters ι, r i) * B.signal g
  value_mark :
    let G := bed s B.t y
    pave (G.paper (rates G δ) u bout) = μ * (∏ i ∈ MI.letters ι, r i) *
      (B.test g H - B.adjustment χ (φ s k y Z) * B.signal g)

/-! ## Relay from actual to ideal keyboard -/

/-- Precision cost for wave comparison. -/
abbrev fare (s : Stage) := s.ny (s.v 230.4500095)

/-- A site within the pitch belt. -/
abbrev Place (s : Stage) (y : K) := Price (-s.pitchR) y

/-- Common support and width of wave fields for nearby pitches.
 -/
def Nearby (s : Stage) (u : MF) : Prop :=
  Within s.bandN 1 u ∧ ∀ X, Hol u (disc s.bandN X)

/-- Laws in a given pose at a site. -/
structure Posed (s : Stage) (t : Keyboard) (k y : K) (H : MF)
    (Z : Wind) (χ : KC) (A : K) (L : MF) : Prop where
  silenced :
    (k = 0 → ∀ r, s.TestReed r → Price (s.fy 0.1) (t.P H r)) →
    Silenced s k L
  φ_lifts : LiftsOn (φ s k y Z) {r | s.TestReed r}
  φ_price {r} : s.TestReed r → Price (-s.ny (s.v 230.40)) (φ s k y Z r)
  φ_zero {r} : s.TestReed r → windRev Z = Z → φ s k y Z r = 0
  φ_dark {r} : s.TestReed r →
    φ s k y ((1/2 : KC) • (Z - windRev Z)) r = φ s k y Z r
  wave {n : Note} {a : ℝ} :
    s.Tuned n → a ≤ s.fy 0.05 → Price a (s.Λ n) →
    Close (a - fare s) (gaugedVar s t k y H Z χ n -
      A • var0 s k L (localReed y (t.reed n)))
  test (X : K4) : X 2 ∈ rink s →
    Price 0 (X 0) → Price 0 (X 1) → Price 0 (X 3) →
    Price (s.fy 0.2) ((gauged s t k y H Z χ - A • L) X)
  hol (X : K4) : X 2 ∈ rink s → Hol (gauged s t k y H Z χ) (disc (leafRate s) X)
  wind (X : K4) : Hol (gauze s k y Z) (disc (leafRate s) X)

  result {ι : Type} [Finite ι] {B : Battle ι} {g : Duel ι} {lo} :
    B.t = t → B.Ready s → B.Matches s k → B.Near y →
    HardCombat s B g → Minority lo →
    ∀ r μ, ∃ δ u, Camp s y B lo δ u ∧ Receipt s k y B g H Z χ r μ δ u

structure LocalLaw (s : Stage) (t : Keyboard) (y : K) : Prop where
  testReed {r} : s.TestReed r → s.TestReed (localReed y r)
  near_reed {n} : s.Tuned n → Price 0 (n.pitch - y) →
    let r := localReed y (t.reed n)
    Price 0 (r.B / r.q)
  wave {n : Note} {a : ℝ} :
    s.Tuned n → a ≤ s.fy 0.05 → Price a (s.Λ n) →
    Close (a - fare s) (s.siteF y (t.X n) - wave0 s (localReed y (t.reed n)))
  tint {k H} : OkTag s k → Scion s k H → Tint s y (tag s k) H
  hol {k H} : OkTag s k → Scion s k H →
    ∀ X, X 2 ∈ rink s → Hol (s.centered y H) (disc (leafRate s) X)
  medic {H T} : Lawn s 0 H T → Medic s H
  posed {k H T Z χ A L} :
    OkTag s k → Lawn s k H T → Pose s (tag s k).ell (s.siteF y T) Z χ A L →
    Posed s t k y H Z χ A L

/-- Changing gauge and going to on-shell singletons. -/
class RelayTheory : Prop where
  atSite [Request] [Design] [Forecast] [Zoom] {s : Stage} {G : Rest} {y : K} :
    s.Valid → s.Timber G → Place s y → LocalLaw s (s.keys G) y
  fast [Request] [Design] [Forecast] [Zoom] {s : Stage} {n : Note} {k : K} :
    s.Valid → s.Tuned n → OkTag s k → k ≠ 0 →
    s.Gap (n.lab + tag s k) (s.fy (4*s.ν)) ∧
    s.Gap (n.lab + mute (tag s k).ell) (s.fy (4*s.ν))
  nearby [Request] [Design] [Forecast] [Zoom] {s : Stage} {r : Reed} :
    s.Valid → s.TestReed r → Price 0 (r.B / r.q) →
    Nearby s (wave0 s r) ∧
      ∀ {k L}, OkTag s k → Bud s (tag s k).ell L → Nearby s (var0 s k L r)

/-! ## Response at bonds

Bond data use either global reeds or reeds at a site, related
by `Bond.there`. After scaling and unary phase adjustments to the
logarithmic responses, their leading terms are given by *fees*
on the local bonds, times the test amplitude. Two orientations
of interest:

* swap coefficient on the bond;
* cubic coupling for an attachment (train orientation).

In particular fees will cancel up to small errors in experiments
with matched local bonds.
-/

section
omit [Request] [Design] [Forecast]

def Hand.join (n₁ n₂ : Note) : Hand := (n₁, (Hand.of n₁ n₂).d, n₂)

/-- Bond in local reeds: at least one end has price-zero pitch
(hence both, on valid bonds). -/
def Bond.Here (z : Bond) : Prop :=
  Price 0 (z.1.B / z.1.q) ∨ Price 0 (z.2.B / z.2.q)

/-- Unary phase charge on a hand. -/
def Hand.phase (h : Hand) (t : Keyboard) (ψ : Reed → KC) : KC :=
  ψ (t.reed h.a) + ψ (t.reed h.b) - ψ (t.reed h.d)

/-- Logarithmic rate of change of the cubic coupling. -/
def Hand.change (h : Hand) (t : Keyboard) (H : MF) : KC :=
  h.cVar t H / h.c t

end

/-- Price of fee errors. -/
abbrev feePrecision (s : Stage) := s.ny (s.v 230.195)

/-- Local bond data agree to this precision. -/
abbrev feeInput (s : Stage) := s.ny (s.v 230.20)

structure Bond.Fee (s : Stage) (t E : ℝ) (γ : Bond → KC) : Prop where
  price {z} : z.Valid s t E → z.Here →
    Price (-s.ny (s.v 230.12)) (γ z)
  stable {z w} : z.Valid s t E → w.Valid s t E → z.Here → w.Here →
    Price (feeInput s) (z - w) → Price (feePrecision s) (γ z - γ w)

/-- Memorandum at a bond, in global reeds z. -/
structure Bond.Rates (s : Stage) (k : Keyboard) (γ γ' : KC) (H : MF)
    (ψ : Reed → KC) (χ : KC) (A : K) (z : Bond) : Prop where
  swap {n₁ n₂} : (k.reed n₁, k.reed n₂) = z → Fresh s n₁ → Fresh s n₂ →
    Price (feePrecision s) ((Hand.of n₁ n₂).kappa k H - (-χ + A * γ))
  join {n₁ n₂} : (k.reed n₁, k.reed n₂) = z →
    let h := Hand.join n₁ n₂
    h.Sound s →
      Price (feePrecision s) (h.change k H - (-χ/2 + h.phase k ψ + A * γ'))

/-- Fees for a normalized residual field at a node. -/
structure Bond.Tariff (s : Stage) (t E : ℝ) (Lstar : MF) (γ γ' : Bond → KC) : Prop where
  swap : Bond.Fee s t E γ
  join : Bond.Fee s t E γ'
  rates {G y H T Z χ A L} : s.Timber G → Place s y →
    Lawn s 0 H T → Pose s (tag s 0).ell (s.siteF y T) Z χ A L →
    Balm (feeInput s) (L - Lstar) →
    ∀ {z}, z.Valid s t E → (z.there y).Here →
    Bond.Rates s (s.keys G) (γ (z.there y)) (γ' (z.there y)) H (φ s 0 y Z) χ A z

/-- Bond response and local stability. -/
class BondResponseTheory : Prop where
  tariff [Request] [Design] [Forecast] [Zoom] {s : Stage} {t E Lstar} :
    s.Valid → Bond.TrueScale s t → Bond.Range s E → Bud s (tag s 0).ell Lstar →
    ∃ γ γ', Bond.Tariff s t E Lstar γ γ'
  twin [Request] [Design] [Forecast] [Zoom] {s : Stage} {t E} {z w : Bond} :
    s.Valid → Bond.TrueScale s t → Bond.Range s E →
    z.Valid s t E → w.Valid s t E → z.Here → w.Here →
    Price (feeInput s) (z - w) → Price (feeInput s + E) (z.Gap s - w.Gap s) →
    Price (feePrecision s - E) (z.m₀ s - w.m₀ s)

/-! ## Train compression

For reserve actions. After scaling each satellite by
`−d/c` at the corresponding prefix attachment, we get the
action of the terminal word with very high accuracy. For
marked terms we include the logarithmic corrections to these
scalings (`−change` for the relevant tests to sufficient accuracy).
-/

/-- Scaling factor at one attachment. -/
def Hand.factor (h : Hand) (t : Keyboard) : KC := -(t.d h.d : KC) / h.c t

namespace Train

variable {N : ℕ}

/-- Product of the scaling factors. -/
def ticket (v : Train N) (w : Quire N → Note) (t : Keyboard) : KC :=
  ∏ j, (v.hand w j).factor t

abbrev toll (s : Stage) := s.ny (s.v 230.119)

abbrev precision (s : Stage) := prefixGap s - s.ny (s.v 230.454)

variable (v : Train N) (s : Stage) (t : Keyboard) (w : Quire N → Note) (y : K)

/-- Consequences for the attachments, to apply the bond response. -/
structure Attachments : Prop where
  sound (j) : (v.hand w j).Sound s
  test (j) : s.TestReed (t.reed (v.child w j))
  price (j) : Price (prefixGap s - toll s) ((v.hand w j).factor t)
  low (j) : Low (prefixGap s + toll s) ((v.hand w j).factor t)
  here (j) : ((v.bond (t.reed ∘ w) j).there y).Here
  join (j) : Hand.join (v.prev w j) (v.child w j) = v.hand w j
  bond (j) :
    (t.reed (v.prev w j), t.reed (v.child w j)) = v.bond (t.reed ∘ w) j

/-- Terminal battle. -/
abbrev last : Battle (Quire 0) := Battle.full t (v.terminal w)

/-- Train compression result. -/
structure Route : Prop where
  attachments : v.Attachments s t w y
  price : Price (N * prefixGap s - toll s) (v.ticket w t)
  low : Low (N * prefixGap s + toll s) (v.ticket w t)
  still : (v.last t w).Still
  ready : (v.last t w).Ready s
  near : (v.last t w).Near y
  discrepancy (i) : Price (prefixGap s) (s.Λ (v.terminal w i))
  signal {g h} : HardCombat s (Battle.full t w) g → HardCombat s (v.last t w) h →
    Price (precision s) (v.ticket w t * (Battle.full t w).signal g - (v.last t w).signal h)
  test {g h} : HardCombat s (Battle.full t w) g → HardCombat s (v.last t w) h →
    ∀ {H}, Medic s H →
    (∀ j, Price (2*prefixGap s) (t.P H (t.reed (v.child w j)))) →
    Price (precision s) (v.ticket w t *
      ((Battle.full t w).test g H -
        (Battle.full t w).signal g * ∑ j, (v.hand w j).change t H) -
      (v.last t w).test h H)

end Train

class PoleTheory : Prop where
  train [Request] [Design] [Forecast] [Zoom] {N : ℕ} {s : Stage}
    {t : Keyboard} {w : Quire N → Note} {y : K} {r : ℝ} {v : Train N} :
    N ≤ s.m.v 230.06 → (Battle.full t w).Ready s → (Battle.full t w).Still →
    (Battle.full t w).Near y → (∀ i, Fresh s (w i)) →
    Bond.TrueScale s r → v.Valid s r (t.reed ∘ w) →
    v.Route s t w y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det
