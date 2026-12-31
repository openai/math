module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Diagram
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI

/-!
# Scalar hub readouts

Consequences on every hub (assuming good palettes and ambient arithmetic).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub

open Price

noncomputable def stripConstant (F : GField) : ℝ :=
  100 + |Real.log (NumberField.rootDiscr F)|

variable {R : Arith}

structure FieldReads (x : Hub R) (F : GField) (a : Palette R F) (w : ℝ) : Prop where
  slot : IsSlots x.X 1 w (x.slot F)
  height (f) : f.mass < w → -x.X.d (x.slot F f) = price F w f
  spectrum : 0 < w → IsSpectrum (ramPrimes F) (frobLaw F)
  aperture (v : FinPlace F) : Aperture a x.X 1 w (x.slot F) v
  rational (B : Box 0.54) (s : Set F.G) : x.X.Rational (x.slot F (B.colored s))
  strip (B : Box 0.54) (s : Set F.G) :
    -x.X.d (x.slot F (B.colored s)) ≤
      ((w * (B.colored s).moment + stripConstant F * B.band.upper * B.age ^ 2 *
        B.band.len * Real.log (2 / B.band.len) : ℝ) : EReal)
  color_cost (B : Box 0.54) (s : Set F.G) (hw : B.mass ≤ w) :
    -x.X.d (x.slot F (B.colored s)) ≤
      ((R.rank (x.slot F (B.colored s)).obj * (B.band.moment / B.band.len) *
        (w + B.age * rate F B.band.len) : ℝ) : EReal)

def inertiaCluster (F : GField) (v : FinPlace F) (g : F.G) : Set F.G :=
  {h | g⁻¹ * h ∈ v.inertia ℚ}

structure SectorReads (x : Hub R) (F : GField) (a : Palette R F) (w : ℝ)
    (v : FinPlace F) (l r : ℝ) : Prop where
  indep (B : Box 0.54) (hw : B.mass ≤ w)
    {ι : Type} (keys : Finset ι) (s : ι → Set F.G)
    (h : (keys : Set ι).Pairwise fun i j =>
      ∀ g ∈ s i, ∀ g' ∈ s j, g' ∉ inertiaCluster F v g) :
    keys.SupIndep (fun i => a.sp v l r x.X (x.slot F (B.colored (s i))))
  shift {B C : Box 0.54} {j : ℤ} {s t : Set F.G}
    (g : F.G) (hw : B.mass ≤ w) (hw' : C.mass ≤ w)
    (hs : s ⊆ inertiaCluster F v g)
    (ht : t ⊆ inertiaCluster F v (g * v.arFrob ℚ ^ j))
    (hband : C.band = B.band.shift (j * logPrime v.p))
    (hthick : C.age * t.ncard ≤ B.age * s.ncard)
    (hdur : r - l ≤ (B.age * s.ncard - C.age * t.ncard) * B.band.lower *
      (logPrime v.p / (v.ramIdx ℚ : ℝ)) * min 1 ((v.p.val : ℝ)^j)) :
    a.sp v l r x.X (x.slot F (C.colored t)) ≤ a.sp v l r x.X (x.slot F (B.colored s))

  self {B C : Box 0.54} (g τ : F.G) (hτ : τ ∈ v.inertia ℚ)
    (hw : B.mass ≤ w) (hw' : C.mass ≤ w)
    (hband : C.band = B.band) (hthick : C.age ≤ B.age)
    (hdur : τ ≠ 1 → r - l ≤ (B.age - C.age) * B.band.lower *
      (logPrime v.p * v.inertiaNum τ)) :
    a.sp v l r x.X (x.slot F (C.colored {g * τ})) ≤
      a.sp v l r x.X (x.slot F (B.colored {g}))

/-- Also see `Hub.Diagram` and `Children` for splitting/nesting conventions. -/
structure Readout (x : Hub R) (A : Palettes R) (K : Set GField) (w : ℝ) : Prop where
  works : x.Works A K 1 w
  fields {F} : F ∈ K → FieldReads x F (A F) w
  sector {F} : F ∈ K → ∀ v l r, SectorReads x F (A F) w v l r
  period (p : Nat.Primes) (l r : ℝ) {bands : Finset (FBand 0.54)} {u v b : ℝ}
    (hb : 0 < b) (hp : FBand.Partition bands u v) (ulen : v - u ≤ logPrime p)
    (hw : b * (v - u) ≤ w) :
    bands.SupIndep (fun I => A.P.sp p l r x.X (x.slot ⊥ (Box.profile ⟨I, b, hb⟩)))

  shift {p : Nat.Primes} {l r : ℝ} {B C : Box 0.54} {j : ℤ}
    (hw : B.mass ≤ w)
    (hband : C.band = B.band.shift (j * logPrime p))
    (hthick : C.age < B.age)
    (hle : l ≤ r)
    (hdur : r - l ≤ (B.age - C.age) * B.band.lower * logPrime p *
      min 1 ((p.val : ℝ)^j)) :
    A.P.sp p l r x.X (x.slot ⊥ C.profile) ≤ A.P.sp p l r x.X (x.slot ⊥ B.profile)
  kernel {p : Nat.Primes} {l r t : ℝ} {B : Box 0.54}
    (ht : B.age * logPrime p < t) (hw : t ≤ w) (hle : l ≤ r)
    (hdur : r - l ≤ (t - B.age * logPrime p) * B.band.lower)
    {y : Node R} {ρ : Mor x.X.obj y.X.obj}
    (link : x.toNode.Link y (Finsupp.single p t) ρ) :
    A.P.sp p l r x.X (x.slot ⊥ B.profile) ≤ (((A.P.place p).reduce l r).map ρ).ker

end Hub

class ReadoutAPI : Prop where
  read {R : Arith} [R.Ambient] {A : Palettes R} {K} {x : Hub R} {w}
    (ha : A.Good K) (hx : x.Works A K 1 w) : x.Readout A K w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
