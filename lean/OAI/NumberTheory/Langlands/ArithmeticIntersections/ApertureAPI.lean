module

public import OAI.NumberTheory.Langlands.PaletteGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAperture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterCross.Cluster
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross

/-!
# Aperture API (statements)

* `ApertureTheory.full`: the single-pair tests suffice to compute the aperture.
* `ApertureTheory.cluster`: also supplies splitting & crossing rules for boxes
  (subset crossings use `BlocksMatch`).
* `ApertureTheory.thin`: same calculation in a thin domain, for use in pricing.
-/

@[expose] public noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

/-- Colored box. -/
abbrev Box.colored {G : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] {L : ℝ} (B : Box L) (s : Set G) : Profile G :=
  B.bar (s := s) .of_discrete

namespace Price

variable {R : Arith} {F : GField} (A : Palette R F)
  (X : R.Bundle) (w : ℝ) (P : Profile F.G → X.Cut)
  (v : FinPlace F)

/-- Cluster rules for boxes. -/
structure ClusterLaw : Prop where
  /-- Split across orbits. -/
  split {a b : ℝ} (f g : Profile F.G) (hw : (f + g).mass ≤ w)
    (hs : ∀ x y, Orbit v x y → f x * g y = 0) :
    Disjoint (A.sp v a b X (P f)) (A.sp v a b X (P g)) ∧
    A.sp v a b X (P f) ⊔ A.sp v a b X (P g) = A.sp v a b X (P (f + g))

  /-- A split across inertia clusters specializes to a split. -/
  spans {a b L : ℝ} (B : Box L) (s : Set F.G)
    (hs : ∀ g ∈ s, ∀ i ∈ v.inertia ℚ, g * i ∈ s)
    (hL : B.band.len ≤ logPrime v.p) (hw : B.mass ≤ w) :
    A.sp v a b X (P (B.colored s)) ⊔ A.sp v a b X (P (B.colored sᶜ)) =
      A.sp v a b X (P B.profile)

  /-- Along one period, specialized bands jointly span at the matching width. -/
  period {a b L : ℝ} {t : Finset (FBand L)} {x y h : ℝ} (hh : 0 < h)
    (hp : FBand.Partition t x y) (he : y - x = logPrime v.p) (hw : w = h * logPrime v.p) :
    t.sup (fun I => A.sp v a b X (P (Box.profile ⟨I, h, hh⟩))) = ⊤

  /-- Uncolored crossing. -/
  cross {a b L : ℝ} {j : ℤ} {B C : Box L}
    (hc : Cross v.p j B C a b) (hL : C.band.len ≤ logPrime v.p)
    (hw : B.mass ≤ w) :
    A.sp v a b X (P C.profile) ≤ A.sp v a b X (P B.profile)

  /-- Unramified colored crossing. -/
  cross_unram (hu : v.ramIdx ℚ = 1) {a b L : ℝ} {j : ℤ} {B C : Box L}
    (hc : Cross v.p j B C a b) (hL : C.band.len ≤ logPrime v.p)
    (hw : B.mass ≤ w) (s : Set F.G) :
    A.sp v a b X (P (C.colored s)) ≤ A.sp v a b X (P (B.colored ((· * v.arFrob ℚ ^ j) ⁻¹' s)))

  /-- Subset crossing. -/
  cluster {a b L : ℝ} {j : ℤ} {B C : Box L} {s t : Set F.G}
    (hc : ClusterCross v j B C s t (b - a)) (hL : B.band.len ≤ logPrime v.p)
    (hB : (B.colored s).mass ≤ w) (hC : (C.colored t).mass ≤ w) :
    A.sp v a b X (P (B.colored s)) ≤ A.sp v a b X (P (C.colored t))

/-- Aperture theorem. -/
class ApertureTheory : Prop where
  full {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
    {r w : ℝ} {P : Profile F.G → X.Cut} {v : FinPlace F}
    (h : IsSlots X r w P) (hs : (A.spec v).Good)
    (ha : PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    Aperture A X r w P v
  cluster {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
    {r w : ℝ} {P : Profile F.G → X.Cut} {v : FinPlace F}
    (h : IsSlots X r w P) (hs : (A.spec v).Good)
    (ha : PairApex r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v))
    (hb : BlocksMatch r (logPrime v.p) (coeff v) (Fits w) (crossLen A X P v)) :
    ClusterLaw A X w P v
  thin {R : Arith} {F : GField} {A : Palette R F} {X : R.Bundle}
    {r w : ℝ} {P : Profile F.G → X.Cut} {v : FinPlace F}
    (h : IsSlots X r w P) (hs : (A.spec v).Good)
    {x D M : ℝ} (hD : 0 < D) (hM : 0 < M)
    (ha : PairApex r (logPrime v.p) (coeff v) (FitsThin w x D M) (crossLen A X P v))
    {f a b : Profile F.G} (hab : (a ⊓ b).mass = 0)
    (hw : FitsThin w x D (M / 4) (f + a + b)) :
    ∀ᶠ H in atTop, crossLen A X P v H (f + a) (f + b) =
      H * (r * f.mass) + r * overlap v a b

variable [ApertureTheory] {A X w P} {r : ℝ}

theorem IsActive.aperture (h : IsActive A X r w P) (hg : A.Good) (v : FinPlace F) :
    Aperture A X r w P v :=
  ApertureTheory.full h.toIsSlots (hg.spec _) (h.apex _)

theorem IsActive.cluster (h : IsActive A X r w P) (hg : A.Good) (v : FinPlace F) :
    ClusterLaw A X w P v :=
  ApertureTheory.cluster h.toIsSlots (hg.spec _) (h.apex _) (h.blocks _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
