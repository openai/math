module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.JetLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Single-axis triangles at a node

Extra structure to make packets, via arbitrarily tall thin triangles.
At narrow widths we do not demand these cuts. After assembly we will
use slot radices to transport cuts down from broad widths.

Triangles have slope `k > 0` and intercept `k*d`, i.e. aperture `d`.
In their band they record the region
`u < k*(d-y)`, where `u` is age and `y` is the jet coordinate.

See `toric:packets`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open scoped Ac
open Mixed

/-- Extra cuts. Arguments: band, axis, site, slope `k`, aperture `d`. -/
abbrev Tri (L : Type) :=
  FBand 0.54 → ℕ → Site → ℝ → ℝ → L

namespace Tri

/-! ## Parameters and numbers -/

/-- Width overhead for unimodular Taylor basis. -/
def overhead (a : Shape) (i : ℕ) (P : Site) : ℝ :=
  a i * (P.height + 1)

structure Fits (F : GField) (a : Shape) (w : ℝ) (I : FBand 0.54)
    (i : ℕ) (P : Site) (k d : ℝ) : Prop where
  over : P.Over F.toLField
  pos : 0 < k
  wide : max (k * d) 0 * I.len + overhead a i P < w

/-- Stronger width guard for intersections. -/
def Broad (a : Shape) (w : ℝ) (I : Box 0.54)
    (s : Finset ℕ) (P : ℕ → Site) (k : ℝ) (d : ℕ → ℝ) : Prop :=
  let t := ∑ i ∈ s, overhead a i (P i)
  I.mass + t < w ∧ ∀ i ∈ s, k * d i * I.band.len + t < w

def clip (a : Shape) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  min (a i) (d i)

/-- Rank fraction for intersection inside an age box. -/
def density (a : Shape) (h : ℝ) (s : Finset ℕ) (k : ℝ) (d : ℕ → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..h, ∏ i ∈ s, a.frac i (d i - u / k)) / h

/-- Estimate using rectangle quote and increment bound on the difference.
We use apertures `d` clipped only from above for the quote. If any `d ≤ 0`
the leading product vanishes anyway. -/
def bid (F : GField) (a : Shape) (I : Box 0.54) (w : ℝ)
    (s : Finset ℕ) (P : ℕ → Site) (k : ℝ) (d : ℕ → ℝ) : ℝ :=
  Jets.rectQuote F a I w s P (clip a d) -
    a.mult * I.moment *
      ((∏ i ∈ s, a.frac i (d i)) - density a I.age s k d) *
      (w - (∑ i ∈ s, overhead a i (P i)) - 2 * I.mass)

/-- Pitch or site match, at a place unramified for the sites. -/
def Match {F : GField} (v : FinPlace F) (I J : FBand 0.54) (P Q : Site) (k : ℝ) : Prop :=
  (∃ j : ℤ, I = J.shift (j * logPrime v.p) ∧ Site.Matched v.p j P Q) ∨
  (I = J ∧ Site.contact v P Q = k * logPrime v.p)

/-! ## Node laws -/

variable {B : Base}

abbrev box {R : Arith} (x : Hub R) (I : Box 0.54) : x.X.Cut :=
  x.slot ⊥ I.profile

/-- Age cut, at possibly nonpositive age. -/
def strip {R : Arith} (x : Hub R) (I : FBand 0.54) (h : ℝ) : x.X.Cut :=
  if hh : 0 < h then box x ⟨I,h,hh⟩ else ⊥

/-- Intersection cut. -/
def crop {R : Arith} (x : Hub R) (T : Tri x.X.Cut) (I : Box 0.54)
    (s : Finset ℕ) (P : ℕ → Site) (k : ℝ) (d : ℕ → ℝ) : x.X.Cut :=
  box x I ⊓ s.inf fun i => T I.band i (P i) k (d i)

abbrev sp (B : Base) (x : Hub B.R) (F : GField) (v : FinPlace F) (l u : ℝ) :=
  (B.place F.toLField (.finite v)).canSpec.sp l u x.X

/-- Triangle laws required on axes in A, sites in F. -/
structure Laws (B : Base) (A : Set ℕ) (F : GField) (a : Shape) (w : ℝ)
    (x : Hub B.R) (T : Tri x.X.Cut) : Prop where
  bound {I i P k d} : i ∈ A → Fits F a w I i P k d →
    T I i P k d ≤ strip x I (k * d)
  band {I J i P k d} : i ∈ A → Fits F a w I i P k d → Fits F a w J i P k d → I ≤ J →
    T I i P k d ≤ T J i P k d
  /-- Age-truncated comparison within a frame. -/
  region {I i P k d k' d' h h'} :
    i ∈ A → Fits F a w I i P k d → Fits F a w I i P k' d' →
    h * I.len < w → h' * I.len < w →
    (∀ u y : ℝ, 0 < u → u < h → 0 ≤ y → u < k * (d - y) →
      u < h' ∨ u < k' * (d' - y)) →
    T I i P k d ⊓ strip x I h ≤ T I i P k' d' ⊔ strip x I h'

  rank_cost {I : Box 0.54} {s : Finset ℕ} {P : ℕ → Site} {k : ℝ} {d : ℕ → ℝ} :
    0 < k → (∀ i ∈ s, i ∈ A ∧ Fits F a w I.band i (P i) k (d i)) →
    Broad a w I s P k d →
    let X := crop x T I s P k d
    B.R.rank X.obj = a.mult * I.mass * density a I.age s k d ∧
    (↑(-bid F a I w s P k d) : EReal) ≤ x.X.d X

  match_le (v : FinPlace F) {I J i P Q k d d' l u} :
    i ∈ A → Fits F a w I i P k d → Fits F a w J i Q k d' →
    5 ≤ v.p.val → v.ramIdx ℚ = 1 → Match v I J P Q k → l ≤ u →
    u - l ≤ min I.lower J.lower * ((d' - d) * k * logPrime v.p) →
    sp B x F v l u (T I i P k d) ≤ sp B x F v l u (T J i Q k d')

  sp_indep (v : FinPlace F) {I i k l u} (s : Finset Site) (d : Site → ℝ) :
    i ∈ A → (∀ P ∈ s, Fits F a w I i P k (d P)) →
    5 ≤ v.p.val → v.ramIdx ℚ = 1 → l ≤ u →
    (s : Set Site).Pairwise (fun P Q => Site.dist v P Q = 1) →
    (∑ P ∈ s, a.frac i (d P)) ≤ 1 →
    ∀ P ∈ s, ∀ t : Finset Site, t ⊆ s → P ∉ t →
      sp B x F v l u (T I i P k (d P)) ⊓
        (t.sup fun Q => sp B x F v l u (T I i Q k (d Q))) = ⊥

/-- Compatibility across projection, possibly with width decrease. -/
def Projects {R : Arith} (A : Set ℕ) (F : GField)
    {a b : Shape} (f : Slice a b) (w v : ℝ)
    (X Y : R.Bundle) (p : Mor X.obj Y.obj)
    (T : Tri X.Cut) (U : Tri Y.Cut) : Prop :=
  ∀ ⦃I i P k d⦄, i ∈ A → Fits F a w I i P k d → Fits F b v I i P k (d - f.dropAt i P) →
    (X.map Y p).push (T I i P k d) = U I i P k (d - f.dropAt i P)

end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
