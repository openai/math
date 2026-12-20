module
public import OAI.NumberTheory.HeckeWeil.T.System

/-!
# API: volume rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter Topology
open scoped Classical

variable {K : Type} [Field K] {R : Type}

/-- On support, label of row is visible on the column side at temperature zero. -/
def Gen.Sees {I : Type} (g : Gen K R) (l : R → I) : Prop :=
  ∀ i j x y, g.T i x ≠ 0 → g.T j y ≠ 0 → g.view.rel 0 x y → l i = l j

namespace Law

/-- Rules for volumes in laws (averages), including determinant, product,
comparison, splitting, convexity. Apply also to a single price using point mass. -/
class VolRules : Prop where
  vol_limit {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) :
    Tendsto (fun J => L.hubReal r g J - (J + C.c) * Real.log (Nat.card R))
      atTop (𝓝 (L.vol r g))
  vol_le_hub {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) (J : ℝ) :
    L.vol r g ≤ L.hubReal r g J - (J + C.c) * Real.log (Nat.card R)
  vol_empty {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [IsEmpty R] (L : Law Site C) (r : ℝ) (g : Gen K R) :
    L.vol r g = 0
  vol_subsingleton {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Subsingleton R] (L : Law Site C) (r : ℝ) (g : Gen K R) (i : R) :
    L.vol r g = L.score (g.view.map (cloud r)) g.s (g.T i)
  vol_wire {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) (a : Plane) :
    L.vol r (Gen.wire K R a) = 0
  vol_iso {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g h : Gen K R} {e} (he : Gen.Iso g h e) :
    L.vol r g = L.vol r h
  vol_rows {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {D : Type} [Finite D] (g : Gen K R) (e : D ≃ R) :
    L.vol r (g.rows e) = L.vol r g
  total_rows {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {D : Type} [Finite D] (g : Gen K R) (e : D ≃ R) :
    L.total r (g.rows e) = L.total r g
  total_left {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) [Fintype R] [DecidableEq R]
      {g : Gen K R} (hg : g.Full) {A : Matrix R R K} (h : A.det ≠ 0) :
    L.total r (g.left A) = L.total r g + C.lam * Real.log (C.abv A.det)

  vol_shift {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) (c : ℝ) :
    L.vol r (g.shift c) = L.vol r g + c
  total_shift {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) (c : ℝ) :
    L.total r (g.shift c) = L.total r g + Nat.card R * c
  vol_prod {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C) (r : ℝ)
      {D : Type} [Finite D] [Nonempty D] {g : Gen K R} {h : Gen K D}
      (hg : g.Full) (hh : h.Full) :
    L.vol r (g.prod h) = L.vol r g + L.vol r h
  total_prod {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ)
      {D : Type} [Finite D] {g : Gen K R} {h : Gen K D}
      (hg : g.Full) (hh : h.Full) :
    L.total r (g.prod h) = Nat.card D * L.total r g + Nat.card R * L.total r h
  total_split {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ)
      {g : Gen K R} (hg : g.Full) {s} (ig : g.In s)
      {I : Type} [Fintype I] {l : R → I} (sees : g.Sees l) :
    |L.total r g - ∑ i, L.total r (g.rows (Subtype.val : {j // l j = i} → R))| ≤
      Nat.card R * (10 * C.unit r s * Real.log (Nat.card I))

  vol_face {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full)
      {U : Matrix R g.X K} (hu : (g.set U).Full) (a : R → ℝ) {b} (hb : g.view.Score b)
      (nn : ∀ i x, g.T i x ≠ 0 → a i ≤ b x)
      (face : ∀ i x, U i x = if a i = b x then g.T i x else 0) :
    L.vol r (g.set U) ≤ L.vol r g
  vol_gets {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      [Nonempty R] (L : Law Site C)
      {g h : Gen K R} {r s c} (p : Gen.Gets C r s c g h) (hg : g.Full) :
    L.vol r g ≤ L.vol r h + c
  total_gets {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C)
      {g h : Gen K R} {r s c} (p : Gen.Gets C r s c g h) (hg : g.Full) :
    L.total r g ≤ L.total r h + Nat.card R * c

  vol_transl {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (h : L.Good) (r : ℝ) {g : Gen K R} (hg : g.Full) (e : Plane) :
    L.vol r (g.move (· + e)) = L.vol r g
  vol_convex {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full)
      {s t u} (hs : g.view.Score s) (ht : g.view.Score t) (hu : g.view.Score u)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (he : u = a • s + b • t) :
    L.vol r (g.rescore u hu) ≤ a * L.vol r (g.rescore s hs) + b * L.vol r (g.rescore t ht)
  vol_joint {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (h : ¬ C.arch) (r : ℝ)
      {S X : Type} [Finite X] {V : View S X} (hV : V.Separates)
      {s t u} (hs : V.Score s) (ht : V.Score t) (hu : V.Score u)
      {T : Matrix R X K} (hT : LinearIndependent K T)
      (f g : S → Plane) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
      (he : u = a • s + b • t) :
    L.vol r (Gen.placed hV T (a • f + b • g) u (hu.map _)) ≤
      a * L.vol r (Gen.placed hV T f s (hs.map _)) +
      b * L.vol r (Gen.placed hV T g t (ht.map _))

  /-- A tiled wire (including wire products) with shifts. -/
  total_frame {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} {s} (ig : g.In s)
      {k} (tile : g.Tiled k) (e : R ≃ g.X)
      (h : ∀ i x, g.T i x = if x = e i then 1 else 0) :
    |L.total r g - ∑ᶠ i, g.s (e i)| ≤ Nat.card R * (10 * C.unit r s * Real.log k)

  /-- Frobenius upper at collapse. -/
  collapse_le {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (L : Law Site C) (r : ℝ) {g : Gen K R} (hg : g.Full) :
    L.vol r g.collapse ≤
      C.lam * Real.log (C.F g.tensor) - C.c * Real.log (Nat.card R)

  vol_bound {K : Type} [Field K] {C : Tariff K} [C.Full] {R : Type} [Finite R]
      (r : ℝ) {g : Gen K R} (hg : g.Full) :
    Bounded (fun P : Price Site C => P.vol r g)

export VolRules (vol_limit vol_le_hub vol_empty vol_subsingleton vol_wire
  vol_iso vol_rows total_rows total_left vol_shift total_shift vol_prod total_prod
  total_split vol_face vol_gets total_gets vol_transl vol_convex vol_joint total_frame
  collapse_le vol_bound)
end Law

/-- Volume interface (also sum law with exact entropy correction; homogeneity). -/
class VolAPI : Prop where
  rules : Law.VolRules
  total_sum {K : Type} [Field K] {C : Tariff K} [C.Full]
      (L : Law Site C) (r : ℝ)
      {I : Type} [Fintype I] {D : I → Type} [∀ i, Finite (D i)]
      {g : ∀ i, Gen K (D i)} (hg : ∀ i, (g i).Full) {s} (ig : ∀ i, (g i).In s) :
    L.total r (Gen.sum s g) = (∑ i, L.total r (g i)) +
      |r| * width (insert 0 s) / 2 *
        (Nat.card (Σ i, D i) * Real.log (Nat.card (Σ i, D i)) -
         ∑ i, Nat.card (D i) * Real.log (Nat.card (D i)))
  total_sum_bound {K : Type} [Field K] {C : Tariff K} [C.Full]
      (L : Law Site C) (r : ℝ)
      {I : Type} [Fintype I] {D : I → Type} [∀ i, Finite (D i)]
      {g : ∀ i, Gen K (D i)} (hg : ∀ i, (g i).Full) {s} (ig : ∀ i, (g i).In s)
      {t} (ht : t ⊆ s) :
    |L.total r (Gen.sum t g) - ∑ i, L.total r (g i)| ≤
      Nat.card (Σ i, D i) * (C.unit r s * Real.log (Nat.card I))
  vol_hom {K R : Type} [Field K] [Finite R]
      (L : Law Site (Tariff.cold K)) (h : L.Exact) (r : ℝ)
      {g : Gen K R} (hg : g.Full) {a : ℝ} (ha : 0 ≤ a) (hs : g.view.Score (a • g.s)) :
    L.vol r ((g.rescore _ hs).move (a • ·)) = a * L.vol r g

attribute [instance] VolAPI.rules

namespace Law
export VolAPI (total_sum total_sum_bound vol_hom)
end Law

/-- Strip interface: obtain goodness automatically in nonarch case;
variant of strip with left factor square and tiled rather than right. -/
class StripAPI : Prop where
  good_of_nonarch {K : Type} [Field K] {C : Tariff K} (L : Law Site C)
      (h : ¬ C.arch) : L.Good
  strip_left {K : Type} [Field K] {C : Tariff K} [C.Full] {L : Law Site C} (hl : L.Good)
      {I O H P : Type} [Finite I] [Finite O] [Finite H] [Finite P]
      {g : Gen K (I ⊕ O)} {h : Gen K (H ⊕ P)} {s : Finset Plane}
      (hg : g.Full) (hh : h.Full) (ig : g.In s) (ih : h.In s)
      (card : Nat.card g.X = Nat.card (I ⊕ O)) {k : ℕ} (tile : g.Tiled k) (r : ℝ) :
    Nat.card (H ⊕ P) * L.total r (g.rows Sum.inl) + Nat.card I * L.total r h +
      Nat.card H * (L.total r g - L.total r (g.rows Sum.inl)) +
      Nat.card O * L.total r (h.rows Sum.inl) -
      (1000 * C.unit r s * Real.log (k + 2)) * Nat.card (I ⊕ O) * Nat.card (H ⊕ P) ≤
    L.total r ((g.prod h).rows stripIndex)

namespace Law
export StripAPI (good_of_nonarch)
namespace Good
export StripAPI (strip_left)
end Good
end Law

end OAI.NumberTheory.HeckeWeil.T
