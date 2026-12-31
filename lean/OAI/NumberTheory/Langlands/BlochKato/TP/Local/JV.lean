module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Stairs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Ring

/-!
# Jet-bearing windows

`JV ℓ P deep` describes a marker system P (all unary operations for markers
on one arithmetic axis) on a window with depth filtration `deep`, for
valuation tests `ℓ`. This is the geometry used in jump extraction.

Design:
* Hypothesis for a single window. No functoriality required, except to
  know compatibility of unary operations when passing to or between windows.
* `UnaryJet`: Taylor interpolation, depth compatibility, contact.
* `GraphJet`: remainder by (x^N-b^N y), stated existentially on individual
  inputs, with rectangular support estimate and contact.
* `LineJet`: there are Taylor projections for x relative to diagonal x-y.
  We express compatibility with degree triangles. Need spare y width.

Here x,y are polynomial markers of aperture chosen individually; exponent
frequencies are absolute (standard origin); depth uses p=1 valuation.
Window can be on a clopen sector `S`: valuation tests are bounds common
to every place in S.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

/-- Tests available at the window. -/
structure Lens (A : Type) where
  p : ℕ
  depth : ℝ
  /-- Valuation ≥ bound. -/
  ge : A → ℝ → Prop
  /-- Nonzero with valuation ≤ bound. -/
  le : A → ℝ → Prop

def Lens.unit {A : Type} (ℓ : Lens A) (a : A) : Prop := ℓ.le a 0

variable {A V : Type} [CommRing A] [AddCommGroup V]

/-- Centers distinct in reduction. -/
def Lens.apart (ℓ : Lens A) {ι : Type} (c : ι → A) : Prop :=
  Pairwise fun i j => ℓ.unit (c i - c j)

section geometry

variable {R : Type} [Ring R] [Module R V]

abbrev Pens.below (P : Pens A R V) (x y : ℕ) (d : ℝ) := (P.cut x).below (P.cut y) d

abbrev Pens.above (P : Pens A R V) (x y : ℕ) (d : ℝ) := (P.cut x).above (P.cut y) d

/--
Law for (x-y) Taylor operations H. If implemented by unconstrained polynomial
calculus, these operations are truncated at the top of the y interval; for
contact identities input frequency in y must leave room.
-/
structure LineJet (P : Pens A R V) (x y : ℕ) (H : A → Sweep R V) : Prop where
  sweep (c) : Sweeping (H c) (aperture x)
  low (c t) : (H c).low t = (P.cut x).low t
  /-- Total degree. -/
  below (c t) {v d} : v ∈ P.below x y d → H c t v ∈ P.below x y d
  /-- At zero, homogeneous. -/
  above (t) {v d} : v ∈ P.above x y d → H 0 t v ∈ P.above x y d
  /-- Division by x-y-c through s drops degree by s; reading after translation
  at c' through t puts back at most t. -/
  drop {c s v d} (c' t) : v ∈ P.below x y d → H c s v = 0 →
    H c' t v ∈ P.below x y (d - s + t)
  contact (a b) {v s t u} :
    v ∈ (P.cut y).low (aperture y - aperture x) → H (a-b) s v = 0 →
    t + u ≤ s → P.read x a t (P.read y b u v) = 0
  reciprocal (a b) {v s t u} :
    v ∈ (P.cut y).low (aperture y - aperture x) → P.read x a s v = 0 →
    t + u ≤ s → P.read y b u (H (a-b) t v) = 0

/--
Law of graph x^N - b^N y (b unit, N p-power).

If v has x frequencies in [l,h] and y in [l',h'], we may take graph
remainder w, low in x through s. The estimate on y frequencies reflects
homogeneity for weights (1/N,1).

If v agrees through t at x=b*β with any z low in x through s (and y through h'),
w agrees with z at y=a through (t-s)/N - depth,
for valuation(β^N-a) ≥ 1. This also captures that taking graph remainder
fixes low input for purposes of this test.
-/
def GraphJet (ℓ : Lens A) (P : Pens A R V) (x y : ℕ) : Prop :=
  ∀ {b : A}, ℓ.unit b → ∀ {N : ℕ}, (∃ k : ℕ, N = ℓ.p ^ k) →
    ∀ {l h l' h' s : ℝ} {v : V}, 0 ≤ l → l ≤ h → h ≤ aperture x →
      0 ≤ l' → l' ≤ h' → h' + h / N ≤ aperture y → 0 ≤ s → s ≤ h →
      v ∈ (P.cut x).band l h → v ∈ (P.cut y).band l' h' →
      ∃ w ∈ (P.cut x).low s,
        w ∈ (P.cut y).band (l' + (l - s) / N) (h' + h / N) ∧
        ∀ (β a : A), ℓ.ge (β^N - a) 1 →
          ∀ {z : V}, z ∈ (P.cut x).low s → z ∈ (P.cut y).low h' →
          ∀ {t u : ℝ}, u + ℓ.depth ≤ (t - s) / N →
            P.read x (b*β) t v = P.read x (b*β) t z →
            P.read y a u w = P.read y a u z

end geometry

variable {E : Point} [Module E.R V]

/--
Unary window axioms.
-/
structure UnaryJet (ℓ : Lens A) (P : Pens A E.R V) (deep : ℝ → Submodule E.R V) : Prop
    extends PenLaws P where
  stone : E.Stone V
  finite : E.length V < ⊤
  p_pos : 0 < ℓ.p
  depth_nonneg : 0 ≤ ℓ.depth
  deep_antitone : Antitone deep
  deep_zero : deep 0 = ⊤
  deep_last : deep ℓ.depth = ⊥
  deep_compact (d) : E.Compact (deep d : Set V)
  run_deep (x n) {d v} : v ∈ deep d → P.run x n v ∈ deep d
  /-- Contact of jets. -/
  gain {x t s d u a b v} :
    ℓ.ge (b - a) u → 0 ≤ u → s ≤ t → 0 ≤ d →
    P.read x a t v = 0 → v ∈ deep d →
    P.read x b s v ∈ deep (d + (t-s)*u)
  /-- Conversely, reading enough of a frequency band at a (nonzero)
  center detects depth, up to paying valuation times upper exponent. -/
  pay {x l t a u d v} :
    FitsMark x l t → ℓ.le a u → 0 ≤ u → d ≤ ℓ.depth →
    v ∈ (P.cut x).band l (l+t) → P.read x a t v ∈ deep d →
    v ∈ deep (d - (l+t)*u)
  /-- Equal-width CRT. -/
  interpolate {ι : Type} [Fintype ι] {c : ι → A} (hc : ℓ.apart c) {x t}
    (h : 0 ≤ t) (hxt : Fintype.card ι * t ≤ aperture x)
    (f : ι → V) (hf : ∀ i, f i ∈ (P.cut x).low t) :
    ∃! v : V, v ∈ (P.cut x).low (Fintype.card ι * t) ∧ ∀ i, P.read x (c i) t v = f i
  smooth (x a) : (P.read x a).Smooth
  len_low {x t} : 0 ≤ t → t ≤ aperture x →
    (E.length ((P.cut x).low t)).toReal = (E.length V).toReal * (t / aperture x)
  len_pair {x y s t} : x ≠ y →
    0 ≤ s → s ≤ aperture x → 0 ≤ t → t ≤ aperture y →
    (E.length ↥((P.cut x).low s ⊓ (P.cut y).low t)).toReal =
      (E.length V).toReal * (s * t) / (aperture x * aperture y)

/-- Jet-bearing window. -/
structure JV (ℓ : Lens A) (P : Pens A E.R V) (deep : ℝ → Submodule E.R V) : Prop
    extends UnaryJet ℓ P deep where
  line {x y} : x ≠ y → ∃ H, LineJet P x y H
  graph {x y} : x ≠ y → GraphJet ℓ P x y

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
