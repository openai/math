module

public import OAI.NumberTheory.Langlands.ED.Code.Multi
public import OAI.NumberTheory.Langlands.ED.Code.Infinite

/-!
# Theta-code laws for the square

Positive widths have the determinant dimension. For indefinite width,
crossings between a positive curve and a negative curve define a
matrix from sections on one curve to dual sections on the other. These
matrices factor through an intermediate space of dimension minus the
determinant, the same intermediate space as we vary translates of the
two curves. Collectively, the positive-side maps are onto the intermediate
space and the negative-side maps onto its dual. There is a tower version,
with the intermediate space replaced by copies of a width line, the
negative inverse of the width matrix.

We vary positive and negative directions around an anchor pair; we
require factorizations only for pairs incident to one anchor. This
dispenses with a possible scalar compatibility around cycles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix

abbrev Dir := Fin 2 → ℤ
abbrev Plane := Fin 2 → P
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def turn (p : Dir) : Dir := ![-p 1, p 0]

def det₂ (p q : Dir) : ℤ := turn p ⬝ᵥ q

def perp (B : Mat) (p : Dir) : Dir := turn (B *ᵥ p)

/-- Primitivity witness, in determinant form. -/
def Primitive (p : Dir) : Prop := ∃ q, det₂ p q = 1

/-- Distinct translates, tested using determinant modulo periods. -/
def Distinct {ι : Type} (p : Dir) (a : ι → Plane) : Prop :=
  Function.Injective (fun i => red (vp (turn p) ⬝ᵥ a i))

/-- A pair where both directions are primitive and both degrees
(with the appropriate sign) exceed the intersection count. -/
structure AmplePair (B : Mat) (p q : Dir) : Prop where
  prim_pos : Primitive p
  prim_neg : Primitive q
  independent : det₂ p q ≠ 0
  ample_pos : (det₂ p q)^2 < deg B p
  ample_neg : (det₂ p q)^2 < deg (-B) q

/-- Any list representing all intersections, with lifts.
The two points differ by a vector of periods. -/
structure Crossings (p q : Dir) (a b : Plane) {ι : Type} (t s : ι → P) : Prop where
  periods (i) : Periods (along q b (s i) - along p a (t i))
  full (x y) (h : Periods (along q b y - along p a x)) :
    ∃ i, red x = red (t i) ∧ red y = red (s i)
  unique : Function.Injective (fun i => (red (t i), red (s i)))

/-- Rational width of the evaluation entries on a positive curve. -/
def evalWidth (B : Mat) (p : Dir) : Width (Fin 2) :=
  (1 / (deg B p : ℚ)) • Width.sq (vp p)

section
variable [Phases] [Division] [TorsionData]

abbrev curveCode (B : Mat) (u : Plane) (p : Dir) (a : Plane) :=
  code (deg B p) (twist B u p a)

/-- Singular-curve entry map type: an array with rows `κ`, acting on
sections on the translating curve. -/
abbrev Leg (B : Mat) (u : Plane) (κ : Type) :=
  ∀ (p : Dir) (a : Plane), κ → (curveCode B u p a →ₗ[K0] Plane → K0)

/-- A matrix of tower sections which is a split injection after
multiplication by large sections in a specified direction.
We use index order rows (output), columns (input). -/
structure Splits {n : Type} [Fintype n] (W : Width n) (r : n → P)
    {ι κ : Type} [Fintype ι] (M : ι → κ → (n → P) → K0) : Prop where
  mem (i j) : M i j ∈ gamma W
  split [DecidableEq κ] (j : κ)
      {d : ℚ} (hd : 2 < d) {h} (hh : h ∈ unary d) :
    ∃ c : ι → (n → P) → K0, (∀ i, c i ∈ gamma (d • Width.sq r - W)) ∧
      ∀ k x, (∑ i, c i x * M i k x) = if k = j then h (r ⬝ᵥ x) else 0

/-- Entry map properties needed at a positive direction.
`W` is the middle width, valuing the entries as arrows from
`-evalWidth` to `W`. On the negative side we invoke this structure
for the opposite widths (presenting the dual). -/
structure LegOK {B : Mat} {u} {κ} (L : Leg B u κ)
    (W : Width (Fin 2)) (p : Dir) : Prop where
  mem (a j f) : L p a j f ∈ gamma (W + evalWidth B p)
  /-- Transposed matrices admit a collective split after taking
  sufficiently many translates and a basis on each. -/
  splits {ι α : Type} [Fintype ι] [Fintype α] {a : ι → Plane}
      (hd : Distinct p a)
      (hsize : -B.det * deg B p < Fintype.card ι)
      (b : ∀ i, Module.Basis α K0 (curveCode B u p (a i))) :
    Splits (W + evalWidth B p) (vp (perp B p))
      (fun i : ι × α => fun j => L p (a i.1) j (b i.1 i.2))

structure Bridge {B : Mat} {u} {κ} [Fintype κ]
    (L : Leg B u κ) (R : Leg (-B) (-u) κ)
    (W : Width (Fin 2)) (p₀ q₀ : Dir) : Prop where
  width : W.val = -(mp B)⁻¹
  left {p} (h : AmplePair B p q₀) : LegOK L W p
  right {q} (h : AmplePair B p₀ q) : LegOK R (-W) q
  cross {p q} (h : AmplePair B p q) (star : p = p₀ ∨ q = q₀) {a b : Plane}
      {ι : Type} [Fintype ι] {t s : ι → P} (hc : Crossings p q a b t s)
      (f : curveCode B u p a) (g : curveCode (-B) (-u) q b) (y : Plane) :
    ∑ j, L p a j f y * R q b j g y =
      ∑ i, deck B u (along q b (s i) - along p a (t i)) (along p a (t i)) *
        interpolate (deg B p) (twist B u p a) (t i) f.val (vp p ⬝ᵥ y) *
        interpolate (deg (-B) q) (twist (-B) (-u) q b) (s i) g.val (-(vp q ⬝ᵥ y))

class SurfaceLaws : Prop where
  /-- Dimension in the positive definite case, characterized by determinant
  and one direction. -/
  positive {B : Mat} (hs : B.IsSymm) (hd : 0 < B.det) {p : Dir}
      (hp : 0 < deg B p) (u) :
    Module.finrank K0 (multiCode B u) = B.det.toNat
  /-- Factorization on an anchored star. -/
  bridge {B : Mat} (hs : B.IsSymm) (hd : B.det < 0)
      (u) {p₀ q₀} (h : AmplePair B p₀ q₀)
      {κ : Type} [Fintype κ] (hk : Fintype.card κ = (-B.det).toNat) :
    ∃ (L : Leg B u κ), ∃ R W, Bridge L R W p₀ q₀

end

/-- Torsion point enumeration laws. -/
class TorsionCounts : Prop where
  torsion {d : ℤ} (hd : d ≠ 0)
      {ι : Type} [Fintype ι] (hi : Fintype.card ι = d^2) :
    ∃ x : ι → P, Function.Injective (red ∘ x) ∧ (∀ i, Period (d*x i)) ∧
      ∀ t, Period (d*t) → ∃ i, red (x i) = red t
  crossings {p q} (h : det₂ p q ≠ 0) (a b)
      {ι : Type} [Fintype ι] (hi : Fintype.card ι = det₂ p q ^ 2) :
    ∃ t s : ι → P, Crossings p q a b t s

end OAI.NumberTheory.Langlands.ED.Code
